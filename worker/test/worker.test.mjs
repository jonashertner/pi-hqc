import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { webcrypto } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import worker, { VaultBlobDO } from "../src/index.ts";
import {
  base64UrlDecode,
  createShareLink,
  deleteShareLink,
  openShareLink,
  parseShareUrl,
} from "../client-share.js";
import {
  pivaultDecrypt,
  pivaultEncrypt,
  pivaultKeyGen,
  pivaultKeyGenFromSeed,
} from "../../site/crypto-engine.js";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const SITE_DIR = path.resolve(__dirname, "../../site");
const PIVAULT_BIN = process.env.PIVAULT_BIN || path.resolve(__dirname, "../../../pi-hqc-ref/pi-vault");
const ENC = new TextEncoder();
const STRIPE_SECRET = "whsec_test_local_only_not_a_real_secret_2026";

const delay = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

// ---------------------------------------------------------------------------
// In-Memory Mock Cloudflare Bindings (R2Bucket, KV, SQLite DurableObject, ASSETS)
// ---------------------------------------------------------------------------

class MockR2Bucket {
  constructor() {
    this.objects = new Map();
    this.failNextPut = null;
  }
  async put(key, value, options = {}) {
    if (this.failNextPut) {
      const err = this.failNextPut;
      this.failNextPut = null;
      throw err;
    }
    let bytes;
    if (value instanceof Uint8Array) {
      bytes = new Uint8Array(value);
    } else if (value instanceof ArrayBuffer) {
      bytes = new Uint8Array(value.slice(0));
    } else if (value && typeof value.getReader === "function") {
      const reader = value.getReader();
      const chunks = [];
      let total = 0;
      while (true) {
        const { done, value: chunk } = await reader.read();
        if (done) break;
        if (chunk?.byteLength) {
          chunks.push(new Uint8Array(chunk));
          total += chunk.byteLength;
        }
      }
      bytes = new Uint8Array(total);
      let off = 0;
      for (const c of chunks) {
        bytes.set(c, off);
        off += c.byteLength;
      }
    } else {
      throw new TypeError("Unsupported mock R2 value type");
    }
    this.objects.set(key, { bytes, httpMetadata: options.httpMetadata ?? {} });
    return { key, size: bytes.byteLength };
  }
  async get(key) {
    const entry = this.objects.get(key);
    if (!entry) return null;
    const copy = new Uint8Array(entry.bytes);
    return {
      key,
      size: copy.byteLength,
      httpMetadata: entry.httpMetadata,
      body: new ReadableStream({
        start(controller) {
          const mid = Math.floor(copy.byteLength / 2);
          if (mid > 0) controller.enqueue(copy.subarray(0, mid));
          controller.enqueue(copy.subarray(mid));
          controller.close();
        },
      }),
      async arrayBuffer() {
        return copy.buffer.slice(copy.byteOffset, copy.byteOffset + copy.byteLength);
      },
    };
  }
  async delete(key) {
    this.objects.delete(key);
  }
  has(key) {
    return this.objects.has(key);
  }
}

class MockKVNamespace {
  constructor() {
    this.store = new Map();
  }
  async put(key, value, options = {}) {
    const expiresAt = options.expirationTtl ? Date.now() + options.expirationTtl * 1000 : null;
    this.store.set(key, { value: String(value), expiresAt, expirationTtl: options.expirationTtl ?? null });
  }
  async get(key, type = "text") {
    const item = this.store.get(key);
    if (!item) return null;
    if (item.expiresAt !== null && Date.now() >= item.expiresAt) {
      this.store.delete(key);
      return null;
    }
    return type === "json" ? JSON.parse(item.value) : item.value;
  }
  async delete(key) {
    this.store.delete(key);
  }
}

/**
 * Models Cloudflare DurableObjectStorage faithfully:
 *   - Every get()/put() includes an async yield (so a non-atomic implementation
 *     that omits transaction() would fail concurrent GET race tests!).
 *   - transaction(fn) acquires a per-instance linearizable mutex and commits or
 *     rolls back atomically, matching SQLite-backed Durable Object guarantees.
 */
class MockDurableObjectStorage {
  constructor() {
    this.data = new Map();
    this.alarmTime = null;
    this._txChain = Promise.resolve();
  }

  async get(key) {
    await delay(4);
    const val = this.data.get(key);
    return val === undefined ? undefined : structuredClone(val);
  }

  async put(key, value) {
    await delay(4);
    this.data.set(key, structuredClone(value));
  }

  async delete(key) {
    await delay(2);
    return this.data.delete(key);
  }

  async deleteAll() {
    await delay(2);
    this.data.clear();
    this.alarmTime = null;
  }

  async getAlarm() {
    return this.alarmTime;
  }

  async setAlarm(scheduledTime) {
    this.alarmTime = scheduledTime instanceof Date ? scheduledTime.getTime() : Number(scheduledTime);
  }

  async deleteAlarm() {
    this.alarmTime = null;
  }

  async transaction(closure) {
    let release;
    const prev = this._txChain;
    this._txChain = new Promise((r) => { release = r; });
    await prev;

    const staged = new Map();
    for (const [k, v] of this.data.entries()) staged.set(k, structuredClone(v));
    let stagedAlarm = this.alarmTime;
    let rolledBack = false;

    const txn = {
      async get(key) {
        await delay(4);
        const val = staged.get(key);
        return val === undefined ? undefined : structuredClone(val);
      },
      async put(key, value) {
        await delay(4);
        staged.set(key, structuredClone(value));
      },
      async delete(key) {
        await delay(2);
        return staged.delete(key);
      },
      async getAlarm() {
        return stagedAlarm;
      },
      async setAlarm(scheduledTime) {
        stagedAlarm = scheduledTime instanceof Date ? scheduledTime.getTime() : Number(scheduledTime);
      },
      async deleteAlarm() {
        stagedAlarm = null;
      },
      rollback() {
        rolledBack = true;
      },
    };

    try {
      const result = await closure(txn);
      if (!rolledBack) {
        this.data = staged;
        this.alarmTime = stagedAlarm;
      }
      return result;
    } finally {
      release();
    }
  }
}

class MockDurableObjectNamespace {
  constructor(DoClass, getEnv) {
    this.DoClass = DoClass;
    this.getEnv = getEnv;
    this.instances = new Map();
  }

  idFromName(name) {
    const idStr = `do:${name}`;
    return {
      name,
      toString: () => idStr,
      equals: (other) => other?.toString() === idStr,
    };
  }

  _getEntry(id) {
    const key = id.toString();
    let entry = this.instances.get(key);
    if (!entry) {
      const storage = new MockDurableObjectStorage();
      const state = {
        id,
        storage,
        waitUntil() {},
        async blockConcurrencyWhile(fn) {
          return await fn();
        },
      };
      const instance = new this.DoClass(state, this.getEnv());
      entry = { id, state, storage, instance };
      this.instances.set(key, entry);
    }
    return entry;
  }

  get(id) {
    const entry = this._getEntry(id);
    return {
      id,
      fetch: async (input, init) => {
        const req = input instanceof Request ? input : new Request(input, init);
        return await entry.instance.fetch(req);
      },
    };
  }

  getEntryByName(name) {
    return this.instances.get(`do:${name}`) ?? null;
  }
}

function createHarness() {
  const r2 = new MockR2Bucket();
  const acctKv = new MockKVNamespace();
  const assetRequests = [];
  const waitUntilPromises = [];
  let env;
  const doNs = new MockDurableObjectNamespace(VaultBlobDO, () => env);

  const mimeFor = (p) => {
    if (p.endsWith(".html")) return "text/html; charset=utf-8";
    if (p.endsWith(".css")) return "text/css; charset=utf-8";
    if (p.endsWith(".js")) return "application/javascript; charset=utf-8";
    if (p.endsWith(".json")) return "application/json; charset=utf-8";
    return "application/octet-stream";
  };

  env = {
    VAULT_BLOBS: r2,
    VAULT_BLOB_DO: doNs,
    VAULT_ACCOUNTS: acctKv,
    STRIPE_WEBHOOK_SECRET: STRIPE_SECRET,
    MAX_FREE_BYTES: String(5 * 1024 * 1024),
    MAX_PRO_BYTES: String(100 * 1024 * 1024),
    ASSETS: {
      async fetch(req) {
        const u = new URL(req.url);
        assetRequests.push({ method: req.method, pathname: u.pathname });
        const rel = u.pathname === "/" ? "index.html" : u.pathname.replace(/^\/+/, "");
        const full = path.resolve(SITE_DIR, rel);
        if (!full.startsWith(SITE_DIR) || !fs.existsSync(full) || !fs.statSync(full).isFile()) {
          return new Response("Not Found", { status: 404 });
        }
        const body = req.method === "HEAD" ? null : fs.readFileSync(full);
        return new Response(body, { status: 200, headers: { "Content-Type": mimeFor(full) } });
      },
    },
  };

  const ctx = {
    waitUntil(p) {
      waitUntilPromises.push(Promise.resolve(p));
    },
    passThroughOnException() {
      throw new Error("passThroughOnException must never be called");
    },
  };

  const capturedRequests = [];
  async function fetchImpl(input, init) {
    const req = input instanceof Request ? input : new Request(input, init);
    capturedRequests.push({ url: req.url, method: req.method, headers: Object.fromEntries(req.headers.entries()) });
    return await worker.fetch(req, env, ctx);
  }

  async function flushWaitUntil() {
    while (waitUntilPromises.length) {
      const batch = waitUntilPromises.splice(0, waitUntilPromises.length);
      await Promise.all(batch);
    }
  }

  return { r2, doNs, acctKv, env, ctx, fetchImpl, capturedRequests, assetRequests, flushWaitUntil };
}

async function sha256Hex(str) {
  const digest = new Uint8Array(await webcrypto.subtle.digest("SHA-256", ENC.encode(str)));
  return Array.from(digest, (b) => b.toString(16).padStart(2, "0")).join("");
}

async function signStripePayload(payloadObj, secret = STRIPE_SECRET, timestampSec = Math.floor(Date.now() / 1000)) {
  const rawBody = JSON.stringify(payloadObj);
  const key = await webcrypto.subtle.importKey("raw", ENC.encode(secret), { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
  const mac = new Uint8Array(await webcrypto.subtle.sign("HMAC", key, ENC.encode(`${timestampSec}.${rawBody}`)));
  const hex = Array.from(mac, (b) => b.toString(16).padStart(2, "0")).join("");
  return { rawBody, sigHeader: `t=${timestampSec},v1=${hex}` };
}

function containsSubarray(haystack, needle) {
  outer: for (let i = 0; i <= haystack.length - needle.length; i++) {
    for (let j = 0; j < needle.length; j++) {
      if (haystack[i + j] !== needle[j]) continue outer;
    }
    return true;
  }
  return false;
}

// Generate ONE real C11-compatible triple-hybrid keypair + sealed .pivault payload for low-level upload tests
const REAL_KEYS = pivaultKeyGen();
const SAMPLE_PLAINTEXT = ENC.encode("Swiss zero-knowledge post-quantum archive test payload: X25519 + ML-KEM-1024 + pi-HQC-256.");
const REAL_SEALED = await pivaultEncrypt(REAL_KEYS.pubFile, SAMPLE_PLAINTEXT);

// ---------------------------------------------------------------------------
// Test Suite
// ---------------------------------------------------------------------------

test("1. GET /api/v1/health reports zero-knowledge suite status", async () => {
  const h = createHarness();
  const res = await h.fetchImpl("https://brave.new/api/v1/health");
  assert.equal(res.status, 200);
  assert.equal(res.headers.get("cache-control"), "no-store");
  assert.deepEqual(await res.json(), {
    ok: true,
    zeroKnowledge: true,
    suite: "X25519+ML-KEM-1024+pi-HQC-256",
  });
});

test("2. Rejects plaintext, header-only (< 19,676 B), wrong-suite, and oversized uploads with 400/413", async () => {
  const h = createHarness();

  // Plaintext upload -> 400
  const rPlain = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    body: ENC.encode("hello world plaintext should never be stored"),
  });
  assert.equal(rPlain.status, 400);

  // Truncated PIVAULT1 header (< 19,655 B) -> 400
  const rShort = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    body: REAL_SEALED.sealedBytes.subarray(0, 1024),
  });
  assert.equal(rShort.status, 400);

  // Header-only upload (exact 19,655 B with Content-Length) -> 400 (< 19,676 B minimum)
  const headerOnly = REAL_SEALED.sealedBytes.subarray(0, 19655);
  const rHdrOnly = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: { "Content-Length": "19655" },
    body: headerOnly,
  });
  assert.equal(rHdrOnly.status, 400);

  // 19,675 B (1 byte short of minimum valid final chunk, chunked without Content-Length) -> 400
  const almostMin = REAL_SEALED.sealedBytes.subarray(0, 19675);
  const rAlmostMin = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    body: new ReadableStream({
      start(c) {
        c.enqueue(almostMin);
        c.close();
      },
    }),
    duplex: "half",
  });
  assert.equal(rAlmostMin.status, 400);

  // Valid 0-byte plaintext .pivault is exactly 19,676 B -> accepted (201)
  const emptySealed = await pivaultEncrypt(REAL_KEYS.pubFile, new Uint8Array(0));
  assert.equal(emptySealed.sealedBytes.byteLength, 19676);
  const rExactMin = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: { "Content-Length": "19676" },
    body: emptySealed.sealedBytes,
  });
  assert.equal(rExactMin.status, 201);
  const exactMinData = await rExactMin.json();
  await h.fetchImpl(`https://brave.new/api/v1/blobs/${exactMinData.id}`, {
    method: "DELETE",
    headers: { "X-Delete-Token": exactMinData.deleteToken },
  });

  // Wrong suite ID (0x0104 instead of 0x0105) -> 400
  const badSuite = new Uint8Array(REAL_SEALED.sealedBytes);
  badSuite[10] = 0x04;
  badSuite[11] = 0x01;
  const rBadSuite = await h.fetchImpl("https://brave.new/api/v1/blobs", { method: "POST", body: badSuite });
  assert.equal(rBadSuite.status, 400);

  // Wrong KEM CT length field -> 400
  const badCtLen = new Uint8Array(REAL_SEALED.sealedBytes);
  badCtLen[64] = 99;
  const rBadLen = await h.fetchImpl("https://brave.new/api/v1/blobs", { method: "POST", body: badCtLen });
  assert.equal(rBadLen.status, 400);

  // Content-Length exceeding MAX_FREE_BYTES -> 413 before reading
  const rTooBig = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: { "Content-Length": String(10 * 1024 * 1024) },
    body: new Uint8Array(16),
  });
  assert.equal(rTooBig.status, 413);

  // Zero bytes stored in R2 after rejected attempts
  assert.equal(h.r2.objects.size, 0);
});

test("3. [P0-6] 90-char #k= ephemeral seed link: <=110 chars, 43-char #k=, C11 pi-vault interop, hash preserved on failed fetch & wiped on res.ok", async () => {
  const h = createHarness();
  const share = await createShareLink(SAMPLE_PLAINTEXT, {
    apiBase: "https://preview.brave.new",
    maxDownloads: 2,
    fetchImpl: h.fetchImpl,
  });

  // Verify dynamic origin & compact URL length (<= 110 chars, 43-char base64url #k= seed)
  assert.equal(share.shareUrlBase, `https://preview.brave.new/s/${share.id}`);
  assert.ok(share.url.startsWith(`${share.shareUrlBase}#k=`));
  const { keyFragment } = parseShareUrl(share.url);
  assert.equal(keyFragment.length, 43, `Expected 43-char base64url seed, got ${keyFragment.length}`);
  assert.ok(share.url.length <= 110, `Expected compact URL <= 110 chars, got ${share.url.length}`);

  // Also check canonical https://brave.new URL length (~88 chars)
  const canonicalUrl = `https://brave.new/s/${share.id}#k=${keyFragment}`;
  assert.equal(canonicalUrl.length, 88);

  // Server never saw #k= in any HTTP request
  for (const req of h.capturedRequests) {
    assert.ok(!req.url.includes("#"), "HTTP request URL must never contain #fragment");
    assert.ok(!req.url.includes("k="), "HTTP request URL must never contain key parameter");
  }

  // R2 stores under free/<id> prefix with ZERO secret or plaintext bytes
  const r2Key = `free/${share.id}`;
  const storedBlob = h.r2.objects.get(r2Key)?.bytes;
  assert.ok(storedBlob, "Expected free/<id> R2 key");
  assert.equal(containsSubarray(storedBlob, SAMPLE_PLAINTEXT.subarray(0, 32)), false);

  // Re-derive keypair from the 32-byte #k= seed and prove BOTH JS & native C11 pi-vault decrypt identically!
  const seed32 = base64UrlDecode(keyFragment);
  assert.equal(seed32.byteLength, 32);
  const derived = pivaultKeyGenFromSeed(seed32);
  assert.equal(containsSubarray(storedBlob, derived.secFile.subarray(16, 48)), false);
  assert.equal(containsSubarray(storedBlob, derived.secFile.subarray(80, 112)), false);
  assert.equal(containsSubarray(storedBlob, derived.secFile.subarray(4816, 4848)), false);

  if (fs.existsSync(PIVAULT_BIN)) {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "brave-new-worker-c11-"));
    try {
      const secPath = path.join(tmpDir, "seed.sec");
      const ctPath = path.join(tmpDir, "blob.pivault");
      const outPath = path.join(tmpDir, "out.bin");
      fs.writeFileSync(secPath, derived.secFile, { mode: 0o600 });
      fs.writeFileSync(ctPath, storedBlob);
      execFileSync(PIVAULT_BIN, ["decrypt", "-k", secPath, "-i", ctPath, "-o", outPath]);
      assert.deepEqual(new Uint8Array(fs.readFileSync(outPath)), SAMPLE_PLAINTEXT, "C11 pi-vault must decrypt ephemeral seed link bit-identically");
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }

  // DO storage stores ONLY deleteTokenHash, never raw deleteToken or secret keys
  const doEntry = h.doNs.getEntryByName(share.id);
  const rawDoStr = JSON.stringify(doEntry.storage.data.get("blob"));
  assert.ok(!rawDoStr.includes(share.deleteToken), "Raw deleteToken must never be stored in DO");
  assert.ok(!rawDoStr.includes("PIVSEC01"), "Secret key magic must never appear in DO");

  // Reject wrong #k= length cleanly without touching network
  let netCalled = false;
  await assert.rejects(
    () => openShareLink(`https://brave.new/s/${share.id}#k=tooShortSeed`, {
      fetchImpl: async () => { netCalled = true; throw new Error("should not fetch"); },
    }),
    /Invalid #k= ephemeral seed length/
  );
  assert.equal(netCalled, false);

  // Hash preservation on failed fetch vs hash wipe ONLY after res.ok succeeds
  let wipedTo = null;
  const parsed = new URL(share.url);
  globalThis.window = {
    location: { href: share.url, origin: parsed.origin, pathname: parsed.pathname, search: "", hash: parsed.hash },
    history: {
      replaceState(_state, _title, nextUrl) {
        wipedTo = nextUrl;
        globalThis.window.location.hash = "";
      },
    },
  };
  try {
    // Transient 503 failure MUST preserve window.location.hash so the user can retry!
    await assert.rejects(
      () => openShareLink(undefined, { fetchImpl: async () => new Response("Unavailable", { status: 503 }) }),
      /HTTP 503/
    );
    assert.equal(wipedTo, null, "window.location.hash must NOT be wiped when fetch fails");
    assert.equal(globalThis.window.location.hash, parsed.hash);

    // Real fetch succeeds (res.ok) -> wipes hash AND decrypts bit-identically!
    const opened = await openShareLink(undefined, { fetchImpl: h.fetchImpl });
    assert.equal(wipedTo, `/s/${share.id}`, "Hash fragment must be wiped after res.ok succeeds");
    assert.deepEqual(opened.plaintext, SAMPLE_PLAINTEXT);
    assert.equal(opened.downloadsRemaining, 1);
  } finally {
    delete globalThis.window;
  }
});

test("4. [P0-3] Concurrent Promise.all([GET, GET]) on maxDownloads = 1 returns strictly [200, 410] via VaultBlobDO", async () => {
  const h = createHarness();
  const share = await createShareLink(SAMPLE_PLAINTEXT, {
    maxDownloads: 1,
    fetchImpl: h.fetchImpl,
  });

  // Fire 2 simultaneous GETs (and prove our async storage harness would race without DO transactions)
  const [r1, r2] = await Promise.all([
    h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`),
    h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`),
  ]);
  const statuses = [r1.status, r2.status].sort((a, b) => a - b);
  assert.deepEqual(statuses, [200, 410], `Concurrent burn-after-reading MUST return strictly [200, 410], got ${JSON.stringify(statuses)}`);

  const winner = r1.status === 200 ? r1 : r2;
  const ctBytes = new Uint8Array(await winner.arrayBuffer());
  assert.equal(winner.headers.get("x-vault-downloads-remaining"), "0");

  // Winner payload decrypts bit-identically with the #k= seed!
  const { keyFragment } = parseShareUrl(share.url);
  const { secFile } = pivaultKeyGenFromSeed(base64UrlDecode(keyFragment));
  const dec = await pivaultDecrypt(secFile, ctBytes);
  assert.deepEqual(dec.plaintext, SAMPLE_PLAINTEXT);

  await h.flushWaitUntil();
  assert.equal(h.r2.has(`free/${share.id}`), false, "R2 blob must be immediately deleted when burn-after-reading exhausted");

  // Subsequent GET, HEAD, and /meta all return 410 Gone
  assert.equal((await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`)).status, 410);
  assert.equal((await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`, { method: "HEAD" })).status, 410);
  assert.equal((await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}/meta`)).status, 410);

  // Also test 5-way concurrent burst on maxDownloads = 1 -> strictly ONE 200 and FOUR 410s!
  const share5 = await createShareLink(SAMPLE_PLAINTEXT, { maxDownloads: 1, fetchImpl: h.fetchImpl });
  const burst = await Promise.all(
    Array.from({ length: 5 }, () => h.fetchImpl(`https://brave.new/api/v1/blobs/${share5.id}`))
  );
  const burstStatuses = burst.map((r) => r.status).sort((a, b) => a - b);
  assert.deepEqual(burstStatuses, [200, 410, 410, 410, 410]);
  const burstWinner = burst.find((r) => r.status === 200);
  await burstWinner.arrayBuffer();
  await h.flushWaitUntil();
  assert.equal(h.r2.has(`free/${share5.id}`), false);
});

test("5. [P1-3] Durable Object alarm() automatically purges expired unvisited R2 objects + visited expired returns 410", async () => {
  const h = createHarness();

  // Part A: Unvisited blob expires -> DO alarm() purges R2 automatically!
  const unvisited = await createShareLink(SAMPLE_PLAINTEXT, { maxDownloads: 3, ttl: 60, fetchImpl: h.fetchImpl });
  const r2KeyUnvisited = `free/${unvisited.id}`;
  assert.equal(h.r2.has(r2KeyUnvisited), true);
  const entryA = h.doNs.getEntryByName(unvisited.id);
  assert.ok(entryA.storage.alarmTime > Date.now(), "DO init must schedule an alarm at expiresAt");

  // Simulate wall clock reaching expiresAt and Cloudflare invoking alarm()
  const recA = entryA.storage.data.get("blob");
  recA.expiresAtMs = Date.now() - 1000;
  recA.expiresAt = new Date(recA.expiresAtMs).toISOString();
  await entryA.instance.alarm();

  assert.equal(h.r2.has(r2KeyUnvisited), false, "DO alarm() MUST purge expired unvisited R2 blob");
  assert.equal(entryA.storage.data.size, 0, "DO alarm() must reclaim DO storage after expiry purge");
  assert.equal(entryA.storage.alarmTime, null);

  // Part B: Visited expired blob (before alarm fires) returns 410 and purges R2 immediately
  const visited = await createShareLink(SAMPLE_PLAINTEXT, { maxDownloads: 5, ttl: 60, fetchImpl: h.fetchImpl });
  const entryB = h.doNs.getEntryByName(visited.id);
  const recB = entryB.storage.data.get("blob");
  recB.expiresAtMs = Date.now() - 1000;
  recB.expiresAt = new Date(recB.expiresAtMs).toISOString();

  const resExp = await h.fetchImpl(`https://brave.new/api/v1/blobs/${visited.id}`);
  assert.equal(resExp.status, 410);
  assert.equal(h.r2.has(`free/${visited.id}`), false, "Visited expired R2 blob must be purged immediately");
});

test("6. DELETE verifies X-Delete-Token in constant time inside VaultBlobDO (403 wrong/missing, 200 valid + purged)", async () => {
  const h = createHarness();
  const share = await createShareLink(SAMPLE_PLAINTEXT, { maxDownloads: 3, fetchImpl: h.fetchImpl });
  const r2Key = `free/${share.id}`;

  assert.equal((await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`, { method: "DELETE" })).status, 403);
  assert.equal(h.r2.has(r2Key), true);

  assert.equal(
    (await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`, {
      method: "DELETE",
      headers: { "X-Delete-Token": "wrong_token_value_that_must_fail" },
    })).status,
    403
  );
  assert.equal(h.r2.has(r2Key), true);

  const deleted = await deleteShareLink(share.id, share.deleteToken, { fetchImpl: h.fetchImpl });
  assert.deepEqual(deleted, { deleted: true, id: share.id });
  assert.equal(h.r2.has(r2Key), false);
  const doEntry = h.doNs.getEntryByName(share.id);
  assert.equal(doEntry.storage.data.has("blob"), false);
  assert.equal(doEntry.storage.alarmTime, null, "DELETE must cancel scheduled DO alarm");

  assert.equal((await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`)).status, 404);
});

test("7. [P0-4] Hardened Stripe webhook: sig caps, payment_status=paid, strict metadata.tokenHash (no bearerToken leak), idempotent retry + full revocation", async () => {
  const h = createHarness();
  const token1 = "bn_client_secret_token_one_2026";
  const token2 = "bn_client_secret_token_two_2026";
  const hash1 = await sha256Hex(token1);
  const hash2 = await sha256Hex(token2);

  const validCheckout = {
    id: "evt_paid_1",
    type: "checkout.session.completed",
    data: {
      object: {
        id: "cs_paid_1",
        subscription: "sub_hardened_1",
        customer: "cus_hardened_1",
        payment_status: "paid",
        metadata: { tokenHash: hash1 },
      },
    },
  };

  // A. Signature DoS & parser hardening (all rejected 401 BEFORE HMAC / crypto.subtle.sign)
  const nowSec = Math.floor(Date.now() / 1000);
  const signedValid = await signStripePayload(validCheckout);
  const stale = await signStripePayload(validCheckout, STRIPE_SECRET, nowSec - 305);
  const origSign = globalThis.crypto.subtle.sign.bind(globalThis.crypto.subtle);
  let signCalls = 0;
  globalThis.crypto.subtle.sign = (...args) => {
    signCalls++;
    return origSign(...args);
  };
  try {
    // 1) sig.length > 1024 -> 401 with ZERO HMAC calls
    const overLenSig = `t=${nowSec},v1=${"a".repeat(1030)}`;
    assert.equal(
      (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
        method: "POST",
        headers: { "Stripe-Signature": overLenSig },
        body: JSON.stringify(validCheckout),
      })).status,
      401
    );

    // 2) > 8 v1 signatures -> 401 with ZERO HMAC calls
    const nineV1s = `t=${nowSec},${Array.from({ length: 9 }, () => `v1=${"b".repeat(64)}`).join(",")}`;
    assert.equal(
      (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
        method: "POST",
        headers: { "Stripe-Signature": nineV1s },
        body: signedValid.rawBody,
      })).status,
      401
    );

    // 3) duplicate t= fields -> 401 with ZERO HMAC calls
    const dupT = `t=${nowSec},${signedValid.sigHeader}`;
    assert.equal(
      (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
        method: "POST",
        headers: { "Stripe-Signature": dupT },
        body: signedValid.rawBody,
      })).status,
      401
    );

    // 4) stale timestamp (> 300s) -> 401 with ZERO HMAC calls
    assert.equal(
      (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
        method: "POST",
        headers: { "Stripe-Signature": stale.sigHeader },
        body: stale.rawBody,
      })).status,
      401
    );

    assert.equal(signCalls, 0, "Oversized/duplicate/excess-v1/stale signatures must reject BEFORE running HMAC");
  } finally {
    globalThis.crypto.subtle.sign = origSign;
  }

  // B. payment_status !== "paid" -> 200 { ok: true, pending: true } WITHOUT provisioning!
  const unpaidEvent = {
    id: "evt_unpaid",
    type: "checkout.session.completed",
    data: {
      object: {
        id: "cs_unpaid_1",
        subscription: "sub_hardened_1",
        customer: "cus_hardened_1",
        payment_status: "unpaid",
        metadata: { tokenHash: hash1 },
      },
    },
  };
  const signedUnpaid = await signStripePayload(unpaidEvent);
  const rUnpaid = await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
    method: "POST",
    headers: { "Stripe-Signature": signedUnpaid.sigHeader },
    body: signedUnpaid.rawBody,
  });
  assert.equal(rUnpaid.status, 200);
  const unpaidBody = await rUnpaid.json();
  assert.equal(unpaidBody.ok, true);
  assert.equal(unpaidBody.pending, true);
  assert.equal(h.acctKv.store.size, 0, "Unpaid checkout must NEVER provision an account");

  // C. Missing metadata.tokenHash -> 400 (NEVER mints or returns plaintext bearerToken!)
  const missingHashEvent = {
    id: "evt_nohash",
    type: "checkout.session.completed",
    data: {
      object: {
        id: "cs_nohash_1",
        subscription: "sub_nohash",
        payment_status: "paid",
      },
    },
  };
  const signedNoHash = await signStripePayload(missingHashEvent);
  const rNoHash = await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
    method: "POST",
    headers: { "Stripe-Signature": signedNoHash.sigHeader },
    body: signedNoHash.rawBody,
  });
  assert.equal(rNoHash.status, 400);
  const noHashBody = await rNoHash.json();
  assert.equal(noHashBody.bearerToken, undefined, "Webhook must NEVER mint or leak a bearerToken");

  // Uppercase metadata.tokenHash also rejected with 400 (strictly 64 lowercase hex chars required)
  const upperHashSigned = await signStripePayload({
    id: "evt_upper_hash",
    type: "checkout.session.completed",
    data: {
      object: {
        id: "cs_upper_1",
        subscription: "sub_upper",
        payment_status: "paid",
        metadata: { tokenHash: hash1.toUpperCase() },
      },
    },
  });
  assert.equal(
    (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
      method: "POST",
      headers: { "Stripe-Signature": upperHashSigned.sigHeader },
      body: upperHashSigned.rawBody,
    })).status,
    400
  );

  // D. Paid checkout with rotated multi-v1 signature (<= 8 v1s) -> provisions cleanly, NO bearerToken returned
  const rotatedHeader = signedValid.sigHeader.replace("v1=", `v1=${"c".repeat(64)},v1=`);
  const rProv1 = await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
    method: "POST",
    headers: { "Stripe-Signature": rotatedHeader },
    body: signedValid.rawBody,
  });
  assert.equal(rProv1.status, 200);
  const prov1 = await rProv1.json();
  assert.equal(prov1.action, "provisioned");
  assert.equal(prov1.bearerToken, undefined);
  assert.equal(prov1.tokenHash, hash1);

  // Idempotent Stripe retry of same checkout + async_payment_succeeded with second hash on same sub
  const rRetry = await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
    method: "POST",
    headers: { "Stripe-Signature": signedValid.sigHeader },
    body: signedValid.rawBody,
  });
  assert.equal(rRetry.status, 200);
  const subAfterRetry = JSON.parse(h.acctKv.store.get("sub:sub_hardened_1").value);
  assert.deepEqual(subAfterRetry.tokenHashes, [hash1], "Idempotent retry must deduplicate tokenHash");

  const asyncPaidEvent = {
    id: "evt_async_paid",
    type: "checkout.session.async_payment_succeeded",
    data: {
      object: {
        id: "cs_paid_2",
        subscription: "sub_hardened_1",
        customer: "cus_hardened_1",
        payment_status: "paid",
        metadata: { tokenHash: hash2 },
      },
    },
  };
  const signedAsync = await signStripePayload(asyncPaidEvent);
  assert.equal(
    (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
      method: "POST",
      headers: { "Stripe-Signature": signedAsync.sigHeader },
      body: signedAsync.rawBody,
    })).status,
    200
  );
  const subBoth = JSON.parse(h.acctKv.store.get("sub:sub_hardened_1").value);
  assert.deepEqual(subBoth.tokenHashes, [hash1, hash2]);

  // Pro bearer token unlocks pro/<id> R2 prefix & 10-year TTL (free trial rejects 10-year TTL)
  const rFree10y = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: { "X-Vault-Ttl": "315360000" },
    body: REAL_SEALED.sealedBytes,
  });
  assert.equal(rFree10y.status, 400);

  const proShare = await createShareLink(SAMPLE_PLAINTEXT, {
    bearerToken: token1,
    ttl: 315360000,
    maxDownloads: 5,
    fetchImpl: h.fetchImpl,
  });
  assert.equal(proShare.tier, "pro");
  assert.equal(h.r2.has(`pro/${proShare.id}`), true, "Pro blobs must be partitioned under pro/<id>");

  // E. Revocation via customer.subscription.deleted revokes ALL tokenHashes on the subscription!
  const signedCancel = await signStripePayload({
    id: "evt_cancel",
    type: "customer.subscription.deleted",
    data: { object: { id: "sub_hardened_1" } },
  });
  const rRevoke = await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
    method: "POST",
    headers: { "Stripe-Signature": signedCancel.sigHeader },
    body: signedCancel.rawBody,
  });
  assert.equal(rRevoke.status, 200);
  const revBody = await rRevoke.json();
  assert.equal(revBody.revoked, true);
  assert.equal(revBody.revokedCount, 2);

  // BOTH token1 and token2 MUST fail with 401!
  for (const t of [token1, token2]) {
    const rDead = await h.fetchImpl("https://brave.new/api/v1/blobs", {
      method: "POST",
      headers: { Authorization: `Bearer ${t}` },
      body: REAL_SEALED.sealedBytes,
    });
    assert.equal(rDead.status, 401, "Every tokenHash on revoked subscription must fail with 401");
  }

  // F. Revocation via customer.subscription.updated (past_due) and invoice.payment_failed
  for (const [subId, revEvt] of [
    [
      "sub_upd_1",
      {
        id: "evt_upd_past_due",
        type: "customer.subscription.updated",
        data: { object: { id: "sub_upd_1", status: "past_due" } },
      },
    ],
    [
      "sub_inv_1",
      {
        id: "evt_inv_fail",
        type: "invoice.payment_failed",
        data: { object: { id: "in_1", subscription: "sub_inv_1" } },
      },
    ],
  ]) {
    const tok = `bn_token_${subId}`;
    const th = await sha256Hex(tok);
    const sProv = await signStripePayload({
      id: `evt_p_${subId}`,
      type: "checkout.session.completed",
      data: { object: { id: `cs_${subId}`, subscription: subId, payment_status: "paid", metadata: { tokenHash: th } } },
    });
    assert.equal(
      (await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
        method: "POST",
        headers: { "Stripe-Signature": sProv.sigHeader },
        body: sProv.rawBody,
      })).status,
      200
    );
    const sRev = await signStripePayload(revEvt);
    const resR = await h.fetchImpl("https://brave.new/api/v1/stripe/webhook", {
      method: "POST",
      headers: { "Stripe-Signature": sRev.sigHeader },
      body: sRev.rawBody,
    });
    assert.equal(resR.status, 200);
    assert.equal((await resR.json()).revoked, true);
    assert.equal(
      (await h.fetchImpl("https://brave.new/api/v1/blobs", {
        method: "POST",
        headers: { Authorization: `Bearer ${tok}` },
        body: REAL_SEALED.sealedBytes,
      })).status,
      401
    );
  }
});

test("8. [P0-5] /s/:id, /s/:id/, /styles.css, /app.js, and /brave-new-offline.html all return 200 with strict CSP & root-relative assets", async () => {
  const h = createHarness();

  for (const sharePath of ["/s/AbCdEfGhIjKlMnOpQrStUv", "/s/AbCdEfGhIjKlMnOpQrStUv/"]) {
    const res = await h.fetchImpl(`https://brave.new${sharePath}`);
    assert.equal(res.status, 200, `Expected 200 for ${sharePath}`);
    assert.equal(res.headers.get("cache-control"), "no-store");
    assert.equal(res.headers.get("referrer-policy"), "no-referrer");
    assert.equal(res.headers.get("x-content-type-options"), "nosniff");
    const csp = res.headers.get("content-security-policy") ?? "";
    assert.ok(csp.includes("connect-src 'self'"), `Expected connect-src 'self' CSP header, got: ${csp}`);
    assert.ok(csp.includes("default-src 'none'"));
    const html = await res.text();
    assert.ok(html.includes('href="/styles.css"'), "index.html must use root-relative /styles.css");
    assert.ok(html.includes('src="/app.js"'), "index.html must use root-relative /app.js");
    assert.ok(html.includes('href="/brave-new-offline.html"'), "index.html must use root-relative /brave-new-offline.html");
    assert.equal(html.includes('href="styles.css"'), false, "Relative styles.css breaks /s/:id");
    assert.equal(html.includes('src="app.js"'), false, "Relative app.js breaks /s/:id");
    assert.ok(html.includes("applies\n            one zero-byte shuffle to the ring error mask") || html.includes("one zero-byte shuffle to the ring error mask"));
  }

  // Root-relative assets all load cleanly with 200 OK
  for (const assetPath of ["/styles.css", "/app.js", "/brave-new-offline.html", "/api/spec.json"]) {
    const res = await h.fetchImpl(`https://brave.new${assetPath}`);
    assert.equal(res.status, 200, `Expected 200 for ${assetPath}`);
    if (assetPath === "/brave-new-offline.html") {
      const offlineHtml = await res.text();
      assert.ok(offlineHtml.includes("connect-src 'none'"), "Offline HTML must strictly enforce connect-src 'none'");
    }
  }

  assert.equal((await h.fetchImpl("https://brave.new/api/v1/unknown")).status, 404);
});

test("9. Streaming FixedLengthStream upload path succeeds and cleanly aborts pump when VAULT_BLOBS.put rejects", async () => {
  const h = createHarness();
  class MockFixedLengthStream extends TransformStream {
    constructor(expectedLength) {
      let seen = 0;
      super({
        transform(chunk, controller) {
          seen += chunk.byteLength;
          if (seen > expectedLength) throw new TypeError("FixedLengthStream overflow");
          controller.enqueue(chunk);
        },
        flush() {
          if (seen !== expectedLength) throw new TypeError("FixedLengthStream short write");
        },
      });
    }
  }
  globalThis.FixedLengthStream = MockFixedLengthStream;
  try {
    // Success path
    const res = await h.fetchImpl("https://brave.new/api/v1/blobs", {
      method: "POST",
      headers: { "Content-Length": String(REAL_SEALED.sealedBytes.byteLength) },
      body: REAL_SEALED.sealedBytes,
    });
    assert.equal(res.status, 201);
    const data = await res.json();
    assert.deepEqual(h.r2.objects.get(`free/${data.id}`)?.bytes, REAL_SEALED.sealedBytes);

    // R2 put rejection path -> pump aborts cleanly, returns 500, leaves no extra R2 object
    h.r2.failNextPut = new Error("Simulated R2 write failure");
    const rFail = await h.fetchImpl("https://brave.new/api/v1/blobs", {
      method: "POST",
      headers: { "Content-Length": String(REAL_SEALED.sealedBytes.byteLength) },
      body: REAL_SEALED.sealedBytes,
    });
    assert.equal(rFail.status, 500);
    assert.equal(h.r2.objects.size, 1);

    // Short Content-Length mismatch on FixedLengthStream -> returns 400 (not 500) and leaves no extra R2 object
    const rMismatch = await h.fetchImpl("https://brave.new/api/v1/blobs", {
      method: "POST",
      headers: { "Content-Length": String(REAL_SEALED.sealedBytes.byteLength + 500) },
      body: REAL_SEALED.sealedBytes,
    });
    assert.equal(rMismatch.status, 400);
    assert.equal(h.r2.objects.size, 1);
  } finally {
    delete globalThis.FixedLengthStream;
  }
});

test("10. Chunked 512-byte streaming upload across the 19,655-byte header boundary preserves exact bytes", async () => {
  const h = createHarness();
  const full = REAL_SEALED.sealedBytes;
  const chunkedBody = new ReadableStream({
    start(controller) {
      for (let off = 0; off < full.byteLength; off += 512) {
        controller.enqueue(full.subarray(off, Math.min(full.byteLength, off + 512)));
      }
      controller.close();
    },
  });
  const res = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    body: chunkedBody,
    duplex: "half",
  });
  assert.equal(res.status, 201);
  const meta = await res.json();
  assert.equal(meta.bytes, full.byteLength);
  assert.deepEqual(h.r2.objects.get(`free/${meta.id}`)?.bytes, full);
});

test("11. Multi-download (maxDownloads = 2) + 90-char seed round-trip + R2 purge on final download", async () => {
  const h = createHarness();
  const share = await createShareLink(SAMPLE_PLAINTEXT, {
    maxDownloads: 2,
    fetchImpl: h.fetchImpl,
  });

  // HEAD and /meta report non-sensitive fields without decrementing
  const rHead = await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`, { method: "HEAD" });
  assert.equal(rHead.status, 200);
  assert.equal(rHead.headers.get("x-vault-downloads-remaining"), "2");

  const rMeta = await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}/meta`);
  assert.equal(rMeta.status, 200);
  const metaJson = await rMeta.json();
  assert.deepEqual(Object.keys(metaJson).sort(), ["bytes", "downloadsRemaining", "expiresAt", "id"]);
  assert.equal(metaJson.downloadsRemaining, 2);

  // First download
  const d1 = await openShareLink(share.url, { fetchImpl: h.fetchImpl });
  assert.deepEqual(d1.plaintext, SAMPLE_PLAINTEXT);
  assert.equal(d1.downloadsRemaining, 1);
  assert.equal(h.r2.has(`free/${share.id}`), true, "R2 blob must remain until final download");

  // Second (final) download
  const d2 = await openShareLink(share.url, { fetchImpl: h.fetchImpl });
  assert.deepEqual(d2.plaintext, SAMPLE_PLAINTEXT);
  assert.equal(d2.downloadsRemaining, 0);
  await h.flushWaitUntil();
  assert.equal(h.r2.has(`free/${share.id}`), false, "R2 blob must be purged after final download");

  // Third download -> 410 Gone
  assert.equal((await h.fetchImpl(`https://brave.new/api/v1/blobs/${share.id}`)).status, 410);
  await assert.rejects(() => openShareLink(share.url, { fetchImpl: h.fetchImpl }), /expired or burned/);
});

test("12. Machine-native discovery (/api/openapi.json, /server-card, /.well-known/mcp/server-card.json) + X-TTL-Seconds/X-Max-Downloads + /api/v1/account alias", async () => {
  const h = createHarness();

  // OpenAPI 3.1.0 schema
  const rOpenApi = await h.fetchImpl("https://brave.new/api/openapi.json");
  assert.equal(rOpenApi.status, 200);
  assert.match(rOpenApi.headers.get("content-type") ?? "", /^application\/json\b/i);
  assert.equal(rOpenApi.headers.get("cache-control"), "public, max-age=300");
  const openApi = await rOpenApi.json();
  assert.equal(openApi.openapi, "3.1.0");
  for (const requiredPath of [
    "/api/v1/health",
    "/api/v1/blobs",
    "/api/v1/blobs/{id}",
    "/api/v1/blobs/{id}/meta",
    "/api/v1/account/status",
    "/api/v1/account",
    "/api/v1/account/rotate",
    "/api/v1/checkout/session",
    "/api/v1/billing/portal",
    "/api/v1/stripe/webhook",
    "/api/spec.json",
    "/api/proofs.json",
    "/api/kats.json",
    "/api/openapi.json",
    "/server-card",
  ]) {
    assert.ok(openApi.paths[requiredPath], `OpenAPI schema missing path: ${requiredPath}`);
  }

  // MCP SEP-2127 server card on BOTH /server-card and /.well-known/mcp/server-card.json
  for (const cardPath of ["/server-card", "/.well-known/mcp/server-card.json"]) {
    const rCard = await h.fetchImpl(`https://brave.new${cardPath}`);
    assert.equal(rCard.status, 200, `Expected 200 for ${cardPath}`);
    assert.match(rCard.headers.get("content-type") ?? "", /^application\/json\b/i);
    assert.equal(rCard.headers.get("cache-control"), "public, max-age=300");
    const card = await rCard.json();
    assert.equal(card.name, "new.brave/pivault-mcp");
    assert.equal(card.license, "CC0-1.0");
    assert.equal(card.transport.type, "stdio");
    assert.equal(card.tools, undefined, "SEP-2127 server cards must omit static tool listings");
    assert.equal(card._meta["new.brave/discovery"].openapi, "https://brave.new/api/openapi.json");
    assert.equal(card._meta["new.brave/discovery"].skill, "https://brave.new/SKILL.md");
  }

  // Verify X-TTL-Seconds + X-Max-Downloads headers & /api/v1/account alias with active Pro token
  const proToken = "bn_pro_test_header_alias_token_0123456789abcdef";
  const proHash = await sha256Hex(proToken);
  await h.acctKv.put(
    `acct:${proHash}`,
    JSON.stringify({
      tier: "pro",
      active: true,
      subscriptionId: "sub_alias_1",
      customerId: "cus_alias_1",
      createdAt: new Date().toISOString(),
      plan: "plus_yearly",
      seats: 1,
    })
  );

  const rAcct = await h.fetchImpl("https://brave.new/api/v1/account", {
    headers: { Authorization: `Bearer ${proToken}` },
  });
  assert.equal(rAcct.status, 200);
  const acctJson = await rAcct.json();
  assert.equal(acctJson.active, true);
  assert.equal(acctJson.maxBytes, 100 * 1024 * 1024);

  const rUpload = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: {
      Authorization: `Bearer ${proToken}`,
      "Content-Type": "application/octet-stream",
      "X-TTL-Seconds": "2592000",
      "X-Max-Downloads": "25",
    },
    body: REAL_SEALED.sealedBytes,
  });
  assert.equal(rUpload.status, 201);
  const upData = await rUpload.json();
  assert.equal(upData.tier, "pro");
  assert.equal(upData.maxDownloads, 25);
  assert.equal(h.r2.has(`pro/${upData.id}`), true);
});

test("13. [v1.0.2 Hardening] HTTP->HTTPS 301 redirect, HSTS on every response, /.well-known/security.txt, and 10/hr hashed-IP anonymous upload rate limit", async () => {
  const h = createHarness();
  const EXPECTED_HSTS = "max-age=31536000; includeSubDomains; preload";

  // A. HTTP -> HTTPS 301 redirect on production host (with HSTS header)
  const rHttp = await h.fetchImpl("http://brave.new/plus?tab=yearly");
  assert.equal(rHttp.status, 301);
  assert.equal(rHttp.headers.get("location"), "https://brave.new/plus?tab=yearly");
  assert.equal(rHttp.headers.get("strict-transport-security"), EXPECTED_HSTS);

  // Local development hosts MUST NOT redirect
  for (const localUrl of [
    "http://localhost/api/v1/health",
    "http://127.0.0.1/api/v1/health",
    "http://brave-local.test/api/v1/health",
  ]) {
    const rLocal = await h.fetchImpl(localUrl);
    assert.equal(rLocal.status, 200, `Local host must not 301 redirect: ${localUrl}`);
    assert.equal(rLocal.headers.get("strict-transport-security"), EXPECTED_HSTS);
  }

  // B. HSTS present on every response type (HTML, API, 404, static assets, security.txt)
  for (const [p, expectedStatus] of [
    ["/", 200],
    ["/plus", 200],
    ["/api/v1/health", 200],
    ["/api/v1/missing", 404],
    ["/styles.css", 200],
    ["/.well-known/security.txt", 200],
  ]) {
    const res = await h.fetchImpl(`https://brave.new${p}`);
    assert.equal(res.status, expectedStatus, `Unexpected status for ${p}`);
    assert.equal(res.headers.get("strict-transport-security"), EXPECTED_HSTS, `Missing HSTS on ${p}`);
  }

  // C. RFC 9116 /.well-known/security.txt content and headers (GET and HEAD)
  const rSec = await h.fetchImpl("https://brave.new/.well-known/security.txt");
  assert.equal(rSec.status, 200);
  assert.match(rSec.headers.get("content-type") ?? "", /^text\/plain;\s*charset=utf-8$/i);
  const secBody = await rSec.text();
  assert.ok(secBody.includes("Canonical: https://brave.new/.well-known/security.txt"));
  assert.ok(secBody.includes("Contact: mailto:security@brave.new"));
  assert.ok(secBody.includes("Policy: https://github.com/jonashertner/pi-hqc/blob/main/SECURITY.md"));
  assert.ok(secBody.includes("Expires: 2027-12-08T23:59:59.000Z"));
  const rSecHead = await h.fetchImpl("https://brave.new/.well-known/security.txt", { method: "HEAD" });
  assert.equal(rSecHead.status, 200);
  assert.equal(rSecHead.headers.get("strict-transport-security"), EXPECTED_HSTS);

  // D. Real anonymous upload rate limit (10/hr per SHA-256 hashed CF-Connecting-IP; zero plaintext IP stored)
  const testIp = "203.0.113.42";
  for (let i = 0; i < 10; i++) {
    const rOk = await h.fetchImpl("https://brave.new/api/v1/blobs", {
      method: "POST",
      headers: {
        "CF-Connecting-IP": testIp,
        "Content-Type": "application/octet-stream",
      },
      body: REAL_SEALED.sealedBytes,
    });
    assert.equal(rOk.status, 201, `Anonymous upload #${i + 1} should succeed`);
  }

  // 11th anonymous upload from same IP -> 429 Too Many Requests with Retry-After
  const r429 = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: {
      "CF-Connecting-IP": testIp,
      "Content-Type": "application/octet-stream",
    },
    body: REAL_SEALED.sealedBytes,
  });
  assert.equal(r429.status, 429);
  assert.equal(r429.headers.get("strict-transport-security"), EXPECTED_HSTS);
  const retryAfter = Number(r429.headers.get("retry-after"));
  assert.ok(Number.isInteger(retryAfter) && retryAfter >= 1 && retryAfter <= 3600);
  const err429 = await r429.json();
  assert.equal(err429.limit, 10);
  assert.match(err429.error, /rate limit/i);

  // Raw IP must NEVER be stored in KV keys or values
  let foundRlKey = false;
  for (const [k, entry] of h.acctKv.store.entries()) {
    assert.equal(k.includes(testIp), false, "Raw IP must never appear in KV key");
    assert.equal(entry.value.includes(testIp), false, "Raw IP must never appear in KV value");
    if (k.startsWith("rl:anon:")) {
      foundRlKey = true;
      assert.equal(entry.expirationTtl, 3600);
    }
  }
  assert.equal(foundRlKey, true, "Expected rl:anon:<ipHash>:<hourBucket> key in KV");

  // Different anonymous IP still succeeds
  const rOtherIp = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: {
      "CF-Connecting-IP": "198.51.100.7",
      "Content-Type": "application/octet-stream",
    },
    body: REAL_SEALED.sealedBytes,
  });
  assert.equal(rOtherIp.status, 201);

  // Authenticated Pro token from the rate-limited IP bypasses anonymous limit
  const proToken = "bn_pro_rate_limit_bypass_token_0123456789abcdef";
  const proHash = await sha256Hex(proToken);
  await h.acctKv.put(
    `acct:${proHash}`,
    JSON.stringify({
      tier: "pro",
      active: true,
      subscriptionId: "sub_rl_1",
      customerId: "cus_rl_1",
      createdAt: new Date().toISOString(),
      plan: "plus_monthly",
      seats: 1,
    })
  );
  const rProSameIp = await h.fetchImpl("https://brave.new/api/v1/blobs", {
    method: "POST",
    headers: {
      "CF-Connecting-IP": testIp,
      Authorization: `Bearer ${proToken}`,
      "Content-Type": "application/octet-stream",
    },
    body: REAL_SEALED.sealedBytes,
  });
  assert.equal(rProSameIp.status, 201);
});
