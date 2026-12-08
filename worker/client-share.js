/**
 * brave.new+ Zero-Knowledge Encrypted Link Client Module
 *
 * Security invariant:
 *   - Generates a fresh 32-byte ephemeral seed client-side, derives the triple-hybrid
 *     keypair via pivaultKeyGenFromSeed(seed) (SHAKE256("brave-new-share-v1" || seed)),
 *     seals plaintext into a C11-compatible .pivault container, and zeroes secBytes
 *     immediately before uploading ciphertext to /api/v1/blobs.
 *   - Places ONLY #k=<43 base64url chars> (the 32-byte ephemeral seed) into the URL
 *     fragment (~88 chars total), which RFC 3986 never transmits in HTTP requests.
 *   - On open, fetches ciphertext FIRST and wipes window.location.hash via
 *     history.replaceState ONLY after res.ok succeeds, then re-derives secBytes,
 *     decrypts locally, and zeroes both seed and secBytes in finally.
 */

const PIVAULT_MAGIC = "PIVAULT1";
const PIVAULT_MIN_BYTES = 19676; // 19,655 B header + 21 B minimum final GCM chunk
const SHARE_SEED_BYTES = 32;
const SHARE_SEED_B64URL_LEN = 43;
const BLOB_ID_RE = /^\/s\/([A-Za-z0-9_-]{16,64})\/?$/;

export function base64UrlEncode(bytes) {
  const src = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const parts = [];
  for (let i = 0; i < src.length; i += 8192) {
    const end = Math.min(src.length, i + 8192);
    let chunk = "";
    for (let j = i; j < end; j++) chunk += String.fromCharCode(src[j]);
    parts.push(chunk);
  }
  return btoa(parts.join("")).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

export function base64UrlDecode(str) {
  if (typeof str !== "string" || !/^[A-Za-z0-9_-]+$/.test(str)) {
    throw new Error("Invalid base64url key fragment");
  }
  const pad = (4 - (str.length % 4)) % 4;
  const b64 = str.replace(/-/g, "+").replace(/_/g, "/") + "=".repeat(pad);
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function assertPivaultContainer(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength < PIVAULT_MIN_BYTES) {
    throw new Error("Refusing upload: input is not a sealed .pivault container");
  }
  for (let i = 0; i < PIVAULT_MAGIC.length; i++) {
    if (bytes[i] !== PIVAULT_MAGIC.charCodeAt(i)) {
      throw new Error("Refusing upload: missing PIVAULT1 header magic");
    }
  }
}

let cachedCryptoModule = null;

async function loadCryptoEngine() {
  if (cachedCryptoModule) return cachedCryptoModule;
  try {
    cachedCryptoModule = await import("./crypto-engine.js");
  } catch {
    cachedCryptoModule = await import("../site/crypto-engine.js");
  }
  return cachedCryptoModule;
}

async function resolveCrypto(opts) {
  const needEngine =
    typeof opts.keyGenFromSeed !== "function" ||
    typeof opts.encrypt !== "function" ||
    typeof opts.decrypt !== "function";
  const mod = needEngine ? await loadCryptoEngine() : null;
  return {
    keyGenFromSeed: opts.keyGenFromSeed ?? mod.pivaultKeyGenFromSeed,
    encrypt: opts.encrypt ?? mod.pivaultEncrypt,
    decrypt: opts.decrypt ?? mod.pivaultDecrypt,
  };
}

function toPlaintextBytes(input) {
  if (input instanceof Uint8Array) return input;
  if (input instanceof ArrayBuffer) return new Uint8Array(input);
  if (ArrayBuffer.isView(input)) return new Uint8Array(input.buffer, input.byteOffset, input.byteLength);
  throw new TypeError("Plaintext must be a Uint8Array or ArrayBuffer");
}

export function parseShareUrl(rawUrl) {
  const parsed = new URL(rawUrl, typeof window !== "undefined" ? window.location.origin : "https://brave.new");
  const m = BLOB_ID_RE.exec(parsed.pathname);
  if (!m) throw new Error("Invalid brave.new share URL path (expected /s/<id>)");
  const hash = parsed.hash.startsWith("#") ? parsed.hash.slice(1) : parsed.hash;
  const params = new URLSearchParams(hash);
  const keyFragment = params.get("k");
  if (!keyFragment) throw new Error("Missing #k=<seed> decryption fragment in URL");
  return { id: m[1], keyFragment, origin: parsed.origin };
}

export async function createShareLink(plaintextBytes, opts = {}) {
  const pt = toPlaintextBytes(plaintextBytes);
  const { keyGenFromSeed, encrypt } = await resolveCrypto(opts);

  const seed = new Uint8Array(SHARE_SEED_BYTES);
  if (opts.seed != null) {
    const provided = toPlaintextBytes(opts.seed);
    if (provided.byteLength !== SHARE_SEED_BYTES) {
      throw new Error(`Invalid share seed length: expected ${SHARE_SEED_BYTES} bytes`);
    }
    seed.set(provided);
  } else {
    crypto.getRandomValues(seed);
  }

  let secBytes = null;
  try {
    const kp = keyGenFromSeed(seed);
    secBytes = kp.secFile;
    const sealed = await encrypt(kp.pubFile, pt, opts.encryptOptions);
    // Zero ephemeral secret key material immediately before network upload.
    secBytes.fill(0);
    secBytes = null;

    const ct = sealed.sealedBytes instanceof Uint8Array ? sealed.sealedBytes : new Uint8Array(sealed.sealedBytes);
    assertPivaultContainer(ct);

    const apiBase = (opts.apiBase ?? (typeof window !== "undefined" ? window.location.origin : "https://brave.new")).replace(/\/$/, "");
    const fetchFn = opts.fetchImpl ?? globalThis.fetch;
    const headers = new Headers({
      "Content-Type": "application/octet-stream",
      "Content-Length": String(ct.byteLength),
    });
    if (opts.bearerToken) headers.set("Authorization", `Bearer ${opts.bearerToken}`);
    if (opts.maxDownloads != null) headers.set("X-Vault-Max-Downloads", String(opts.maxDownloads));
    if (opts.ttl != null) headers.set("X-Vault-Ttl", String(opts.ttl));

    const res = await fetchFn(`${apiBase}/api/v1/blobs`, {
      method: "POST",
      headers,
      body: ct,
      cache: "no-store",
      referrerPolicy: "no-referrer",
    });
    const data = await res.json();
    if (!res.ok) throw new Error(data.error || `Vault upload failed (HTTP ${res.status})`);

    const keyFragment = base64UrlEncode(seed);
    return {
      id: data.id,
      url: `${data.shareUrlBase}#k=${keyFragment}`,
      shareUrlBase: data.shareUrlBase,
      bytes: data.bytes,
      expiresAt: data.expiresAt,
      maxDownloads: data.maxDownloads,
      deleteToken: data.deleteToken,
      headerSha256: data.headerSha256,
      headerSha3_256: sealed.headerSha3_256,
      recipientFingerprint: kp.fingerprint,
      tier: data.tier,
    };
  } finally {
    seed.fill(0);
    if (secBytes) secBytes.fill(0);
  }
}

export async function openShareLink(rawUrl, opts = {}) {
  const targetUrl = rawUrl ?? (typeof window !== "undefined" ? window.location.href : "");
  const { id, keyFragment, origin } = parseShareUrl(targetUrl);

  const seed = base64UrlDecode(keyFragment);
  if (keyFragment.length !== SHARE_SEED_B64URL_LEN || seed.byteLength !== SHARE_SEED_BYTES) {
    seed.fill(0);
    throw new Error(`Invalid #k= ephemeral seed length (expected ${SHARE_SEED_BYTES} bytes / ${SHARE_SEED_B64URL_LEN} base64url chars)`);
  }

  let secBytes = null;
  try {
    const apiBase = (opts.apiBase ?? origin).replace(/\/$/, "");
    const fetchFn = opts.fetchImpl ?? globalThis.fetch;
    const res = await fetchFn(`${apiBase}/api/v1/blobs/${encodeURIComponent(id)}`, {
      method: "GET",
      cache: "no-store",
      referrerPolicy: "no-referrer",
    });
    if (res.status === 410) throw new Error("This encrypted link has expired or burned after reading.");
    if (res.status === 404) throw new Error("Encrypted link not found.");
    if (!res.ok) throw new Error(`Failed to fetch encrypted blob (HTTP ${res.status})`);

    // Wipe #k= fragment ONLY after res.ok succeeds so transient network failures do not destroy the key.
    if (typeof window !== "undefined" && typeof window.history?.replaceState === "function" && window.location.hash) {
      window.history.replaceState(null, "", window.location.pathname + window.location.search);
    }

    const ctBytes = new Uint8Array(await res.arrayBuffer());
    const { keyGenFromSeed, decrypt } = await resolveCrypto(opts);
    const derived = keyGenFromSeed(seed);
    secBytes = derived.secFile;
    const decrypted = await decrypt(secBytes, ctBytes, opts.decryptOptions);
    const remHeader = res.headers.get("X-Vault-Downloads-Remaining");
    return {
      id,
      ...decrypted,
      downloadsRemaining: remHeader !== null ? Number(remHeader) : null,
      expiresAt: res.headers.get("X-Vault-Expires-At"),
    };
  } finally {
    seed.fill(0);
    if (secBytes) secBytes.fill(0);
  }
}

export async function deleteShareLink(id, deleteToken, opts = {}) {
  const apiBase = (opts.apiBase ?? (typeof window !== "undefined" ? window.location.origin : "https://brave.new")).replace(/\/$/, "");
  const fetchFn = opts.fetchImpl ?? globalThis.fetch;
  const res = await fetchFn(`${apiBase}/api/v1/blobs/${encodeURIComponent(id)}`, {
    method: "DELETE",
    headers: { "X-Delete-Token": deleteToken },
    cache: "no-store",
    referrerPolicy: "no-referrer",
  });
  const data = await res.json();
  if (!res.ok) throw new Error(data.error || `Delete failed (HTTP ${res.status})`);
  return data;
}
