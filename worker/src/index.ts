import { VaultBlobDO } from "./blob-do.ts";
import {
  handleAccountStatus,
  handleCreateBillingPortal,
  handleCreateCheckoutSession,
  handleRotateToken,
} from "./checkout-routes.ts";
import type { AccountRecord, Env, SubscriptionIndex, VaultBlobRecord, VaultTier } from "./env.ts";

export { VaultBlobDO };

const ENC = new TextEncoder();
const PIVAULT_MAGIC = [0x50, 0x49, 0x56, 0x41, 0x55, 0x4c, 0x54, 0x31]; // "PIVAULT1"
const HDR_BYTES = 19655;
const MIN_PIVAULT_BYTES = HDR_BYTES + 21; // 19,655 B header + 4 B ptLen + 1 B finalFlag + 16 B GCM tag
const FREE_BYTES = 5 * 1024 * 1024;
const PRO_BYTES = 100 * 1024 * 1024;
const UNBOUNDED_CAP = 16 * 1024 * 1024;
const FREE_TTL = 86400; // 24h
const PRO_TTL = 315360000; // 10y
const MIN_TTL = 60;
const ANON_UPLOAD_LIMIT_PER_HOUR = 10;
const ANON_RATE_WINDOW_SEC = 3600;
const HSTS_HEADER = "max-age=31536000; includeSubDomains; preload";
const STRIPE_MAX_BYTES = 256 * 1024;
const STRIPE_SIG_MAX_LEN = 1024;
const STRIPE_MAX_V1 = 8;
const ID_RE = /^[A-Za-z0-9_-]{16,64}$/;
const LOWER_HEX64_RE = /^[0-9a-f]{64}$/;
const REVOCATION_STATUSES = new Set(["canceled", "unpaid", "past_due"]);
const SHARE_CSP =
  "default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self' data:; " +
  "font-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'; " +
  "form-action 'none'; frame-ancestors 'none';";
const SEC_HDR: Record<string, string> = {
  "Cache-Control": "no-store",
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "no-referrer",
  "Strict-Transport-Security": HSTS_HEADER,
};

function withHsts(res: Response): Response {
  const headers = new Headers(res.headers);
  headers.set("Strict-Transport-Security", HSTS_HEADER);
  return new Response(res.body, {
    status: res.status,
    statusText: res.statusText,
    headers,
  });
}

function isLocalHostname(hostname: string): boolean {
  const h = hostname.toLowerCase();
  return h === "localhost" || h === "127.0.0.1" || h.endsWith(".test");
}

async function checkAnonUploadRateLimit(req: Request, env: Env): Promise<Response | null> {
  const rawIp =
    (req.headers.get("cf-connecting-ip") ??
      req.headers.get("x-forwarded-for")?.split(",")[0] ??
      "unknown").trim() || "unknown";
  const ipHash = toHex(await sha256(`rl-anon-v1:${rawIp}`));
  const nowSec = Math.floor(Date.now() / 1000);
  const hourBucket = Math.floor(nowSec / ANON_RATE_WINDOW_SEC);
  const rlKey = `rl:anon:${ipHash}:${hourBucket}`;
  const rawCount = await env.VAULT_ACCOUNTS.get(rlKey, "text");
  const current = rawCount && /^\d+$/.test(rawCount) ? Number(rawCount) : 0;
  if (current >= ANON_UPLOAD_LIMIT_PER_HOUR) {
    const retryAfter = Math.max(1, (hourBucket + 1) * ANON_RATE_WINDOW_SEC - nowSec);
    return Response.json(
      {
        error: "Anonymous upload rate limit exceeded (10 uploads per hour). Retry later or use a brave.new+ token.",
        limit: ANON_UPLOAD_LIMIT_PER_HOUR,
        windowSeconds: ANON_RATE_WINDOW_SEC,
        retryAfter,
      },
      {
        status: 429,
        headers: {
          ...SEC_HDR,
          "Retry-After": String(retryAfter),
        },
      }
    );
  }
  await env.VAULT_ACCOUNTS.put(rlKey, String(current + 1), { expirationTtl: ANON_RATE_WINDOW_SEC });
  return null;
}

const json = (data: unknown, status = 200) => Response.json(data, { status, headers: SEC_HDR });
const u16 = (b: Uint8Array, o: number) => b[o]! | (b[o + 1]! << 8);
const u32 = (b: Uint8Array, o: number) => (b[o]! | (b[o + 1]! << 8) | (b[o + 2]! << 16) | (b[o + 3]! << 24)) >>> 0;
const toHex = (b: Uint8Array) => Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
const posInt = (raw: string | null | undefined, fb: number) =>
  raw && /^\d+$/.test(raw) && Number.isSafeInteger(Number(raw)) && Number(raw) > 0 ? Number(raw) : fb;

function randB64Url(n: number): string {
  const b = crypto.getRandomValues(new Uint8Array(n));
  return btoa(String.fromCharCode(...b)).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

async function sha256(data: Uint8Array | string): Promise<Uint8Array> {
  const src = typeof data === "string" ? ENC.encode(data) : data;
  const copy = new Uint8Array(src.byteLength);
  copy.set(src);
  return new Uint8Array(await crypto.subtle.digest("SHA-256", copy));
}

async function ctEqual(a: string, b: string): Promise<boolean> {
  const [ha, hb] = await Promise.all([sha256(a), sha256(b)]);
  const subtle = crypto.subtle as SubtleCrypto & { timingSafeEqual?: (x: ArrayBufferView, y: ArrayBufferView) => boolean };
  if (typeof subtle.timingSafeEqual === "function") return subtle.timingSafeEqual(ha, hb);
  let diff = 0;
  for (let i = 0; i < ha.length; i++) diff |= ha[i]! ^ hb[i]!;
  return diff === 0;
}

function validPivaultHeader(h: Uint8Array): boolean {
  const chunk = h.byteLength >= HDR_BYTES ? u32(h, 12) : 0;
  return h.byteLength >= HDR_BYTES && PIVAULT_MAGIC.every((v, i) => h[i] === v) &&
    u16(h, 8) === 1 && u16(h, 10) === 0x0105 && chunk > 0 && chunk <= 16 * 1024 * 1024 &&
    u32(h, 64) === 32 && u32(h, 68) === 1568 && u32(h, 72) === 17975;
}

async function pumpChunks(
  initial: Uint8Array[], reader: ReadableStreamDefaultReader<Uint8Array>,
  limit: number, onChunk: (chunk: Uint8Array) => Promise<void> | void,
  signal?: AbortSignal
): Promise<number> {
  let total = 0;
  const emit = async (c: Uint8Array) => {
    if (signal?.aborted) throw signal.reason instanceof Error ? signal.reason : new Error("ABORTED");
    if (!c.byteLength) return;
    total += c.byteLength;
    if (total > limit) throw new Error("OVERFLOW");
    await onChunk(c);
  };
  for (const c of initial) await emit(c);
  while (true) {
    if (signal?.aborted) throw signal.reason instanceof Error ? signal.reason : new Error("ABORTED");
    const { done, value } = await reader.read();
    if (done) return total;
    if (value) await emit(value);
  }
}

async function resolveTier(req: Request, env: Env): Promise<{ tier: VaultTier; maxBytes: number; maxTtl: number } | null> {
  const auth = req.headers.get("authorization");
  if (auth === null) return { tier: "free_trial", maxBytes: posInt(env.MAX_FREE_BYTES, FREE_BYTES), maxTtl: FREE_TTL };
  if (!auth.startsWith("Bearer ") || auth.length <= 7) return null;
  const acct = await env.VAULT_ACCOUNTS.get<AccountRecord>(`acct:${toHex(await sha256(auth.slice(7).trim()))}`, "json");
  if (!acct?.active || (acct.tier !== "pro" && acct.tier !== "teams")) return null;
  return { tier: "pro", maxBytes: posInt(env.MAX_PRO_BYTES, PRO_BYTES), maxTtl: PRO_TTL };
}

async function storeBlobStream(
  r2Key: string, header: Uint8Array, leftover: Uint8Array, reader: ReadableStreamDefaultReader<Uint8Array>,
  declaredLen: number | null, maxBytes: number, env: Env
): Promise<{ bytes: number } | { status: number; error: string }> {
  const r2Opts = { httpMetadata: { contentType: "application/octet-stream" } };
  const cap = declaredLen ?? Math.min(maxBytes, UNBOUNDED_CAP);
  try {
    if (declaredLen !== null && typeof FixedLengthStream === "function") {
      const fls = new FixedLengthStream(declaredLen);
      const writer = fls.writable.getWriter();
      const ac = new AbortController();
      const abortAll = async (err: unknown) => {
        if (!ac.signal.aborted) ac.abort(err);
        await writer.abort(err).catch(() => {});
        await reader.cancel().catch(() => {});
      };
      const pump = pumpChunks([header, leftover], reader, declaredLen, (c) => writer.write(c), ac.signal)
        .then(async (n) => {
          if (n !== declaredLen) throw new Error("MISMATCH");
          await writer.close();
          return n;
        })
        .catch(async (e) => {
          await abortAll(e);
          throw e;
        });
      const putPromise = env.VAULT_BLOBS.put(r2Key, fls.readable, r2Opts).catch(async (e) => {
        await abortAll(e);
        throw e;
      });
      const [pumpRes, putRes] = await Promise.allSettled([pump, putPromise]);
      if (
        pumpRes.status === "rejected" &&
        pumpRes.reason instanceof Error &&
        (pumpRes.reason.message === "OVERFLOW" || pumpRes.reason.message === "MISMATCH")
      ) {
        throw pumpRes.reason;
      }
      if (putRes.status === "rejected") throw putRes.reason;
      if (pumpRes.status === "rejected") throw pumpRes.reason;
      return { bytes: pumpRes.value };
    }
    const chunks: Uint8Array[] = [];
    const total = await pumpChunks([header, leftover], reader, cap, (c) => { chunks.push(c); });
    if (declaredLen !== null && total !== declaredLen) return { status: 400, error: "Payload did not match Content-Length" };
    if (total < MIN_PIVAULT_BYTES) return { status: 400, error: "Invalid .pivault container: missing encrypted payload chunk (< 19,676 B)" };
    const buf = new Uint8Array(total);
    for (let off = 0, i = 0; i < chunks.length; off += chunks[i++]!.byteLength) buf.set(chunks[i]!, off);
    await env.VAULT_BLOBS.put(r2Key, buf, r2Opts);
    return { bytes: total };
  } catch (e) {
    await reader.cancel().catch(() => {});
    await env.VAULT_BLOBS.delete(r2Key).catch(() => {});
    const m = e instanceof Error ? e.message : "";
    if (m === "OVERFLOW") return cap < maxBytes && declaredLen === null
      ? { status: 411, error: "Content-Length required above 16 MiB" }
      : { status: 413, error: "Payload exceeds size limit" };
    if (m === "MISMATCH") return { status: 400, error: "Payload did not match Content-Length" };
    throw e;
  }
}

function getBlobStub(id: string, env: Env): DurableObjectStub {
  return env.VAULT_BLOB_DO.get(env.VAULT_BLOB_DO.idFromName(id));
}

async function handleUpload(req: Request, url: URL, env: Env): Promise<Response> {
  const access = await resolveTier(req, env);
  if (!access) return json({ error: "Invalid or revoked bearer token" }, 401);
  if (access.tier === "free_trial") {
    const limited = await checkAnonUploadRateLimit(req, env);
    if (limited) return limited;
  }
  if (!req.body) return json({ error: "Empty request body" }, 400);

  const rawDl =
    req.headers.get("x-vault-max-downloads") ??
    req.headers.get("x-max-downloads") ??
    url.searchParams.get("maxDownloads");
  const rawTtl =
    req.headers.get("x-vault-ttl") ??
    req.headers.get("x-ttl-seconds") ??
    url.searchParams.get("ttl");
  const maxDownloads = rawDl === null ? 1 : posInt(rawDl, -1);
  const ttl = rawTtl === null ? access.maxTtl : posInt(rawTtl, -1);
  if (maxDownloads < 1 || maxDownloads > (access.tier === "pro" ? 10000 : 100)) return json({ error: "Invalid maxDownloads" }, 400);
  if (ttl < MIN_TTL || ttl > access.maxTtl) return json({ error: "Invalid ttl" }, 400);

  const rawLen = req.headers.get("content-length");
  let declaredLen: number | null = null;
  if (rawLen !== null) {
    if (!/^\d+$/.test(rawLen)) return json({ error: "Invalid Content-Length" }, 400);
    declaredLen = Number(rawLen);
    if (declaredLen < MIN_PIVAULT_BYTES) return json({ error: "Payload smaller than minimum 19,676-byte .pivault container" }, 400);
    if (declaredLen > access.maxBytes) return json({ error: "Payload exceeds tier limit", maxBytes: access.maxBytes }, 413);
  }

  const reader = req.body.getReader();
  const header = new Uint8Array(HDR_BYTES);
  let filled = 0;
  let leftover = new Uint8Array(0);
  while (filled < HDR_BYTES) {
    const { done, value } = await reader.read();
    if (done) return json({ error: "Invalid .pivault container: truncated header (< 19,655 B)" }, 400);
    if (!value?.byteLength) continue;
    const take = Math.min(HDR_BYTES - filled, value.byteLength);
    header.set(value.subarray(0, take), filled);
    filled += take;
    if (take < value.byteLength) leftover = value.subarray(take);
  }
  if (!validPivaultHeader(header)) {
    await reader.cancel().catch(() => {});
    return json({ error: "Invalid .pivault container: expected PIVAULT1 v1 suite 0x0105" }, 400);
  }

  const id = randB64Url(16);
  const r2Key = access.tier === "pro" ? `pro/${id}` : `free/${id}`;
  const deleteToken = randB64Url(24);
  const [headerSha256, deleteTokenHash, stored] = await Promise.all([
    sha256(header).then(toHex),
    sha256(deleteToken).then(toHex),
    storeBlobStream(r2Key, header, leftover, reader, declaredLen, access.maxBytes, env),
  ]);
  if ("error" in stored) return json({ error: stored.error }, stored.status);

  const now = Date.now();
  const expiresAtMs = now + ttl * 1000;
  const record: VaultBlobRecord = {
    id,
    r2Key,
    bytes: stored.bytes,
    createdAt: new Date(now).toISOString(),
    expiresAt: new Date(expiresAtMs).toISOString(),
    expiresAtMs,
    maxDownloads,
    downloadsRemaining: maxDownloads,
    headerSha256,
    deleteTokenHash,
    tier: access.tier,
  };

  try {
    const stub = getBlobStub(id, env);
    const initRes = await stub.fetch("https://vault-blob.internal/init", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(record),
    });
    if (!initRes.ok) throw new Error(`Durable Object init failed (${initRes.status})`);
  } catch (e) {
    await env.VAULT_BLOBS.delete(r2Key).catch(() => {});
    throw e;
  }

  console.log(JSON.stringify({ event: "blob_stored", id, r2Key, bytes: stored.bytes, tier: access.tier, maxDownloads, ttl }));
  return json({
    id,
    shareUrlBase: `${url.origin}/s/${id}`,
    bytes: stored.bytes,
    expiresAt: record.expiresAt,
    maxDownloads,
    deleteToken,
    headerSha256,
    tier: access.tier,
  }, 201);
}

interface ClaimResponse {
  allowed: boolean;
  reason?: "not_found" | "expired" | "exhausted";
  id?: string;
  r2Key?: string;
  bytes?: number;
  expiresAt?: string;
  headerSha256?: string;
  downloadsRemaining?: number;
  burnNow?: boolean;
}

async function handleDownload(id: string, env: Env, ctx: ExecutionContext): Promise<Response> {
  const stub = getBlobStub(id, env);
  const claimRes = await stub.fetch("https://vault-blob.internal/claim", { method: "POST" });
  const claim = (await claimRes.json()) as ClaimResponse;

  if (claimRes.status === 404) return json({ error: "Vault blob not found" }, 404);
  if (claimRes.status === 410) {
    if (claim.reason === "expired" && typeof claim.r2Key === "string") {
      await env.VAULT_BLOBS.delete(claim.r2Key);
    }
    return json({ error: "Vault blob expired or download limit exhausted" }, 410);
  }
  if (!claimRes.ok || !claim.allowed || !claim.r2Key || typeof claim.bytes !== "number" || !claim.expiresAt || !claim.headerSha256) {
    return json({ error: "Internal server error" }, 500);
  }

  const obj = await env.VAULT_BLOBS.get(claim.r2Key);
  if (!obj) return json({ error: "Vault blob gone" }, 410);

  const remaining = claim.downloadsRemaining ?? 0;
  let stream: ReadableStream<Uint8Array> = obj.body;
  if (claim.burnNow) {
    let purged = false;
    const r2KeyToPurge = claim.r2Key;
    const purge = async () => {
      if (!purged) {
        purged = true;
        await env.VAULT_BLOBS.delete(r2KeyToPurge);
      }
    };
    const ts = new TransformStream<Uint8Array, Uint8Array>({
      async flush() {
        await purge();
      },
    });
    ctx.waitUntil(obj.body.pipeTo(ts.writable).catch(() => {}).finally(() => purge().catch(() => {})));
    stream = ts.readable;
  }

  console.log(JSON.stringify({ event: "blob_downloaded", id, downloadsRemaining: remaining }));
  return new Response(stream, {
    status: 200,
    headers: {
      ...SEC_HDR,
      "Content-Type": "application/octet-stream",
      "Content-Length": String(claim.bytes),
      "X-Vault-Downloads-Remaining": String(remaining),
      "X-Vault-Expires-At": claim.expiresAt,
      "X-Vault-Header-Sha256": claim.headerSha256,
    },
  });
}

async function handleMeta(id: string, isHead: boolean, env: Env, ctx: ExecutionContext): Promise<Response> {
  const stub = getBlobStub(id, env);
  const metaRes = await stub.fetch("https://vault-blob.internal/meta", { method: "GET" });
  const data = (await metaRes.json()) as {
    id?: string;
    bytes?: number;
    expiresAt?: string;
    downloadsRemaining?: number;
    reason?: string;
    r2Key?: string;
  };
  if (metaRes.status === 404) {
    return isHead ? new Response(null, { status: 404, headers: SEC_HDR }) : json({ error: "Not found" }, 404);
  }
  if (metaRes.status === 410) {
    if (data.reason === "expired" && typeof data.r2Key === "string") {
      ctx.waitUntil(env.VAULT_BLOBS.delete(data.r2Key));
    }
    return isHead ? new Response(null, { status: 410, headers: SEC_HDR }) : json({ error: "Gone" }, 410);
  }
  if (!metaRes.ok || !data.id || typeof data.bytes !== "number" || !data.expiresAt || typeof data.downloadsRemaining !== "number") {
    return json({ error: "Internal server error" }, 500);
  }
  return isHead
    ? new Response(null, {
        status: 200,
        headers: {
          ...SEC_HDR,
          "Content-Type": "application/octet-stream",
          "Content-Length": String(data.bytes),
          "X-Vault-Downloads-Remaining": String(data.downloadsRemaining),
          "X-Vault-Expires-At": data.expiresAt,
        },
      })
    : json({
        id: data.id,
        bytes: data.bytes,
        expiresAt: data.expiresAt,
        downloadsRemaining: data.downloadsRemaining,
      });
}

async function handleDelete(req: Request, id: string, env: Env): Promise<Response> {
  const token = req.headers.get("x-delete-token");
  if (!token) return json({ error: "Missing X-Delete-Token" }, 403);
  const deleteTokenHash = toHex(await sha256(token));
  const stub = getBlobStub(id, env);
  const delRes = await stub.fetch("https://vault-blob.internal/delete", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ deleteTokenHash }),
  });
  const del = (await delRes.json()) as { ok?: boolean; r2Key?: string; error?: string };
  if (delRes.status === 404) return json({ error: "Vault blob not found" }, 404);
  if (delRes.status === 403) return json({ error: "Invalid delete token" }, 403);
  if (!delRes.ok || !del.ok || !del.r2Key) return json({ error: "Internal server error" }, 500);
  await env.VAULT_BLOBS.delete(del.r2Key);
  console.log(JSON.stringify({ event: "blob_deleted", id, r2Key: del.r2Key }));
  return json({ deleted: true, id });
}

function extractInvoiceSubscriptionId(obj: Record<string, unknown>): string {
  if (typeof obj.subscription === "string" && obj.subscription) return obj.subscription;
  const parent = obj.parent;
  if (typeof parent === "object" && parent !== null) {
    const subDetails = (parent as Record<string, unknown>).subscription_details;
    if (typeof subDetails === "object" && subDetails !== null) {
      const sub = (subDetails as Record<string, unknown>).subscription;
      if (typeof sub === "string" && sub) return sub;
    }
  }
  return "";
}

async function revokeSubscription(subscriptionId: string, env: Env): Promise<Response> {
  if (!subscriptionId) return json({ error: "Missing subscription id" }, 400);
  const sub = await env.VAULT_ACCOUNTS.get<SubscriptionIndex>(`sub:${subscriptionId}`, "json");
  const hashes = Array.isArray(sub?.tokenHashes) ? sub.tokenHashes : [];
  if (sub) {
    await Promise.all([
      ...hashes.map((h) => env.VAULT_ACCOUNTS.delete(`acct:${h}`)),
      env.VAULT_ACCOUNTS.delete(`sub:${subscriptionId}`),
    ]);
  }
  console.log(JSON.stringify({ event: "stripe_revoked", subscriptionId, found: Boolean(sub), revokedCount: hashes.length }));
  return json({ received: true, action: "revoked", subscriptionId, revoked: Boolean(sub), revokedCount: hashes.length });
}

async function handleStripeWebhook(req: Request, env: Env): Promise<Response> {
  if (!env.STRIPE_WEBHOOK_SECRET) return json({ error: "Webhook secret unavailable" }, 500);
  const sig = req.headers.get("stripe-signature");
  if (!sig || !req.body || sig.length > STRIPE_SIG_MAX_LEN) {
    return json({ error: "Invalid Stripe signature" }, 401);
  }

  // Strictly bound and validate Stripe-Signature header BEFORE buffering body or running HMAC/SHA-256.
  let ts = 0;
  let tCount = 0;
  const v1s: string[] = [];
  for (const part of sig.split(",")) {
    const i = part.indexOf("=");
    if (i <= 0) continue;
    const k = part.slice(0, i).trim();
    const v = part.slice(i + 1).trim();
    if (k === "t") {
      tCount++;
      if (tCount > 1 || !/^\d+$/.test(v)) return json({ error: "Invalid Stripe signature" }, 401);
      const parsedTs = Number(v);
      if (!Number.isSafeInteger(parsedTs) || parsedTs <= 0) return json({ error: "Invalid Stripe signature" }, 401);
      ts = parsedTs;
    } else if (k === "v1" && v) {
      v1s.push(v.toLowerCase());
      if (v1s.length > STRIPE_MAX_V1) return json({ error: "Invalid Stripe signature" }, 401);
    }
  }
  if (tCount !== 1 || !v1s.length || Math.abs(Math.floor(Date.now() / 1000) - ts) > 300) {
    return json({ error: "Invalid Stripe signature" }, 401);
  }

  const chunks: Uint8Array[] = [];
  let rawLen: number;
  try {
    rawLen = await pumpChunks([], req.body.getReader(), STRIPE_MAX_BYTES, (c) => { chunks.push(c); });
  } catch (e) {
    if (e instanceof Error && e.message === "OVERFLOW") return json({ error: "Webhook payload too large" }, 413);
    throw e;
  }
  const rawBuf = new Uint8Array(rawLen);
  for (let off = 0, i = 0; i < chunks.length; off += chunks[i++]!.byteLength) rawBuf.set(chunks[i]!, off);
  const rawBody = new TextDecoder().decode(rawBuf);

  const key = await crypto.subtle.importKey("raw", ENC.encode(env.STRIPE_WEBHOOK_SECRET), { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
  const expected = toHex(new Uint8Array(await crypto.subtle.sign("HMAC", key, ENC.encode(`${ts}.${rawBody}`))));
  let valid = false;
  for (const c of v1s) {
    if (await ctEqual(c, expected)) valid = true;
  }
  if (!valid) return json({ error: "Invalid Stripe signature" }, 401);

  let event: { type?: string; data?: { object?: Record<string, unknown> } };
  try {
    event = JSON.parse(rawBody) as typeof event;
  } catch {
    return json({ error: "Malformed JSON" }, 400);
  }
  const obj = event.data?.object;
  if (!event.type || !obj) return json({ error: "Invalid Stripe event" }, 400);

  if (event.type === "checkout.session.completed" || event.type === "checkout.session.async_payment_succeeded") {
    if (obj.payment_status !== "paid") {
      console.log(JSON.stringify({ event: "stripe_checkout_pending", type: event.type, paymentStatus: obj.payment_status ?? null }));
      return json({ ok: true, received: true, pending: true, action: "pending" }, 200);
    }
    const subscriptionId = typeof obj.subscription === "string" && obj.subscription
      ? obj.subscription
      : typeof obj.id === "string"
        ? obj.id
        : "";
    const customerId = typeof obj.customer === "string" ? obj.customer : null;
    if (!subscriptionId) return json({ error: "Missing subscription id" }, 400);

    const md = (typeof obj.metadata === "object" && obj.metadata !== null ? obj.metadata : {}) as Record<string, unknown>;
    const tokenHash = typeof md.tokenHash === "string" ? md.tokenHash : "";
    if (!LOWER_HEX64_RE.test(tokenHash)) {
      return json({ error: "Missing or invalid metadata.tokenHash (expected 64 lowercase hex chars)" }, 400);
    }

    const nowIso = new Date().toISOString();
    const existingSub = await env.VAULT_ACCOUNTS.get<SubscriptionIndex>(`sub:${subscriptionId}`, "json");
    const existingHashes = Array.isArray(existingSub?.tokenHashes) ? existingSub.tokenHashes : [];
    const tokenHashes = existingHashes.includes(tokenHash) ? existingHashes : [...existingHashes, tokenHash];

    const rawPlan = md.plan;
    const plan = rawPlan === "plus_monthly" || rawPlan === "plus_yearly" || rawPlan === "teams_monthly"
      ? rawPlan
      : "plus_monthly";
    const parsedSeats = typeof md.seats === "string" ? posInt(md.seats, 1) : 1;
    const seats = plan === "teams_monthly" ? Math.min(100, Math.max(2, parsedSeats)) : 1;
    const acct: AccountRecord = { tier: "pro", active: true, subscriptionId, customerId, createdAt: nowIso, plan, seats };
    const sub: SubscriptionIndex = {
      tokenHashes,
      customerId,
      active: true,
      createdAt: existingSub?.createdAt ?? nowIso,
      updatedAt: nowIso,
    };
    await Promise.all([
      env.VAULT_ACCOUNTS.put(`acct:${tokenHash}`, JSON.stringify(acct)),
      env.VAULT_ACCOUNTS.put(`sub:${subscriptionId}`, JSON.stringify(sub)),
    ]);
    console.log(JSON.stringify({ event: "stripe_provisioned", subscriptionId, tokenCount: tokenHashes.length }));
    return json({ received: true, action: "provisioned", subscriptionId, tokenHash });
  }

  if (event.type === "customer.subscription.deleted") {
    const subscriptionId = typeof obj.id === "string" ? obj.id : "";
    return await revokeSubscription(subscriptionId, env);
  }

  if (event.type === "customer.subscription.updated") {
    const status = typeof obj.status === "string" ? obj.status : "";
    if (REVOCATION_STATUSES.has(status)) {
      const subscriptionId = typeof obj.id === "string" ? obj.id : "";
      return await revokeSubscription(subscriptionId, env);
    }
    return json({ received: true, action: "ignored", type: event.type, status });
  }

  if (event.type === "invoice.payment_failed") {
    const subscriptionId = extractInvoiceSubscriptionId(obj);
    if (!subscriptionId) {
      return json({ received: true, ignored: "non_subscription_invoice" });
    }
    return await revokeSubscription(subscriptionId, env);
  }

  return json({ received: true, action: "ignored", type: event.type });
}

export default {
  async fetch(request: Request, env: Env, ctx: ExecutionContext): Promise<Response> {
    const url = new URL(request.url);
    const { pathname } = url;
    const method = request.method;

    // Enforce HTTPS via 301 redirect for all non-local hostnames
    if (url.protocol === "http:" && !isLocalHostname(url.hostname)) {
      const httpsUrl = new URL(url.toString());
      httpsUrl.protocol = "https:";
      return withHsts(
        new Response(null, {
          status: 301,
          headers: {
            Location: httpsUrl.toString(),
            "Cache-Control": "public, max-age=3600",
            "X-Content-Type-Options": "nosniff",
            "Referrer-Policy": "no-referrer",
          },
        })
      );
    }

    try {
      let response: Response;
      if (method === "GET" && pathname === "/api/v1/health") {
        response = json({ ok: true, zeroKnowledge: true, suite: "X25519+ML-KEM-1024+pi-HQC-256" });
      } else if (method === "GET" && (pathname === "/api/v1/account/status" || pathname === "/api/v1/account")) {
        response = await handleAccountStatus(request, env);
      } else if (method === "POST" && pathname === "/api/v1/checkout/session") {
        response = await handleCreateCheckoutSession(request, env, url.origin);
      } else if (method === "POST" && pathname === "/api/v1/billing/portal") {
        response = await handleCreateBillingPortal(request, env, url.origin);
      } else if (method === "POST" && pathname === "/api/v1/account/rotate") {
        response = await handleRotateToken(request, env);
      } else if (method === "POST" && pathname === "/api/v1/blobs") {
        response = await handleUpload(request, url, env);
      } else if (method === "POST" && pathname === "/api/v1/stripe/webhook") {
        response = await handleStripeWebhook(request, env);
      } else {
        const mMeta = /^\/api\/v1\/blobs\/([^/]+)\/meta$/.exec(pathname);
        const mBlob = /^\/api\/v1\/blobs\/([^/]+)$/.exec(pathname);
        if (mMeta && method === "GET") {
          response = ID_RE.test(mMeta[1]!) ? await handleMeta(mMeta[1]!, false, env, ctx) : json({ error: "Invalid id" }, 400);
        } else if (mBlob) {
          const id = mBlob[1]!;
          if (!ID_RE.test(id)) response = json({ error: "Invalid id" }, 400);
          else if (method === "GET") response = await handleDownload(id, env, ctx);
          else if (method === "HEAD") response = await handleMeta(id, true, env, ctx);
          else if (method === "DELETE") response = await handleDelete(request, id, env);
          else response = json({ error: "Method not allowed" }, 405);
        } else if (pathname.startsWith("/api/v1/")) {
          response = json({ error: "Not found" }, 404);
        } else if ((method === "GET" || method === "HEAD") && pathname === "/.well-known/security.txt") {
          const res = await env.ASSETS.fetch(new Request(new URL("/.well-known/security.txt", url), request));
          const headers = new Headers(res.headers);
          headers.set("Content-Type", "text/plain; charset=utf-8");
          headers.set("Cache-Control", "public, max-age=3600");
          headers.set("X-Content-Type-Options", "nosniff");
          headers.set("Referrer-Policy", "no-referrer");
          response = new Response(res.body, { status: res.status, statusText: res.statusText, headers });
        } else if ((method === "GET" || method === "HEAD") && (pathname === "/server-card" || pathname === "/.well-known/mcp/server-card.json")) {
          const res = await env.ASSETS.fetch(new Request(new URL("/server-card.json", url), request));
          const headers = new Headers(res.headers);
          headers.set("Content-Type", "application/json; charset=utf-8");
          headers.set("Cache-Control", "public, max-age=300");
          headers.set("X-Content-Type-Options", "nosniff");
          headers.set("Referrer-Policy", "no-referrer");
          response = new Response(res.body, { status: res.status, statusText: res.statusText, headers });
        } else if ((method === "GET" || method === "HEAD") && pathname === "/api/openapi.json") {
          const res = await env.ASSETS.fetch(new Request(new URL("/api/openapi.json", url), request));
          const headers = new Headers(res.headers);
          headers.set("Content-Type", "application/json; charset=utf-8");
          headers.set("Cache-Control", "public, max-age=300");
          headers.set("X-Content-Type-Options", "nosniff");
          headers.set("Referrer-Policy", "no-referrer");
          response = new Response(res.body, { status: res.status, statusText: res.statusText, headers });
        } else if ((method === "GET" || method === "HEAD") && pathname === "/") {
          const res = await env.ASSETS.fetch(new Request(new URL("/index.html", url), request));
          const headers = new Headers(res.headers);
          headers.set("Content-Security-Policy", SHARE_CSP);
          headers.set("Referrer-Policy", "no-referrer");
          headers.set("X-Content-Type-Options", "nosniff");
          response = new Response(res.body, { status: res.status, statusText: res.statusText, headers });
        } else if ((method === "GET" || method === "HEAD") && (pathname === "/plus" || pathname === "/plus/")) {
          const res = await env.ASSETS.fetch(new Request(new URL("/plus.html", url), request));
          const headers = new Headers(res.headers);
          headers.set("Content-Security-Policy", SHARE_CSP);
          headers.set("Cache-Control", "no-store");
          headers.set("Referrer-Policy", "no-referrer");
          headers.set("X-Content-Type-Options", "nosniff");
          response = new Response(res.body, { status: res.status, statusText: res.statusText, headers });
        } else if ((method === "GET" || method === "HEAD") && /^\/s\/[A-Za-z0-9_-]{16,64}\/?$/.test(pathname)) {
          const res = await env.ASSETS.fetch(new Request(new URL("/index.html", url), request));
          const headers = new Headers(res.headers);
          headers.set("Content-Security-Policy", SHARE_CSP);
          headers.set("Cache-Control", "no-store");
          headers.set("Referrer-Policy", "no-referrer");
          headers.set("X-Content-Type-Options", "nosniff");
          response = new Response(res.body, { status: res.status, statusText: res.statusText, headers });
        } else {
          response = await env.ASSETS.fetch(request);
        }
      }
      return withHsts(response);
    } catch (err) {
      console.error(JSON.stringify({ event: "unhandled_error", path: pathname, method, error: err instanceof Error ? err.message : String(err) }));
      return withHsts(json({ error: "Internal server error" }, 500));
    }
  },
} satisfies ExportedHandler<Env>;
