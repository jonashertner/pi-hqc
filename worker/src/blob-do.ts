import type { Env, VaultBlobRecord, VaultTier } from "./env.ts";

const STATE_KEY = "blob";
const LOWER_HEX64_RE = /^[0-9a-f]{64}$/;
const BURN_FALLBACK_ALARM_MS = 15 * 60 * 1000; // 15-minute R2 cleanup safety net if a Worker dies mid-burn

function hexToBytes32(hex: string): Uint8Array {
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function ctHex64Equal(a: string, b: string): boolean {
  if (!LOWER_HEX64_RE.test(a) || !LOWER_HEX64_RE.test(b)) return false;
  const ba = hexToBytes32(a);
  const bb = hexToBytes32(b);
  const subtle = crypto.subtle as SubtleCrypto & {
    timingSafeEqual?: (x: ArrayBufferView, y: ArrayBufferView) => boolean;
  };
  if (typeof subtle.timingSafeEqual === "function") {
    return subtle.timingSafeEqual(ba, bb);
  }
  let diff = 0;
  for (let i = 0; i < 32; i++) diff |= ba[i]! ^ bb[i]!;
  return diff === 0;
}

function isValidTier(v: unknown): v is VaultTier {
  return v === "free_trial" || v === "pro";
}

function isValidInitRecord(v: unknown): v is VaultBlobRecord {
  if (typeof v !== "object" || v === null) return false;
  const r = v as Record<string, unknown>;
  return (
    typeof r.id === "string" && r.id.length >= 16 && r.id.length <= 64 &&
    typeof r.r2Key === "string" && (r.r2Key.startsWith("free/") || r.r2Key.startsWith("pro/")) &&
    typeof r.bytes === "number" && Number.isSafeInteger(r.bytes) && r.bytes > 0 &&
    typeof r.createdAt === "string" &&
    typeof r.expiresAt === "string" &&
    typeof r.expiresAtMs === "number" && Number.isSafeInteger(r.expiresAtMs) && r.expiresAtMs > 0 &&
    typeof r.maxDownloads === "number" && Number.isSafeInteger(r.maxDownloads) && r.maxDownloads >= 1 &&
    typeof r.downloadsRemaining === "number" && Number.isSafeInteger(r.downloadsRemaining) && r.downloadsRemaining >= 1 &&
    typeof r.headerSha256 === "string" && LOWER_HEX64_RE.test(r.headerSha256) &&
    typeof r.deleteTokenHash === "string" && LOWER_HEX64_RE.test(r.deleteTokenHash) &&
    isValidTier(r.tier)
  );
}

/**
 * Per-blob SQLite-backed Durable Object guaranteeing linearizable burn-after-reading
 * and automatic R2 expiry purging via Durable Object alarms even when unvisited.
 */
export class VaultBlobDO implements DurableObject {
  private readonly ctx: DurableObjectState;
  private readonly env: Env;

  constructor(ctx: DurableObjectState, env: Env) {
    this.ctx = ctx;
    this.env = env;
  }

  async fetch(request: Request): Promise<Response> {
    const url = new URL(request.url);
    const { pathname } = url;
    const method = request.method;

    if (method === "POST" && pathname === "/init") {
      let body: unknown;
      try {
        body = await request.json();
      } catch {
        return Response.json({ ok: false, error: "Malformed JSON" }, { status: 400 });
      }
      if (!isValidInitRecord(body)) {
        return Response.json({ ok: false, error: "Invalid blob metadata" }, { status: 400 });
      }
      const outcome = await this.ctx.storage.transaction(async (txn) => {
        const existing = await txn.get<VaultBlobRecord>(STATE_KEY);
        if (existing) {
          return { status: 409, body: { ok: false, error: "Blob already initialized" } };
        }
        await txn.put(STATE_KEY, body);
        await txn.setAlarm(body.expiresAtMs);
        return { status: 201, body: { ok: true } };
      });
      return Response.json(outcome.body, { status: outcome.status });
    }

    if (method === "POST" && pathname === "/claim") {
      const outcome = await this.ctx.storage.transaction(async (txn) => {
        const state = await txn.get<VaultBlobRecord>(STATE_KEY);
        if (!state) {
          return { status: 404, body: { allowed: false, reason: "not_found" } };
        }
        const now = Date.now();
        if (now >= state.expiresAtMs) {
          return {
            status: 410,
            body: { allowed: false, reason: "expired", r2Key: state.r2Key },
          };
        }
        if (state.downloadsRemaining <= 0) {
          // Do NOT return r2Key for deletion here: the winning concurrent claimer
          // may still be opening VAULT_BLOBS.get(r2Key) and owns the immediate purge.
          return { status: 410, body: { allowed: false, reason: "exhausted" } };
        }
        const nextRemaining = state.downloadsRemaining - 1;
        const burnNow = nextRemaining === 0;
        await txn.put(STATE_KEY, { ...state, downloadsRemaining: nextRemaining });
        if (burnNow) {
          const fallbackAlarmMs = Math.min(state.expiresAtMs, now + BURN_FALLBACK_ALARM_MS);
          await txn.setAlarm(fallbackAlarmMs);
        }
        return {
          status: 200,
          body: {
            allowed: true,
            id: state.id,
            r2Key: state.r2Key,
            bytes: state.bytes,
            expiresAt: state.expiresAt,
            headerSha256: state.headerSha256,
            downloadsRemaining: nextRemaining,
            burnNow,
          },
        };
      });
      return Response.json(outcome.body, { status: outcome.status });
    }

    if (method === "GET" && pathname === "/meta") {
      const state = await this.ctx.storage.get<VaultBlobRecord>(STATE_KEY);
      if (!state) {
        return Response.json({ error: "Not found" }, { status: 404 });
      }
      if (Date.now() >= state.expiresAtMs) {
        return Response.json({ error: "Gone", reason: "expired", r2Key: state.r2Key }, { status: 410 });
      }
      if (state.downloadsRemaining <= 0) {
        return Response.json({ error: "Gone", reason: "exhausted" }, { status: 410 });
      }
      return Response.json(
        {
          id: state.id,
          bytes: state.bytes,
          expiresAt: state.expiresAt,
          downloadsRemaining: state.downloadsRemaining,
        },
        { status: 200 }
      );
    }

    if (method === "POST" && pathname === "/delete") {
      let body: { deleteTokenHash?: unknown };
      try {
        body = (await request.json()) as { deleteTokenHash?: unknown };
      } catch {
        return Response.json({ ok: false, error: "Malformed JSON" }, { status: 400 });
      }
      const providedHash = typeof body.deleteTokenHash === "string" ? body.deleteTokenHash.toLowerCase() : "";
      if (!LOWER_HEX64_RE.test(providedHash)) {
        return Response.json({ ok: false, error: "Invalid delete token" }, { status: 403 });
      }
      const outcome = await this.ctx.storage.transaction(async (txn) => {
        const state = await txn.get<VaultBlobRecord>(STATE_KEY);
        if (!state) {
          return { status: 404, body: { ok: false, error: "Vault blob not found" } };
        }
        if (!ctHex64Equal(providedHash, state.deleteTokenHash.toLowerCase())) {
          return { status: 403, body: { ok: false, error: "Invalid delete token" } };
        }
        await txn.delete(STATE_KEY);
        await txn.deleteAlarm();
        return { status: 200, body: { ok: true, r2Key: state.r2Key } };
      });
      return Response.json(outcome.body, { status: outcome.status });
    }

    return Response.json({ error: "Not found" }, { status: 404 });
  }

  async alarm(): Promise<void> {
    const state = await this.ctx.storage.get<VaultBlobRecord>(STATE_KEY);
    if (!state) return;
    const now = Date.now();
    if (now < state.expiresAtMs && state.downloadsRemaining > 0) {
      await this.ctx.storage.setAlarm(state.expiresAtMs);
      return;
    }
    // Delete R2 first: if R2 fails, throwing lets Cloudflare automatically retry the alarm.
    await this.env.VAULT_BLOBS.delete(state.r2Key);
    if (now >= state.expiresAtMs) {
      await this.ctx.storage.deleteAll();
    } else {
      // Burned early: R2 is now purged; keep 410 tombstone until natural expiry, then reclaim DO storage.
      await this.ctx.storage.setAlarm(state.expiresAtMs);
    }
    console.log(
      JSON.stringify({
        event: "blob_alarm_purged",
        id: state.id,
        r2Key: state.r2Key,
        expired: now >= state.expiresAtMs,
      })
    );
  }
}
