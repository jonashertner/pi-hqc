/**
 * brave.new+ Zero-Knowledge Billing & Account Routes
 *
 * Compatible drop-in module for brave-new/worker/src/{index,env}.ts.
 * Zero external npm dependencies: pure Web Standards fetch + crypto.subtle.
 *
 * Security invariants:
 *   - Client generates a 256-bit CSPRNG bearer token (`bn_pro_<43 base64url chars>`)
 *     strictly in-browser and transmits ONLY `tokenHash = SHA-256(token)` (64 lowercase hex)
 *     to `/api/v1/checkout/session` and `/api/v1/account/rotate`.
 *   - Raw `bn_pro_...` tokens are NEVER accepted as `tokenHash`, NEVER logged,
 *     and NEVER transmitted to Stripe.
 *   - All JSON request bodies are stream-bounded to <= 4 KiB to prevent memory exhaustion.
 *   - All responses set `Cache-Control: no-store`, `X-Content-Type-Options: nosniff`,
 *     and `Referrer-Policy: no-referrer`.
 */

export type BillingPlan = "plus_monthly" | "plus_yearly" | "teams_monthly";

export interface BillingEnv {
  VAULT_ACCOUNTS: KVNamespace;
  STRIPE_SECRET_KEY?: string;
  STRIPE_PRICE_PLUS_MONTHLY?: string;
  STRIPE_PRICE_PLUS_YEARLY?: string;
  STRIPE_PRICE_TEAMS_MONTHLY?: string;
  MAX_PRO_BYTES?: string;
}

export interface BillingAccountRecord {
  tier: "pro" | "teams";
  active: boolean;
  subscriptionId: string;
  customerId: string | null;
  createdAt: string;
  plan?: BillingPlan;
  seats?: number;
  rotatedAt?: string;
}

export interface BillingSubscriptionIndex {
  tokenHashes: string[];
  customerId: string | null;
  active: boolean;
  createdAt: string;
  updatedAt: string;
}

export interface AccountStatusResponse {
  active: true;
  tier: "pro" | "teams";
  plan: BillingPlan;
  seats: number;
  maxBytes: number;
  maxTtlSeconds: number;
  maxDownloads: number;
  hasBillingPortal: boolean;
}

const ENC = new TextEncoder();
const DEC = new TextDecoder("utf-8", { fatal: true, ignoreBOM: false });
const MAX_JSON_BYTES = 4096;
const DEFAULT_PRO_BYTES = 100 * 1024 * 1024; // 100 MiB
const PRO_TTL_SECONDS = 315360000; // 10 years
const PERSONAL_MAX_DOWNLOADS = 25;
const TEAMS_MAX_DOWNLOADS = 100;
const MIN_TEAMS_SEATS = 2;
const MAX_TEAMS_SEATS = 100;

const LOWER_HEX64_RE = /^[0-9a-f]{64}$/;
const BEARER_TOKEN_RE = /^bn_pro_[A-Za-z0-9_-]{24,128}$/;
const ALLOWED_PLANS: ReadonlySet<string> = new Set<BillingPlan>([
  "plus_monthly",
  "plus_yearly",
  "teams_monthly",
]);

const SEC_HEADERS: Record<string, string> = {
  "Cache-Control": "no-store",
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "no-referrer",
  "Strict-Transport-Security": "max-age=31536000; includeSubDomains; preload",
};

function jsonResponse(data: unknown, status = 200): Response {
  return Response.json(data, { status, headers: SEC_HEADERS });
}

function posInt(raw: string | null | undefined, fallback: number): number {
  if (!raw || !/^\d+$/.test(raw)) return fallback;
  const n = Number(raw);
  return Number.isSafeInteger(n) && n > 0 ? n : fallback;
}

function toHex(bytes: Uint8Array): string {
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

async function sha256Hex(text: string): Promise<string> {
  const encoded = ENC.encode(text);
  const copy = new Uint8Array(encoded.byteLength);
  copy.set(encoded);
  const digest = await crypto.subtle.digest("SHA-256", copy);
  return toHex(new Uint8Array(digest));
}

function isConfiguredSecret(val: string | undefined): val is string {
  if (typeof val !== "string") return false;
  const trimmed = val.trim();
  return trimmed.length > 0 && !trimmed.startsWith("REPLACE_");
}

function normalizeOrigin(origin: string): string | null {
  try {
    const parsed = new URL(origin);
    if (parsed.protocol === "https:") return parsed.origin;
    if (
      parsed.protocol === "http:" &&
      (parsed.hostname === "localhost" || parsed.hostname === "127.0.0.1")
    ) {
      return parsed.origin;
    }
    return null;
  } catch {
    return null;
  }
}

function isSafeHttpsUrl(raw: unknown): raw is string {
  if (typeof raw !== "string" || raw.length === 0 || raw.length > 2048) return false;
  try {
    const parsed = new URL(raw);
    return parsed.protocol === "https:";
  } catch {
    return false;
  }
}

async function readBoundedJson(
  request: Request,
  limitBytes = MAX_JSON_BYTES
): Promise<{ ok: true; data: Record<string, unknown> } | { ok: false; response: Response }> {
  const ct = request.headers.get("content-type");
  if (ct !== null && ct.toLowerCase().split(";")[0]!.trim() !== "application/json") {
    return { ok: false, response: jsonResponse({ error: "Content-Type must be application/json" }, 415) };
  }

  const rawLen = request.headers.get("content-length");
  if (rawLen !== null) {
    if (!/^\d+$/.test(rawLen)) {
      return { ok: false, response: jsonResponse({ error: "Invalid Content-Length" }, 400) };
    }
    const declared = Number(rawLen);
    if (!Number.isSafeInteger(declared) || declared > limitBytes) {
      return { ok: false, response: jsonResponse({ error: "Request body exceeds 4 KiB limit" }, 413) };
    }
  }

  if (!request.body) {
    return { ok: false, response: jsonResponse({ error: "Empty request body" }, 400) };
  }

  const reader = request.body.getReader();
  const chunks: Uint8Array[] = [];
  let total = 0;

  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      if (!value || value.byteLength === 0) continue;
      total += value.byteLength;
      if (total > limitBytes) {
        await reader.cancel().catch(() => {});
        return { ok: false, response: jsonResponse({ error: "Request body exceeds 4 KiB limit" }, 413) };
      }
      chunks.push(value);
    }
  } catch {
    await reader.cancel().catch(() => {});
    return { ok: false, response: jsonResponse({ error: "Failed to read request body" }, 400) };
  }

  if (total === 0) {
    return { ok: false, response: jsonResponse({ error: "Empty request body" }, 400) };
  }

  const merged = new Uint8Array(total);
  for (let off = 0, i = 0; i < chunks.length; i++) {
    const chunk = chunks[i]!;
    merged.set(chunk, off);
    off += chunk.byteLength;
  }

  let text: string;
  try {
    text = DEC.decode(merged);
  } catch {
    return { ok: false, response: jsonResponse({ error: "Invalid UTF-8 body" }, 400) };
  }

  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch {
    return { ok: false, response: jsonResponse({ error: "Malformed JSON" }, 400) };
  }

  if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
    return { ok: false, response: jsonResponse({ error: "Expected JSON object" }, 400) };
  }

  return { ok: true, data: parsed as Record<string, unknown> };
}

function validateTokenHash(value: unknown): { ok: true; hash: string } | { ok: false; error: string } {
  if (typeof value !== "string") {
    return { ok: false, error: "Invalid tokenHash: expected 64 lowercase hex SHA-256 characters" };
  }
  if (value.startsWith("bn_pro_")) {
    return {
      ok: false,
      error: "Refusing raw bearer token: hash token locally with SHA-256 and send 64 lowercase hex characters only",
    };
  }
  if (!LOWER_HEX64_RE.test(value)) {
    return { ok: false, error: "Invalid tokenHash: expected 64 lowercase hex SHA-256 characters" };
  }
  return { ok: true, hash: value };
}

function resolvePriceId(plan: BillingPlan, env: BillingEnv): string | null {
  let raw: string | undefined;
  if (plan === "plus_monthly") raw = env.STRIPE_PRICE_PLUS_MONTHLY;
  else if (plan === "plus_yearly") raw = env.STRIPE_PRICE_PLUS_YEARLY;
  else raw = env.STRIPE_PRICE_TEAMS_MONTHLY;
  return isConfiguredSecret(raw) ? raw.trim() : null;
}

async function authenticateBearer(
  request: Request,
  env: BillingEnv
): Promise<{ tokenHash: string; account: BillingAccountRecord } | null> {
  const auth = request.headers.get("authorization");
  if (!auth || !auth.startsWith("Bearer ")) return null;
  const rawToken = auth.slice(7).trim();
  if (!BEARER_TOKEN_RE.test(rawToken)) return null;

  const tokenHash = await sha256Hex(rawToken);
  const account = await env.VAULT_ACCOUNTS.get<BillingAccountRecord>(`acct:${tokenHash}`, "json");
  if (!account || account.active !== true) return null;
  if (account.tier !== "pro" && account.tier !== "teams") return null;
  return { tokenHash, account };
}

function deriveStatus(account: BillingAccountRecord, env: BillingEnv): AccountStatusResponse {
  const plan: BillingPlan =
    account.plan && ALLOWED_PLANS.has(account.plan)
      ? account.plan
      : account.tier === "teams"
        ? "teams_monthly"
        : "plus_monthly";
  const isTeams = plan === "teams_monthly" || account.tier === "teams";
  const seats =
    typeof account.seats === "number" && Number.isInteger(account.seats) && account.seats >= 1
      ? account.seats
      : isTeams
        ? MIN_TEAMS_SEATS
        : 1;
  return {
    active: true,
    tier: isTeams ? "teams" : "pro",
    plan,
    seats,
    maxBytes: posInt(env.MAX_PRO_BYTES, DEFAULT_PRO_BYTES),
    maxTtlSeconds: PRO_TTL_SECONDS,
    maxDownloads: isTeams ? TEAMS_MAX_DOWNLOADS : PERSONAL_MAX_DOWNLOADS,
    hasBillingPortal: typeof account.customerId === "string" && account.customerId.length > 0,
  };
}

/**
 * GET /api/v1/account/status
 * Validates `Authorization: Bearer bn_pro_...`, hashes with SHA-256, and checks KV.
 */
export async function handleAccountStatus(request: Request, env: BillingEnv): Promise<Response> {
  const verified = await authenticateBearer(request, env);
  if (!verified) return jsonResponse({ error: "Unauthorized" }, 401);
  return jsonResponse(deriveStatus(verified.account, env), 200);
}

/**
 * POST /api/v1/checkout/session
 * Accepts `{ plan, seats, tokenHash }` (<= 4 KiB) and creates a hosted Stripe Checkout session.
 * Never receives or forwards a raw `bn_pro_...` bearer token.
 */
export async function handleCreateCheckoutSession(
  request: Request,
  env: BillingEnv,
  origin: string,
  fetchImpl: typeof fetch = globalThis.fetch
): Promise<Response> {
  const parsed = await readBoundedJson(request, MAX_JSON_BYTES);
  if (!parsed.ok) return parsed.response;

  const { plan: rawPlan, seats: rawSeats, tokenHash: rawHash } = parsed.data;

  if (typeof rawPlan !== "string" || !ALLOWED_PLANS.has(rawPlan)) {
    return jsonResponse(
      { error: "Invalid plan: expected plus_monthly, plus_yearly, or teams_monthly" },
      400
    );
  }
  const plan = rawPlan as BillingPlan;

  let seats: number;
  if (plan === "teams_monthly") {
    if (
      typeof rawSeats !== "number" ||
      !Number.isInteger(rawSeats) ||
      rawSeats < MIN_TEAMS_SEATS ||
      rawSeats > MAX_TEAMS_SEATS
    ) {
      return jsonResponse(
        { error: `Invalid seats for teams_monthly: expected integer ${MIN_TEAMS_SEATS}..${MAX_TEAMS_SEATS}` },
        400
      );
    }
    seats = rawSeats;
  } else {
    if (rawSeats === undefined) {
      seats = 1;
    } else if (typeof rawSeats === "number" && rawSeats === 1) {
      seats = 1;
    } else {
      return jsonResponse({ error: "Invalid seats for personal plan: expected 1" }, 400);
    }
  }

  const hashCheck = validateTokenHash(rawHash);
  if (!hashCheck.ok) {
    return jsonResponse({ error: hashCheck.error }, 400);
  }
  const tokenHash = hashCheck.hash;

  const existingAcct = await env.VAULT_ACCOUNTS.get(`acct:${tokenHash}`);
  if (existingAcct !== null) {
    return jsonResponse(
      { error: "Token hash is already registered; generate a fresh access token" },
      409
    );
  }

  const safeOrigin = normalizeOrigin(origin);
  if (!safeOrigin) {
    return jsonResponse({ error: "Invalid deployment origin" }, 400);
  }

  if (!isConfiguredSecret(env.STRIPE_SECRET_KEY)) {
    return jsonResponse({ error: "Stripe checkout is not configured on this deployment yet" }, 503);
  }
  const priceId = resolvePriceId(plan, env);
  if (!priceId) {
    return jsonResponse({ error: "Stripe price ID for this plan is not configured yet" }, 503);
  }

  const form = new URLSearchParams();
  form.set("mode", "subscription");
  form.set("line_items[0][price]", priceId);
  form.set("line_items[0][quantity]", String(seats));
  form.set("metadata[tokenHash]", tokenHash);
  form.set("metadata[plan]", plan);
  form.set("metadata[seats]", String(seats));
  form.set("subscription_data[metadata][tokenHash]", tokenHash);
  form.set("subscription_data[metadata][plan]", plan);
  form.set("subscription_data[metadata][seats]", String(seats));
  form.set("success_url", `${safeOrigin}/plus?checkout=success`);
  form.set("cancel_url", `${safeOrigin}/plus?checkout=cancel`);

  let stripeRes: Response;
  try {
    stripeRes = await fetchImpl("https://api.stripe.com/v1/checkout/sessions", {
      method: "POST",
      headers: {
        Authorization: `Bearer ${env.STRIPE_SECRET_KEY.trim()}`,
        "Content-Type": "application/x-www-form-urlencoded",
      },
      body: form.toString(),
    });
  } catch {
    return jsonResponse({ error: "Unable to reach payment provider" }, 502);
  }

  let payload: Record<string, unknown> | null = null;
  try {
    payload = (await stripeRes.json()) as Record<string, unknown>;
  } catch {
    payload = null;
  }

  if (!stripeRes.ok || !payload || !isSafeHttpsUrl(payload.url)) {
    return jsonResponse({ error: "Payment provider rejected checkout session creation" }, 502);
  }

  return jsonResponse(
    {
      checkoutUrl: payload.url,
      sessionId: typeof payload.id === "string" ? payload.id : null,
      plan,
      seats,
    },
    200
  );
}

/**
 * POST /api/v1/billing/portal
 * Authenticates `Authorization: Bearer bn_pro_...` and creates a Stripe Billing Portal session
 * for the subscriber's stored `customerId`.
 */
export async function handleCreateBillingPortal(
  request: Request,
  env: BillingEnv,
  origin: string,
  fetchImpl: typeof fetch = globalThis.fetch
): Promise<Response> {
  const verified = await authenticateBearer(request, env);
  if (!verified) return jsonResponse({ error: "Unauthorized" }, 401);

  const safeOrigin = normalizeOrigin(origin);
  if (!safeOrigin) {
    return jsonResponse({ error: "Invalid deployment origin" }, 400);
  }

  if (!isConfiguredSecret(env.STRIPE_SECRET_KEY)) {
    return jsonResponse({ error: "Stripe billing portal is not configured on this deployment yet" }, 503);
  }

  const customerId = verified.account.customerId;
  if (typeof customerId !== "string" || customerId.trim().length === 0) {
    return jsonResponse({ error: "No Stripe customer is linked to this subscription" }, 409);
  }

  const form = new URLSearchParams();
  form.set("customer", customerId.trim());
  form.set("return_url", `${safeOrigin}/plus`);

  let stripeRes: Response;
  try {
    stripeRes = await fetchImpl("https://api.stripe.com/v1/billing_portal/sessions", {
      method: "POST",
      headers: {
        Authorization: `Bearer ${env.STRIPE_SECRET_KEY.trim()}`,
        "Content-Type": "application/x-www-form-urlencoded",
      },
      body: form.toString(),
    });
  } catch {
    return jsonResponse({ error: "Unable to reach payment provider" }, 502);
  }

  let payload: Record<string, unknown> | null = null;
  try {
    payload = (await stripeRes.json()) as Record<string, unknown>;
  } catch {
    payload = null;
  }

  if (!stripeRes.ok || !payload || !isSafeHttpsUrl(payload.url)) {
    return jsonResponse({ error: "Payment provider rejected billing portal request" }, 502);
  }

  return jsonResponse({ portalUrl: payload.url }, 200);
}

/**
 * POST /api/v1/account/rotate
 * Authenticated zero-knowledge token rotation: swaps `acct:<oldHash>` -> `acct:<newHash>`
 * and updates `sub:<subscriptionId>.tokenHashes` so revocation continues to cover the new token.
 */
export async function handleRotateToken(request: Request, env: BillingEnv): Promise<Response> {
  const verified = await authenticateBearer(request, env);
  if (!verified) return jsonResponse({ error: "Unauthorized" }, 401);

  const parsed = await readBoundedJson(request, MAX_JSON_BYTES);
  if (!parsed.ok) return parsed.response;

  const hashCheck = validateTokenHash(parsed.data.newTokenHash);
  if (!hashCheck.ok) {
    return jsonResponse({ error: hashCheck.error }, 400);
  }
  const newHash = hashCheck.hash;
  const oldHash = verified.tokenHash;

  if (newHash === oldHash) {
    return jsonResponse({ error: "newTokenHash must differ from the active token hash" }, 400);
  }

  const collision = await env.VAULT_ACCOUNTS.get(`acct:${newHash}`);
  if (collision !== null) {
    return jsonResponse({ error: "Token hash is already registered" }, 409);
  }

  const nowIso = new Date().toISOString();
  const nextAccount: BillingAccountRecord = {
    ...verified.account,
    rotatedAt: nowIso,
  };

  const subKey = `sub:${verified.account.subscriptionId}`;
  const existingSub = await env.VAULT_ACCOUNTS.get<BillingSubscriptionIndex>(subKey, "json");
  if (existingSub && existingSub.active === false) {
    return jsonResponse({ error: "Unauthorized" }, 401);
  }
  const prevHashes = Array.isArray(existingSub?.tokenHashes) ? existingSub.tokenHashes : [];
  const nextHashes = prevHashes.filter((h) => h !== oldHash);
  if (!nextHashes.includes(newHash)) nextHashes.push(newHash);

  const nextSub: BillingSubscriptionIndex = {
    tokenHashes: nextHashes,
    customerId: existingSub?.customerId ?? verified.account.customerId,
    active: existingSub?.active ?? true,
    createdAt: existingSub?.createdAt ?? verified.account.createdAt,
    updatedAt: nowIso,
  };

  // Write the new account record and updated subscription index BEFORE deleting oldHash
  // so the subscriber never experiences a lockout gap during rotation.
  await Promise.all([
    env.VAULT_ACCOUNTS.put(`acct:${newHash}`, JSON.stringify(nextAccount)),
    env.VAULT_ACCOUNTS.put(subKey, JSON.stringify(nextSub)),
  ]);
  await env.VAULT_ACCOUNTS.delete(`acct:${oldHash}`);

  return jsonResponse({ rotated: true, tokenHash: newHash }, 200);
}
