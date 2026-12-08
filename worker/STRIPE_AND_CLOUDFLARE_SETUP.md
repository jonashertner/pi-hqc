# `brave.new+` Production Setup Runbook (Stripe + Cloudflare Workers/R2/KV/WAF)

This turnkey runbook takes `brave.new+` (`$9/mo` or `$90/yr` Personal, `$29/seat/mo` Teams & AI Agents, and Inbound Enterprise) from local staging to live production on `https://brave.new/plus`.

> **Safety Gate:** Every external mutating step below (Stripe Dashboard / CLI creation, Cloudflare resource provisioning, secret uploads, WAF rules, and `wrangler deploy`) is explicitly tagged **`[REQUIRES JONAS APPROVAL]`**. Do NOT execute any mutating external command until Jonas explicitly approves that exact step.

---

## 0. Golden Separation Pre-Flight (Commercial vs. Open Core)

Before creating external billing resources, verify the organizational boundary:

- **Open Core (`Swiss Verein` in formation):** Owns the public-good open-source repositories (`pi-HQC`, `pi-vault`, Lean 4.36.0 proofs, `brave-new-offline.html`, `pivault-mcp`) under Apache-2.0 / MIT / CC0-1.0 / CC-BY-4.0 and the irrevocable patent non-assertion pledge.
- **Commercial Entity (separate legal & accounting account):** Owns the Stripe account, commercial bank payouts, VAT/tax registration, and Cloudflare paid infrastructure for `brave.new+`, Teams & AI Agents, and Enterprise services.

---

## 1. Provision Stripe Products, Prices & Customer Portal `[REQUIRES JONAS APPROVAL]`

Run in **Stripe Test Mode** first for end-to-end verification, then repeat in **Stripe Live Mode** for launch.

### 1.1 Create the Three Recurring Prices

In Stripe Dashboard (**Product catalog -> Add product**) or via Stripe CLI (`stripe products create` / `stripe prices create`):

| Plan Key (Worker) | Product Name | Billing Model | Price | Env / Var Name |
| --- | --- | --- | --- | --- |
| `plus_monthly` | `brave.new+ Personal` | Recurring monthly | `$9.00 USD / month` | `STRIPE_PRICE_PLUS_MONTHLY` |
| `plus_yearly` | `brave.new+ Personal` | Recurring yearly | `$90.00 USD / year` | `STRIPE_PRICE_PLUS_YEARLY` |
| `teams_monthly` | `brave.new Teams & AI Agents` | Recurring monthly, per-seat quantity (`2..100`) | `$29.00 USD / seat / month` | `STRIPE_PRICE_TEAMS_MONTHLY` |

Example Stripe CLI commands (test mode first; remove `--live` omission only after approval):

```bash
# [REQUIRES JONAS APPROVAL]
stripe products create --name="brave.new+ Personal" \
  --description="100 MiB zero-knowledge links (up to 10y, 25 downloads/link) + 100 GB Swiss archival vault."
# Record returned product ID: prod_PERSONAL_ID

stripe prices create --product="prod_PERSONAL_ID" --currency=usd --unit-amount=900 --recurring[interval]=month
# Record returned price ID -> STRIPE_PRICE_PLUS_MONTHLY (price_...)

stripe prices create --product="prod_PERSONAL_ID" --currency=usd --unit-amount=9000 --recurring[interval]=year
# Record returned price ID -> STRIPE_PRICE_PLUS_YEARLY (price_...)

stripe products create --name="brave.new Teams & AI Agents" \
  --description="Shared team drop-links (100 MiB, up to 100 downloads/link), retention policies, pivault-mcp automation."
# Record returned product ID: prod_TEAMS_ID

stripe prices create --product="prod_TEAMS_ID" --currency=usd --unit-amount=2900 --recurring[interval]=month
# Record returned price ID -> STRIPE_PRICE_TEAMS_MONTHLY (price_...)
```

### 1.2 Configure Stripe Customer Billing Portal

In Stripe Dashboard (**Settings -> Billing -> Customer portal**):

1. Enable **Invoice history** and **Payment method updates**.
2. Enable **Subscription cancellation** (immediate or at period end; webhook revokes token upon `customer.subscription.deleted` or delinquent `customer.subscription.updated`).
3. Enable **Quantity updates** for `brave.new Teams & AI Agents` with minimum `2` and maximum `100` seats.
4. Set default return URL to `https://brave.new/plus`.
5. Save configuration so `POST https://api.stripe.com/v1/billing_portal/sessions` succeeds immediately.

### 1.3 Create the Stripe Webhook Endpoint `[REQUIRES JONAS APPROVAL]`

In Stripe Dashboard (**Developers -> Webhooks -> Add endpoint**):

- **Endpoint URL:** `https://brave.new/api/v1/stripe/webhook`
- **API Version:** Latest pinned Stripe API version
- **Exact Events to Subscribe (all 5 required):**
  1. `checkout.session.completed`
  2. `checkout.session.async_payment_succeeded`
  3. `customer.subscription.updated`
  4. `customer.subscription.deleted`
  5. `invoice.payment_failed`

Copy the generated signing secret (`whsec_...`) for Step 4 below.

**Zero-Knowledge Verification Note:** When `POST /api/v1/checkout/session` creates a Checkout session, it writes ONLY `metadata[tokenHash]` (64 lowercase hex chars = `SHA-256(token)`), `metadata[plan]`, and `metadata[seats]` onto both the Checkout Session and `subscription_data[metadata]`. Stripe NEVER sees the raw `bn_pro_...` bearer token.

---

## 2. Provision Cloudflare R2 Bucket + Mandatory Lifecycle Rule `[REQUIRES JONAS APPROVAL]`

Run from `brave-new/worker/` after `npx wrangler login`:

```bash
# [REQUIRES JONAS APPROVAL]
npx wrangler r2 bucket create brave-new-vault-blobs --location weur
```

### Mandatory 2-Day `free/` Defense-in-Depth Lifecycle Rule

Configure an R2 Object Lifecycle Rule on `brave-new-vault-blobs` (Cloudflare Dashboard -> **R2 -> `brave-new-vault-blobs` -> Settings -> Object lifecycle rules**, or via `wrangler r2 bucket lifecycle add`):

```bash
# [REQUIRES JONAS APPROVAL]
npx wrangler r2 bucket lifecycle add brave-new-vault-blobs \
  --id "expire-free-trial-2d" \
  --prefix "free/" \
  --expire-days 2
```

Optional archival ceiling rule on `pro/` (matches the 10-year `PRO_TTL` ceiling):

```bash
# [REQUIRES JONAS APPROVAL]
npx wrangler r2 bucket lifecycle add brave-new-vault-blobs \
  --id "ceiling-pro-archival-10y" \
  --prefix "pro/" \
  --expire-days 3650
```

Verify both rules appear under `npx wrangler r2 bucket lifecycle list brave-new-vault-blobs`.

---

## 3. Provision `VAULT_ACCOUNTS` KV Namespace `[REQUIRES JONAS APPROVAL]`

```bash
# [REQUIRES JONAS APPROVAL]
npx wrangler kv namespace create VAULT_ACCOUNTS
```

Copy the returned KV namespace ID into `brave-new/worker/wrangler.jsonc`, replacing `REPLACE_WITH_VAULT_ACCOUNTS_KV_ID`.

KV key layout (zero raw tokens, zero PII):
- `acct:<sha256_hex>` -> `{ tier, active, subscriptionId, customerId, plan, seats, createdAt }`
- `sub:<subscriptionId>` -> `{ tokenHashes: string[], customerId, active, createdAt, updatedAt }`

---

## 4. Configure Cloudflare Worker Secrets & Price IDs `[REQUIRES JONAS APPROVAL]`

Never commit live Stripe secrets to `wrangler.jsonc` or git. Run from `brave-new/worker/`:

```bash
# [REQUIRES JONAS APPROVAL]
# 1. Stripe secret API key (sk_test_... for staging, sk_live_... for production)
npx wrangler secret put STRIPE_SECRET_KEY

# 2. Stripe webhook signing secret (whsec_... from Step 1.3)
npx wrangler secret put STRIPE_WEBHOOK_SECRET

# 3. Stripe recurring price IDs (price_... from Step 1.1)
#    (Alternatively place these three non-secret price_* IDs in wrangler.jsonc "vars".)
npx wrangler secret put STRIPE_PRICE_PLUS_MONTHLY
npx wrangler secret put STRIPE_PRICE_PLUS_YEARLY
npx wrangler secret put STRIPE_PRICE_TEAMS_MONTHLY

# 4. Optional launch-day Cloudflare Turnstile secret for anonymous free-trial uploads
# npx wrangler secret put TURNSTILE_SECRET_KEY
```

For local `wrangler dev` testing only, place test-mode values in untracked `brave-new/worker/.dev.vars` (already gitignored):

```dotenv
STRIPE_SECRET_KEY=sk_test_replace_me
STRIPE_WEBHOOK_SECRET=whsec_replace_me
STRIPE_PRICE_PLUS_MONTHLY=price_test_plus_monthly
STRIPE_PRICE_PLUS_YEARLY=price_test_plus_yearly
STRIPE_PRICE_TEAMS_MONTHLY=price_test_teams_monthly
```

---

## 5. Configure Cloudflare WAF Rate-Limiting Rules `[REQUIRES JONAS APPROVAL]`

In Cloudflare Dashboard -> **`brave.new` zone -> Security -> WAF -> Rate limiting rules**:

### Rule 1 (Mandatory): Unauthenticated Free-Trial Upload Cap (`20 POST / hour / IP`)

- **Rule name:** `Limit anonymous free-trial vault uploads`
- **Expression:**
  ```text
  (http.request.method eq "POST" and http.request.uri.path eq "/api/v1/blobs" and not any(http.request.headers["authorization"][*] contains "Bearer "))
  ```
- **Characteristics:** `IP`
- **Threshold:** `20` requests per `1 hour` (`3600` seconds)
- **Action:** `Block` (HTTP `429 Too Many Requests`)

### Rule 2 (Recommended): Checkout & Billing Endpoint Abuse Guard

- **Rule name:** `Limit checkout session & portal bursts`
- **Expression:**
  ```text
  (http.request.method eq "POST" and (http.request.uri.path eq "/api/v1/checkout/session" or http.request.uri.path eq "/api/v1/billing/portal" or http.request.uri.path eq "/api/v1/account/rotate"))
  ```
- **Characteristics:** `IP`
- **Threshold:** `15` requests per `10 minutes`
- **Action:** `Block` (`429`)

### Rule 3 (Recommended): Account Status Verification Guard

- **Rule name:** `Limit account status polling`
- **Expression:**
  ```text
  (http.request.method eq "GET" and http.request.uri.path eq "/api/v1/account/status")
  ```
- **Characteristics:** `IP`
- **Threshold:** `60` requests per `10 minutes`
- **Action:** `Block` (`429`)

---

## 6. Custom Domain Routing (`brave.new/*`) & Deployment `[REQUIRES JONAS APPROVAL]`

### 6.1 Pre-Deploy Local Verification (Safe, Read-Only)

Run inside `brave-new/worker/` after applying `INTEGRATION_DIFF.md`:

```bash
npm run check
node ../plus-staging/test/plus.test.mjs
npx wrangler types
npx wrangler deploy --dry-run
```

### 6.2 Deploy Worker & Attach Custom Domain `[REQUIRES JONAS APPROVAL]`

```bash
# [REQUIRES JONAS APPROVAL]
npx wrangler deploy
```

Attach `brave.new` as a **Workers Custom Domain** (Cloudflare Dashboard -> **Workers & Pages -> `brave-new-vault` -> Settings -> Domains & Routes -> Add -> Custom Domain -> `brave.new`**) or add to `wrangler.jsonc`:

```jsonc
"routes": [
  { "pattern": "brave.new", "custom_domain": true }
]
```

Configure a Cloudflare Redirect Rule (`www.brave.new/*` -> `301` `https://brave.new/$1`) and verify SSL/TLS mode is **Full (strict)** with **Always Use HTTPS** enabled.

---

## 7. Post-Deploy End-to-End Smoke Verification Checklist

Run these non-destructive verification checks immediately after deploying (using Stripe Test Mode first before flipping to Live Mode):

1. **Health & Headers:**
   ```bash
   curl -sSI https://brave.new/plus | grep -iE 'content-security-policy|cache-control|referrer-policy|x-content-type-options'
   curl -sS https://brave.new/api/v1/health
   ```
   Confirm `default-src 'none'`, `connect-src 'self'`, `frame-ancestors 'none'`, and `{"ok":true,"zeroKnowledge":true,"suite":"X25519+ML-KEM-1024+pi-HQC-256"}`.
2. **Zero-Knowledge Checkout Flow (Test Mode):**
   - Open `https://brave.new/plus`, open DevTools Network tab.
   - Select `brave.new+ Personal` (`$9/mo`), copy generated `bn_pro_...` token, confirm checkbox, click **Open Stripe Checkout**.
   - Inspect `POST /api/v1/checkout/session` request body in DevTools: confirm ONLY `{ plan, seats, tokenHash }` (64 lowercase hex chars) was transmitted and ZERO occurrence of `bn_pro_` appears in Network payloads or Stripe Dashboard session metadata.
   - Complete Stripe Test Mode checkout with test card `4242...`.
   - Confirm redirect back to `https://brave.new/plus?checkout=success`.
3. **Token Verification & Billing Portal:**
   - Paste saved `bn_pro_...` token under **Activate / Verify Token** -> click **Verify token**.
   - Confirm HTTP `200` showing `brave.new+ Personal`, `100 MiB`, `10 years`, `25 downloads / link`.
   - Click **Open Billing Portal** -> confirm redirect to Stripe Customer Portal -> return to `/plus`.
4. **Token Rotation & Revocation:**
   - Rotate token via **Rotate access token** -> confirm old token returns `401` and replacement token returns `200`.
   - Cancel test subscription in Stripe Customer Portal (or Dashboard) -> confirm `customer.subscription.deleted` webhook revokes the rotated token hash and `GET /api/v1/account/status` returns `401`.
5. **Flip to Live Mode `[REQUIRES JONAS APPROVAL]`:**
   - Replace `STRIPE_SECRET_KEY`, `STRIPE_WEBHOOK_SECRET`, and the three `STRIPE_PRICE_*` values with Live Mode values via `wrangler secret put`.
   - Run one `$9/mo` live smoke subscription and immediately refund/cancel to verify live webhook provisioning and revocation end-to-end.
