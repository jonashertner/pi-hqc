# Deploying `brave.new+` Zero-Knowledge Vault (Cloudflare Workers + R2 + Durable Objects + KV)

This directory contains the self-contained zero-knowledge Cloudflare Worker backend for `brave.new/s/...` encrypted links, Swiss archival vault blobs, and Stripe subscription activation.

**Zero-Knowledge Guarantee:** The Worker validates only the public 19,655-byte `.pivault` header (`PIVAULT1`, version `1`, suite `0x0105`: `X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM`) and minimum container length (`>= 19,676` bytes). Decryption keys are derived strictly client-side from a 32-byte ephemeral `#k=<43 base64url chars>` URL fragment (`SHAKE256("brave-new-share-v1" || seed)`, ~88-char total URL, never transmitted over HTTP) and are never stored in R2, Durable Objects, KV, or logs.

**Linearizable Burn-After-Reading & Automatic Expiry:** Each blob routes to its own SQLite-backed Durable Object (`VaultBlobDO` via `VAULT_BLOB_DO.idFromName(id)`). Download claims decrement atomically inside a Durable Object transaction (`200` + `410 Gone` under concurrent races), and every blob schedules a Durable Object `alarm(expiresAt)` that purges expired objects from R2 automatically even if never visited.

## Prerequisites

- Node.js 22+ and npm (`npm install` inside `worker/`)
- A Cloudflare account authenticated locally via `npx wrangler login` (or a scoped `CLOUDFLARE_API_TOKEN`)
- A Stripe account with a webhook endpoint configured for `https://brave.new/api/v1/stripe/webhook` listening to:
  - `checkout.session.completed`
  - `checkout.session.async_payment_succeeded`
  - `customer.subscription.deleted`
  - `customer.subscription.updated`
  - `invoice.payment_failed`

## 5-Minute Production Setup

All commands below are run from `brave-new/worker/`.

### 1. Install Dependencies and Verify Locally

```bash
npm install
npm run check
```

`npm run check` runs strict TypeScript type-checking (`tsc --noEmit`), Wrangler `config-schema.json` + zero-em-dash hygiene validation, and the full local adversarial & crypto integration suite against real triple-hybrid `.pivault` containers.

### 2. Provision the R2 Bucket (EU / Western Europe Jurisdiction) + Mandatory Lifecycle Rule

```bash
npx wrangler r2 bucket create brave-new-vault-blobs --location weur
```

Objects are partitioned cleanly by R2 key prefix:
- `free/<id>`: anonymous free trial (`<= 5 MiB`, `<= 24h`)
- `pro/<id>`: verified Pro archival vault (`<= 100 MiB`, `<= 10y`)

**Mandatory Defense-in-Depth R2 Lifecycle Rule:** Configure a 2-day R2 object lifecycle expiration rule on the `free/` prefix (e.g., via Cloudflare Dashboard -> R2 -> `brave-new-vault-blobs` -> Settings -> Object lifecycle rules, prefix `free/`, delete after `2` days) alongside Durable Object `alarm()` purges so orphaned free-trial blobs can never accumulate beyond 48 hours. Optionally add a 10-year (`3650` days) ceiling lifecycle rule on the `pro/` prefix.

### 3. Provision the Accounts KV Namespace

```bash
npx wrangler kv namespace create VAULT_ACCOUNTS
```

Copy the returned namespace ID into `wrangler.jsonc`, replacing `REPLACE_WITH_VAULT_ACCOUNTS_KV_ID`.
(Per-blob metadata and alarms live inside the `VaultBlobDO` SQLite Durable Object configured in `wrangler.jsonc` migration `v1`, requiring no separate metadata KV namespace.)

### 4. Configure Secrets (Stripe Webhook + Optional Launch-Day Turnstile)

Never commit secrets to `wrangler.jsonc` or source control. Set the Stripe signing secret (`whsec_...`) interactively:

```bash
npx wrangler secret put STRIPE_WEBHOOK_SECRET
```

**Show HN / High-Traffic Launch-Day Abuse Protection (Recommended):**
- Add a Cloudflare WAF Rate Limiting rule on `POST https://brave.new/api/v1/blobs` for requests without an `Authorization` header (for example, 10 anonymous uploads per IP per 10 minutes) so burst traffic cannot abuse free-trial R2 writes.
- Optionally configure a Cloudflare Turnstile widget for anonymous free-trial uploads and store its server secret via:
  ```bash
  npx wrangler secret put TURNSTILE_SECRET_KEY
  ```
  (`TURNSTILE_SECRET_KEY?: string` is declared in `src/env.ts` as the typed hook when Turnstile enforcement is enabled.)

For local `wrangler dev`, create an untracked `.dev.vars` file (already in `.gitignore`):

```dotenv
STRIPE_WEBHOOK_SECRET=whsec_local_dev_only
```

### 5. Regenerate Binding Types, Dry-Run, and Deploy

```bash
npx wrangler types
npx wrangler deploy --dry-run
npx wrangler deploy
```

Attach the custom domain `brave.new` to the `brave-new-vault` Worker in the Cloudflare dashboard (or add a `routes` block in `wrangler.jsonc`).

### 6. Smoke-Check Live Endpoints

```bash
curl -sS https://brave.new/api/v1/health
# Expected: {"ok":true,"zeroKnowledge":true,"suite":"X25519+ML-KEM-1024+pi-HQC-256"}
```

## API Reference

| Endpoint | Method | Purpose |
| --- | --- | --- |
| `/api/v1/health` | `GET` | Health and supported triple-hybrid suite check |
| `/api/v1/blobs` | `POST` | Stream-validate and store `.pivault` ciphertext (`>= 19,676 B`; `free_trial`: 5 MiB / 24h in `free/<id>`; `pro` Bearer token: 100 MiB / 10y in `pro/<id>`) |
| `/api/v1/blobs/:id` | `GET` | Linearizable DO `/claim` + R2 stream; enforces TTL and atomic burn-after-reading (`410 Gone` on exhaustion/expiry) |
| `/api/v1/blobs/:id` | `HEAD` | Non-sensitive headers (`Content-Length`, `X-Vault-Downloads-Remaining`, `X-Vault-Expires-At`) |
| `/api/v1/blobs/:id/meta` | `GET` | Non-sensitive JSON `{id, bytes, expiresAt, downloadsRemaining}` (no filenames, no keys) |
| `/api/v1/blobs/:id` | `DELETE` | Constant-time `X-Delete-Token` SHA-256 verification inside `VaultBlobDO`; deletes DO state, cancels alarm, purges R2 immediately |
| `/api/v1/stripe/webhook` | `POST` | Hardened Stripe `HMAC-SHA256` signature check (`<= 1024 B` header, `<= 8` `v1` tags, single `t=`, 5-minute replay tolerance); requires `payment_status === "paid"` and client pre-hashed `metadata.tokenHash` (never mints or returns plaintext bearer tokens); revokes all `tokenHashes` on cancellation, delinquent updates, or failed invoices |
| `/s/:id` and `/s/:id/` | `GET` | Internal rewrite to `/` (`200 OK`, `Content-Security-Policy` with `connect-src 'self'`, `Cache-Control: no-store`, `Referrer-Policy: no-referrer`) so browser loads root-relative `/styles.css` & `/app.js` while preserving `#k=...` strictly client-side |

## Wiring `client-share.js` Into `site/` Later

When ready to expose encrypted sharing in the web UI:

1. Copy `worker/client-share.js` to `site/client-share.js`.
2. Import `{ createShareLink, openShareLink, deleteShareLink }` from `./client-share.js` in `site/app.js`.
3. For zero-knowledge Stripe Checkout provisioning, generate the user's bearer token locally in-browser and pass strictly `metadata.tokenHash = SHA-256(token)` (64 lowercase hex characters) into the Checkout session so neither Stripe nor the Worker ever observes or logs the raw bearer token.
