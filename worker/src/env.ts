/**
 * Strict Cloudflare Worker environment bindings and zero-knowledge domain types.
 * After modifying wrangler.jsonc, run `wrangler types` to keep bindings aligned.
 */

export interface Env {
  ASSETS: Fetcher;
  VAULT_BLOBS: R2Bucket;
  VAULT_BLOB_DO: DurableObjectNamespace;
  VAULT_ACCOUNTS: KVNamespace;
  STRIPE_WEBHOOK_SECRET: string;
  STRIPE_SECRET_KEY?: string;
  STRIPE_PRICE_PLUS_MONTHLY?: string;
  STRIPE_PRICE_PLUS_YEARLY?: string;
  STRIPE_PRICE_TEAMS_MONTHLY?: string;
  // Optional Cloudflare Turnstile secret for anonymous free-trial abuse protection on launch day.
  TURNSTILE_SECRET_KEY?: string;
  MAX_FREE_BYTES: string;
  MAX_PRO_BYTES: string;
}

export type VaultTier = "free_trial" | "pro";

export interface VaultBlobRecord {
  id: string;
  r2Key: string;
  bytes: number;
  createdAt: string;
  expiresAt: string;
  expiresAtMs: number;
  maxDownloads: number;
  downloadsRemaining: number;
  headerSha256: string;
  deleteTokenHash: string;
  tier: VaultTier;
}

export interface AccountRecord {
  tier: "pro" | "teams";
  active: boolean;
  subscriptionId: string;
  customerId: string | null;
  createdAt: string;
  plan?: "plus_monthly" | "plus_yearly" | "teams_monthly";
  seats?: number;
  rotatedAt?: string;
}

export interface SubscriptionIndex {
  tokenHashes: string[];
  customerId: string | null;
  active: boolean;
  createdAt: string;
  updatedAt: string;
}
