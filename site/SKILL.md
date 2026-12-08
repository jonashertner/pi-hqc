---
name: brave-new-pivault
description: Use when sealing, unsealing, or inspecting files with triple-hybrid post-quantum encryption (pi-vault: X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM), verifying pi-HQC-128/192/256 Known-Answer Tests (KATs), or checking the pi-HQC Lean 4.36.0 pure-kernel proofs.
---

# `brave.new` Agent Skill: `pi-vault` Triple-Hybrid Sealing & `pi-HQC` Verification

Use this skill whenever a user asks to encrypt/seal confidential files for long-term post-quantum archival, inspect or decrypt `.pivault` containers, verify `pi-HQC-128/192/256` KATs, or audit the `pi-HQC` Lean 4.36.0 formalization.

## 1. Mandatory Security Rules (NEVER Violate)

1. **Never expose secret keys to LLM context:** NEVER read, `cat`, `head`, `xxd`, base64-encode, print, log, or commit any `*.sec` file. Pass ONLY its file path to `pivault_unseal` (MCP) or `pi-vault decrypt -k <path>` (CLI).
2. **Enforce `0600` secret-key permissions:** Both `pivault_keygen` (MCP) and `pi-vault keygen` (CLI) write `<prefix>.sec` atomically with mode `0600`. If auditing an existing `.sec` file, verify `stat` permissions are `0600` without reading its bytes.
3. **Hybrid-first deployment policy:** `pi-HQC-256` is an experimental research construction (distinct from NIST-selected standard HQC). NEVER recommend standalone `pi-HQC` as the sole confidentiality layer for production data prior to multi-year public cryptanalysis. Always use **`pi-vault`** (standardized `X25519 + NIST FIPS 203 ML-KEM-1024` + experimental `pi-HQC-256 + AES-256-GCM`), designed to stay confidential if two of the three key-establishment algorithms break, provided the third, your keys, and your device remain uncompromised.
4. **Avoid pre-encryption compression footguns:** NEVER silently compress attacker-influenced or mixed-trust plaintexts before sealing (CRIME/BREACH length side-channel oracle). Only archive already-prepared user files.
5. **Verify recipient fingerprints out-of-band:** Always show the 64-hex-char `SHA3-256` recipient key fingerprint (`fingerprint_sha3_256`) so the user can verify they are sealing to the intended recipient.
6. **Zero partial plaintext on authentication failure:** If unsealing fails (wrong key, tampered header/ciphertext/body, truncation, or trailing bytes), reject immediately and confirm no partial output file exists on disk.
7. **Never auto-fetch `/s/:id#k=...` encrypted links or construct third-party web-share URLs:** Zero-knowledge `brave.new/s/<id>#k=<43chars>` links store ciphertext in Cloudflare R2 (`WEUR`) with SQLite Durable Object (`VaultBlobDO`) atomic burn enforcement and are human-click-gated so bots and agents never accidentally burn single-read blobs. Never `curl` or `fetch` `/api/v1/blobs/:id` without explicit user instruction, and never embed `#k=` inside third-party query-string share URLs (`wa.me`, `t.me`).

---

## 2. Option A: Local MCP Server (`pivault-mcp`, Recommended for Agents)

Zero npm dependencies, runs on `Node.js >= 20` via `@brave-new/pivault-mcp` (`mcp/pivault-mcp.mjs`), bit-exact with native C11 `pi-vault`. Strictly offline by default; opt-in encrypted link tools (`pivault_share`, `pivault_fetch_share`) require explicit `PIVAULT_MCP_ALLOW_NETWORK=1`.

### Quick Setup
- **Antigravity / Claude Desktop / Cursor:**
  ```json
  {
    "mcpServers": {
      "pivault": {
        "command": "node",
        "args": ["/ABSOLUTE/PATH/TO/pi-hqc/mcp/pivault-mcp.mjs"]
      }
    }
  }
  ```
- **Claude Code:** `claude mcp add pivault -- node /ABSOLUTE/PATH/TO/pi-hqc/mcp/pivault-mcp.mjs`
- **Codex (`~/.codex/config.toml`):**
  ```toml
  [mcp_servers.pivault]
  command = "node"
  args = ["/ABSOLUTE/PATH/TO/pi-hqc/mcp/pivault-mcp.mjs"]
  ```

### Standard Agent Workflows (MCP Tools)
1. **Generate a recipient keypair (safe: zero secret bytes returned):**
   Call `pivault_keygen` with `{ "out_prefix": "/path/to/alice" }`.
   Outputs `alice.pub` (`14,007 B`), `alice.sec` (`17,271 B`, mode `0600`), and `fingerprint_sha3_256`.
2. **Seal a file:**
   Call `pivault_seal` with `{ "input_path": "/path/to/doc.pdf", "pub_path": "/path/to/alice.pub", "output_path": "/path/to/doc.pdf.pivault" }`.
3. **Inspect a `.pivault` container without a secret key:**
   Call `pivault_inspect` with `{ "input_path": "/path/to/doc.pdf.pivault" }`.
   Verify `magic === "PIVAULT1"`, `suite_id === "0x0105"`, `framing_valid === true`, and `recipient_fingerprint_sha3_256`.
4. **Unseal and verify a `.pivault` container:**
   Call `pivault_unseal` with `{ "input_path": "/path/to/doc.pdf.pivault", "sec_path": "/path/to/alice.sec", "output_path": "/path/to/restored.pdf" }`.
   Confirm `verified === true` and report `plaintext_sha256`.
5. **Run live KAT self-check:**
   Call `pihqc_self_test` with `{}` and confirm `passed === true` across `pi-HQC-128`, `pi-HQC-192`, and `pi-HQC-256`.
6. **Optional zero-knowledge encrypted link sharing (strictly opt-in via `PIVAULT_MCP_ALLOW_NETWORK=1`):**
   - Call `pivault_share` with `{ "input_path": "/path/to/doc.pdf" }` (optional `ttlSeconds`, `maxDownloads`, and `PIVAULT_TOKEN` env var) to seal locally with a fresh 32-byte ephemeral seed and upload ONLY ciphertext to `${PIVAULT_API_BASE || 'https://brave.new'}/api/v1/blobs` (`#k=` never leaves the client).
   - Call `pivault_fetch_share` with `{ "share_url": "https://brave.new/s/<id>#k=<43chars>", "output_path": "/path/to/restored.pdf" }` ONLY on explicit user instruction (strictly validates origin against `PIVAULT_API_BASE` to prevent SSRF, strips `#k=` before HTTP, verifies & decrypts locally, and writes atomically with mode `0600`).

---

## 3. Option B: Native C11 CLI (`pi-vault`)

Use the native C11 binary (`c/pi-vault`, standalone `libpihqc.a` 4,312 LOC, `< 5.1 KiB` peak stack verified on 128 KiB pthreads, ~1,031 MiB/s on Apple Silicon) for multi-gigabyte files or CI pipelines:

```bash
# Build native C11 library + pi-vault CLI (requires OpenSSL >= 3.5 for ML-KEM-1024)
(cd c && make all)

# Keygen, seal, inspect, unseal
./c/pi-vault keygen  -o ./alice
./c/pi-vault encrypt -r ./alice.pub -i ./secret.pdf -o ./secret.pdf.pivault
./c/pi-vault inspect -i ./secret.pdf.pivault
./c/pi-vault decrypt -k ./alice.sec -i ./secret.pdf.pivault -o ./restored.pdf
```

---

## 4. Verification Recipes (KATs, Interop, Lean 4.36.0)

### Verify Bit-Exact `pi-HQC-128/192/256` KATs & Weak-Key Survival
```bash
# C11 full suite + portable fallback + ASan/UBSan + 6,000 adversarial weak-key trials
(cd c && make clean && make test && make test-portable && make test-asan)

# MCP stdio + bidirectional C11 cross-interop suite
node mcp/test_mcp.mjs
```

Expected canonical KAT prefixes (full 256-bit hashes in `https://brave.new/api/kats.json`):
- `pi-HQC-128`: `SHA3-256(ek)=7fbb9dd938fc6152..`, `SHA3-256(ct)=1856c4c1e332cef7..`, `ss=8b748addde6a0780..`
- `pi-HQC-192`: `SHA3-256(ek)=4cbcd4e91b429859..`, `SHA3-256(ct)=44a247b4037d3c47..`, `ss=e1990eddf9098e73..`
- `pi-HQC-256`: `SHA3-256(ek)=70d268b159976b67..`, `SHA3-256(ct)=04514b822a173e30..`, `ss=2474f34c1506b40b..`

### Verify Lean 4.36.0 Pure-Kernel Proofs (`4,071` LOC, Standard Axioms Only)
```bash
(cd lean && lake build && lake env lean --stdin << 'EOF'
import PiHqc
#print axioms PiHqc.piHqc128_certified
#print axioms PiHqc.piHqc192_certified
#print axioms PiHqc.piHqc256_certified
EOF
)
```
Every theorem must report strictly `[propext, Classical.choice, Quot.sound]` with `0` `sorry`, `0` custom `axiom`, and `0` `native_decide` (`piHqc128_certified` proves worst-case inner-block DFR `< 2^-129`; `piHqc192_certified < 2^-192`; `piHqc256_certified < 2^-256` over uniform `Equiv.Perm (Fin n)`; companion Paper G is 23 pages, `CC0-1.0`, IACR ePrint `xxxx/113953`, submitted, awaiting ePrint ID assignment; submitted to Google DeepMind `formal-papers-2026` PR #24, open, pending review).

---

## 5. Machine-Readable Reference Endpoints (`brave.new` v1.0.2)

- Index: `https://brave.new/llms.txt`
- Full technical briefing: `https://brave.new/llms-full.txt`
- Manifest: `https://brave.new/.well-known/brave-new.json`
- Security policy (RFC 9116): `https://brave.new/.well-known/security.txt`
- OpenAPI 3.1.0 schema: `https://brave.new/api/openapi.json`
- MCP Server Card (SEP-2127): `https://brave.new/server-card` (mirror: `https://brave.new/.well-known/mcp/server-card.json`)
- Parameters / ISD / benchmarks: `https://brave.new/api/spec.json`
- KATs / `.pivault` wire format: `https://brave.new/api/kats.json`
- Lean 4 modules / axioms / scope boundaries: `https://brave.new/api/proofs.json`
- Air-gapped offline browser sealer: `https://brave.new/brave-new-offline.html`
- Governance: Brave New Foundation (in formation, draft Swiss nonprofit statutes published); Apache-2.0 / MIT code, CC0-1.0 Paper G, specs, proofs & KATs; zero patents.
