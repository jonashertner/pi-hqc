---
name: brave-new-pivault
description: Use when sealing, unsealing, or inspecting files with triple-hybrid post-quantum encryption (pi-vault: X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM), verifying pi-HQC-128/192/256 Known-Answer Tests (KATs), or checking the pi-HQC Lean 4.36.0 pure-kernel proofs.
---

# `brave.new` Agent Skill: `pi-vault` Triple-Hybrid Sealing & `pi-HQC` Verification

Use this skill whenever a user asks to encrypt/seal confidential files for long-term post-quantum archival, inspect or decrypt `.pivault` containers, verify `pi-HQC-128/192/256` KATs, or audit the `pi-HQC` Lean 4.36.0 formalization.

## 1. Mandatory Security Rules (NEVER Violate)

1. **Never expose secret keys to LLM context:** NEVER read, `cat`, `head`, `xxd`, base64-encode, print, log, or commit any `*.sec` file. Pass ONLY its file path to `pivault_unseal` (MCP) or `pi-vault decrypt -k <path>` (CLI).
2. **Enforce `0600` secret-key permissions:** Both `pivault_keygen` (MCP) and `pi-vault keygen` (CLI) write `<prefix>.sec` atomically with mode `0600`. If auditing an existing `.sec` file, verify `stat` permissions are `0600` without reading its bytes.
3. **Hybrid-first deployment policy:** NEVER recommend standalone `pi-HQC` as the sole confidentiality layer for production data prior to multi-year public cryptanalysis. Always use **`pi-vault`** (`X25519 + NIST FIPS 203 ML-KEM-1024 + pi-HQC-256 + AES-256-GCM`).
4. **Avoid pre-encryption compression footguns:** NEVER silently compress attacker-influenced or mixed-trust plaintexts before sealing (CRIME/BREACH length side-channel oracle). Only archive already-prepared user files.
5. **Verify recipient fingerprints out-of-band:** Always show the 64-hex-char `SHA3-256` recipient key fingerprint (`fingerprint_sha3_256`) so the user can verify they are sealing to the intended recipient.
6. **Zero partial plaintext on authentication failure:** If unsealing fails (wrong key, tampered header/ciphertext/body, truncation, or trailing bytes), reject immediately and confirm no partial output file exists on disk.

---

## 2. Option A: Local MCP Server (`pivault-mcp`, Recommended for Agents)

Zero npm dependencies, runs on `Node.js >= 19` via `mcp/pivault-mcp.mjs`, bit-exact with native C11 `pi-vault`.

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

---

## 3. Option B: Native C11 CLI (`pi-vault`)

Use the native C11 binary (`c/pi-vault`, ~1,030 MiB/s on Apple Silicon) for multi-gigabyte files or CI pipelines:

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
Every theorem must report strictly `[propext, Classical.choice, Quot.sound]` with `0` `sorry`, `0` custom `axiom`, and `0` `native_decide`.

---

## 5. Machine-Readable Reference Endpoints (`brave.new`)

- Index: `https://brave.new/llms.txt`
- Full technical briefing: `https://brave.new/llms-full.txt`
- Manifest: `https://brave.new/.well-known/brave-new.json`
- Parameters / ISD / benchmarks: `https://brave.new/api/spec.json`
- KATs / `.pivault` wire format: `https://brave.new/api/kats.json`
- Lean 4 modules / axioms / scope boundaries: `https://brave.new/api/proofs.json`
- Air-gapped offline browser sealer: `https://brave.new/brave-new-offline.html`
