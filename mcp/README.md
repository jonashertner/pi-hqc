# `pivault-mcp`: Zero-Dependency Local MCP Server for `pi-HQC` & `pi-vault`

Local Model Context Protocol (MCP) JSON-RPC 2.0 server over `stdio` giving AI coding agents (Antigravity, Claude Code, Claude Desktop, Cursor, Codex) direct, local, zero-telemetry access to triple-hybrid post-quantum file encryption (`X25519 + NIST FIPS 203 ML-KEM-1024 + Lean-4-certified pi-HQC-256 + AES-256-GCM`).

- **Zero npm dependencies:** Runs directly on `Node.js >= 20` (`npx -y @brave-new/pivault-mcp` or `node mcp/pivault-mcp.mjs`).
- **Bit-exact C11 interoperability:** Files sealed by `pivault-mcp` decrypt natively with `c/pi-vault` and `https://brave.new/`, and vice versa.
- **Strictly Offline by Default + Strict Secret-Key & Filesystem Isolation:** By default, zero network calls are permitted (`pivault_share` and `pivault_fetch_share` refuse to execute unless `PIVAULT_MCP_ALLOW_NETWORK=1` is explicitly set, and strictly pin origins to `PIVAULT_API_BASE` to prevent SSRF). `pivault_keygen` writes `<prefix>.sec` atomically with POSIX mode `0600`, scrubs zero-copy secret buffers in place via `.fill(0)`, and **never returns raw secret-key material in JSON output or stdout** so private keys never leak into LLM context windows. All paths are confined to `PIVAULT_MCP_ROOT` (defaulting to `process.cwd()`), symlinks (including dangling symlinks) are rejected via `lstatSync` + `O_NOFOLLOW`, FIFOs/non-regular files are rejected via `fstatSync().isFile()`, payload sizes are capped (`PIVAULT_MCP_MAX_BYTES`, default `256 MiB`), and incoming JSON-RPC frames are capped at `1 MiB`. Note: `crypto-engine.mjs` is the portable JS functional reference; use the native C11 `libpihqc.a` / `pi-vault` binary for hardware constant-time execution.

---

## 1. Exposed MCP Tools & Resources

| Tool | Parameters | Output / Guarantee |
| :--- | :--- | :--- |
| `pivault_keygen` | `out_prefix`, optional `force` | Writes `0600` `.sec` (17,271 B) and `0644` `.pub` (14,007 B); returns ONLY paths, sizes, layers, and public SHA3-256 fingerprint (zero secret bytes). |
| `pivault_seal` | `input_path`, `pub_path`, `output_path`, optional `force` | Encrypts and authenticates file locally into a C11-compatible `.pivault` v1 container (`PIVAULT1`, suite `0x0105`). |
| `pivault_unseal` | `input_path`, `sec_path`, `output_path`, optional `force` | Verifies all 3 KEMs, header hash, per-chunk GCM tags, final flag, and exact EOF before writing verified plaintext (`0600`). Never leaves partial output on failure. |
| `pivault_inspect` | `input_path` | Reads `.pivault` quantum-safety manifest and chunk framing without any secret key. |
| `pihqc_self_test` | *(none)* | Executes live `pi-HQC-128/192/256` KAT self-check against exact canonical C11 SHA3-256 digests. |
| `pivault_share` *(opt-in)* | `input_path`, optional `ttlSeconds`, `maxDownloads` | Requires `PIVAULT_MCP_ALLOW_NETWORK=1`. Seals locally with a fresh 32-byte ephemeral seed (`pivaultKeyGenFromSeed`), uploads ONLY `.pivault` ciphertext to `${PIVAULT_API_BASE \|\| 'https://brave.new'}/api/v1/blobs` (with optional `PIVAULT_TOKEN`), and keeps `#k=` strictly client-side. |
| `pivault_fetch_share` *(opt-in)* | `share_url`, `output_path`, optional `force` | Requires `PIVAULT_MCP_ALLOW_NETWORK=1`. Validates `share_url` origin against pinned `PIVAULT_API_BASE` (SSRF-proof), strips `#k=` before HTTP GET, authenticates and decrypts locally, and atomically writes plaintext (`0600`) inside `PIVAULT_MCP_ROOT`. |

### Optional Environment Variables (Network Tools)

- `PIVAULT_MCP_ALLOW_NETWORK=1`: Explicitly enables `pivault_share` and `pivault_fetch_share` (default unset = 100% offline).
- `PIVAULT_API_BASE`: Pinned API origin (default `https://brave.new`; `http://127.0.0.1` / `http://localhost` allowed only when explicitly set for local testing).
- `PIVAULT_TOKEN`: Optional `bn_pro_...` bearer token sent as `Authorization: Bearer ...` on `pivault_share` for up to 100 MiB / 10-year links.

Built-in read-only MCP resources: `brave-new://spec/summary`, `brave-new://kats/canonical`, and `brave-new://security/policy`.

---

## 2. 10-Second Drop-In Client Configuration

Replace `/ABSOLUTE/PATH/TO/pi-hqc/mcp/pivault-mcp.mjs` with the local path to this repository.

### Antigravity (`mcp_config.json`)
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

### Claude Code (CLI)
```bash
claude mcp add pivault -- node /ABSOLUTE/PATH/TO/pi-hqc/mcp/pivault-mcp.mjs
```

### Claude Desktop (`claude_desktop_config.json`)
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

### Cursor (`.cursor/mcp.json`)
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

### Codex (`~/.codex/config.toml`)
```toml
[mcp_servers.pivault]
command = "node"
args = ["/ABSOLUTE/PATH/TO/pi-hqc/mcp/pivault-mcp.mjs"]
```

---

## 3. Run End-to-End Automated Verification

```bash
node mcp/test_mcp.mjs
```

This spawns `pivault-mcp.mjs` over real `stdio`, runs all 7 tools and 3 resources, verifies `destructiveHint` and `openWorldHint` annotations, verifies `0600` key/plaintext permissions and zero secret leakage in `stdout`, verifies dangling-symlink rejection, workspace root confinement (`PIVAULT_MCP_ROOT`), FIFO and key-size checks, `1 MiB` JSON-RPC frame cap, 1-bit tamper rejection leaving zero partial output on disk, offline default gating + SSRF blocking + end-to-end zero-knowledge `pivault_share` / `pivault_fetch_share` round-trip over a local mock HTTP server, and **bidirectional bit-exact cross-interop with the native C11 `pi-vault` binary**.
