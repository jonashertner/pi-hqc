# `pivault-mcp`: Zero-Dependency Local MCP Server for `pi-HQC` & `pi-vault`

Local Model Context Protocol (MCP) JSON-RPC 2.0 server over `stdio` giving AI coding agents (Antigravity, Claude Code, Claude Desktop, Cursor, Codex) direct, local, zero-telemetry access to triple-hybrid post-quantum file encryption (`X25519 + NIST FIPS 203 ML-KEM-1024 + Lean-4-certified pi-HQC-256 + AES-256-GCM`).

- **Zero npm dependencies:** Runs directly on `Node.js >= 19` (`node mcp/pivault-mcp.mjs`).
- **Bit-exact C11 interoperability:** Files sealed by `pivault-mcp` decrypt natively with `c/pi-vault` and `https://brave.new/`, and vice versa.
- **Strict Secret-Key & Filesystem Isolation:** `pivault_keygen` writes `<prefix>.sec` atomically with POSIX mode `0600`, scrubs zero-copy secret buffers in place via `.fill(0)`, and **never returns raw secret-key material in JSON output or stdout** so private keys never leak into LLM context windows. All paths are confined to `PIVAULT_MCP_ROOT` (defaulting to `process.cwd()`), symlinks (including dangling symlinks) are rejected via `lstatSync` + `O_NOFOLLOW`, FIFOs/non-regular files are rejected via `fstatSync().isFile()`, payload sizes are capped (`PIVAULT_MCP_MAX_BYTES`, default `256 MiB`), and incoming JSON-RPC frames are capped at `1 MiB`. Note: `crypto-engine.mjs` is the portable JS functional reference; use the native C11 `libpihqc.a` / `pi-vault` binary for hardware constant-time execution.

---

## 1. Exposed MCP Tools & Resources

| Tool | Parameters | Output / Guarantee |
| :--- | :--- | :--- |
| `pivault_keygen` | `out_prefix`, optional `force` | Writes `0600` `.sec` (17,271 B) and `0644` `.pub` (14,007 B); returns ONLY paths, sizes, layers, and public SHA3-256 fingerprint (zero secret bytes). |
| `pivault_seal` | `input_path`, `pub_path`, `output_path`, optional `force` | Encrypts and authenticates file locally into a C11-compatible `.pivault` v1 container (`PIVAULT1`, suite `0x0105`). |
| `pivault_unseal` | `input_path`, `sec_path`, `output_path`, optional `force` | Verifies all 3 KEMs, header hash, per-chunk GCM tags, final flag, and exact EOF before writing verified plaintext (`0600`). Never leaves partial output on failure. |
| `pivault_inspect` | `input_path` | Reads `.pivault` quantum-safety manifest and chunk framing without any secret key. |
| `pihqc_self_test` | *(none)* | Executes live `pi-HQC-128/192/256` KAT self-check against exact canonical C11 SHA3-256 digests. |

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

This spawns `pivault-mcp.mjs` over real `stdio`, runs all 5 tools and 3 resources, verifies `destructiveHint` annotations, verifies `0600` key/plaintext permissions and zero secret leakage in `stdout`, verifies dangling-symlink rejection, workspace root confinement (`PIVAULT_MCP_ROOT`), FIFO and key-size checks, `1 MiB` JSON-RPC frame cap, 1-bit tamper rejection leaving zero partial output on disk, and **bidirectional bit-exact cross-interop with the native C11 `pi-vault` binary**.
