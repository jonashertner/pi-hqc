#!/usr/bin/env node
/**
 * pivault-mcp: Zero-Dependency Local MCP Server for pi-HQC & pi-vault (brave.new)
 *
 * Protocol: Model Context Protocol (MCP) JSON-RPC 2.0 over stdio
 * Runtime:  Node.js >= 19 (ES2022, zero npm dependencies)
 * Security:
 *   - 100% local execution, zero network calls, zero telemetry.
 *   - Secret keys (.sec) are created atomically with POSIX mode 0600 on disk
 *     and NEVER returned in JSON tool output or stdout.
 *   - Failed unseal operations never create or leave partial output on disk.
 *   - Bit-exact wire interoperability with native C11 pi-vault and brave.new.
 */

import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { performance } from 'node:perf_hooks';

import {
  asciiBytes,
  bytesToHex,
  createShake256,
  sha3_256,
  PIHQC_PARAMS,
  pihqcKeyGenDerand,
  pihqcEncapsDerand,
  pihqcDecaps,
  pivaultKeyGen,
  pivaultInspect,
  pivaultEncrypt,
  pivaultDecrypt
} from './crypto-engine.mjs';

const SERVER_NAME = 'pivault-mcp';
const SERVER_VERSION = '1.0.0';
const SUPPORTED_PROTOCOL_VERSIONS = new Set(['2024-11-05', '2025-03-26', '2025-06-18', '2025-11-25']);
const DEFAULT_PROTOCOL_VERSION = '2024-11-05';

// Exact canonical KAT digests verified bit-for-bit against C11 c/tests/test_pihqc.c
const EXPECTED_KATS = Object.freeze({
  128: {
    name: 'pi-HQC-128',
    coinsEncBytes: 32,
    ekSha3_256: '7fbb9dd938fc6152dcb32891d8583dff81987f15f3c66a8dcad9b2be405e3fc9',
    dkSha3_256: '0b7919d677ce5c54fcc215211d343249633f2c51eb64437c7bdb95948538af58',
    ctSha3_256: '1856c4c1e332cef749f7bdd430a71216c2338a00f8eb975ce153d35ab7db6f8c',
    ssHex: '8b748addde6a07800cfb26c81827e2b3938a2e9f1083248db4020b32244467a2'
  },
  192: {
    name: 'pi-HQC-192',
    coinsEncBytes: 40,
    ekSha3_256: '4cbcd4e91b4298596921f066d365e44a070d7a95e4fcff21be37e53966805cee',
    dkSha3_256: 'a46d0185d2dd646def98e9b8de8dfb3e5e609e614646f58166b07c5a8ac45b7c',
    ctSha3_256: '44a247b4037d3c47f156f51ecd7a0a041fa6ddf881cab183d3ffafd329dc33ee',
    ssHex: 'e1990eddf9098e732ea47bcc05bf5d115b16dc3a05a38eb5389ce1e8657e9034'
  },
  256: {
    name: 'pi-HQC-256',
    coinsEncBytes: 48,
    ekSha3_256: '70d268b159976b67939d764db6dc7fabaf975c835e0622d8c200e0b7160429a5',
    dkSha3_256: '5fab5deca67527495ec610a1038dee0d6028f9b375737d1c256bac8067af0005',
    ctSha3_256: '04514b822a173e30456b90c45be4ed7557cb7ce3ded3e347935ae9087e4daffb',
    ssHex: '2474f34c1506b40b7466f2c25de4089eee4997f3221eeb66559029086c84927a'
  }
});

// ---------------------------------------------------------------------------
// File System Helpers (Atomic Permissions & No Partial Plaintext)
// ---------------------------------------------------------------------------

function requireNonEmptyString(val, fieldName) {
  if (typeof val !== 'string' || val.trim().length === 0) {
    throw new Error(`Invalid parameter '${fieldName}': expected non-empty string`);
  }
  return val;
}

function ensureNotExisting(filePath, force, label) {
  if (!force && fs.existsSync(filePath)) {
    throw new Error(
      `Refusing to overwrite existing ${label} at '${filePath}' (pass force: true to overwrite)`
    );
  }
}

function writeFileExactMode(filePath, bytes, mode) {
  const dir = path.dirname(filePath);
  fs.mkdirSync(dir, { recursive: true });
  const flags = fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_TRUNC;
  const fd = fs.openSync(filePath, flags, mode);
  try {
    fs.fchmodSync(fd, mode);
    let written = 0;
    while (written < bytes.length) {
      written += fs.writeSync(fd, bytes, written, bytes.length - written);
    }
    fs.fsyncSync(fd);
  } catch (err) {
    try { fs.closeSync(fd); } catch (_e) { /* ignore */ }
    try { fs.unlinkSync(filePath); } catch (_e) { /* ignore */ }
    throw err;
  }
  fs.closeSync(fd);
}

// ---------------------------------------------------------------------------
// Tool Implementations (5 Practical, Agent-Safe Cryptographic Tools)
// ---------------------------------------------------------------------------

function toolKeyGen(args) {
  const outPrefix = requireNonEmptyString(args?.out_prefix, 'out_prefix');
  const force = Boolean(args?.force);

  const absPrefix = path.resolve(outPrefix);
  const pubPath = `${absPrefix}.pub`;
  const secPath = `${absPrefix}.sec`;

  ensureNotExisting(pubPath, force, 'public key');
  ensureNotExisting(secPath, force, 'secret key');

  const t0 = performance.now();
  const kp = pivaultKeyGen();
  try {
    writeFileExactMode(secPath, kp.secFile, 0o600);
    writeFileExactMode(pubPath, kp.pubFile, 0o644);
  } finally {
    // Immediately scrub secret key bytes from JS heap buffer
    kp.secFile.fill(0);
  }
  const elapsedMs = Number((performance.now() - t0).toFixed(2));

  // SECURITY INVARIANT: Return ONLY paths, sizes, public fingerprint, and suite metadata.
  // Never return any secret key bytes, hex, or base64 material.
  return {
    pub_path: pubPath,
    sec_path: secPath,
    pub_bytes: kp.sizes.pubFile,
    sec_bytes: kp.sizes.secFile,
    sec_mode: '0600',
    fingerprint_sha3_256: kp.fingerprint,
    suite_id: '0x0105',
    layers: [
      'X25519 (RFC 7748, 32 B pk)',
      'ML-KEM-1024 (NIST FIPS 203 Level 5, 1,568 B pk)',
      'pi-HQC-256 (Lean-4 certified worst-case DFR < 2^-256.58, 12,391 B pk)'
    ],
    elapsed_ms: elapsedMs
  };
}

async function toolSeal(args) {
  const inputPath = path.resolve(requireNonEmptyString(args?.input_path, 'input_path'));
  const pubPath = path.resolve(requireNonEmptyString(args?.pub_path, 'pub_path'));
  const outputPath = path.resolve(requireNonEmptyString(args?.output_path, 'output_path'));
  const force = Boolean(args?.force);

  ensureNotExisting(outputPath, force, 'output file');
  if (!fs.existsSync(inputPath)) {
    throw new Error(`Input file not found: '${inputPath}'`);
  }
  if (!fs.existsSync(pubPath)) {
    throw new Error(`Recipient public key not found: '${pubPath}'`);
  }

  const t0 = performance.now();
  const pubBytes = new Uint8Array(fs.readFileSync(pubPath));
  const ptBytes = new Uint8Array(fs.readFileSync(inputPath));
  const res = await pivaultEncrypt(pubBytes, ptBytes);

  writeFileExactMode(outputPath, res.sealedBytes, 0o644);
  const elapsedMs = Number((performance.now() - t0).toFixed(2));

  return {
    output_path: outputPath,
    input_path: inputPath,
    input_bytes: res.plaintextBytes,
    output_bytes: res.sealedBytes.length,
    header_bytes: res.headerBytes,
    chunks: res.chunks,
    header_sha3_256: res.headerSha3_256,
    recipient_fingerprint_sha3_256: res.recipientFingerprint,
    aead_backend: res.aeadBackend,
    elapsed_ms: elapsedMs,
    locks: [
      'X25519 (RFC 7748, 32 B ct)',
      'ML-KEM-1024 (NIST FIPS 203 Level 5, 1,568 B ct)',
      'pi-HQC-256 (Lean-4 certified worst-case DFR < 2^-256.58, 17,975 B ct)',
      'AES-256-GCM (64 KiB streaming chunks, 45 B per-chunk AAD)'
    ]
  };
}

async function toolUnseal(args) {
  const inputPath = path.resolve(requireNonEmptyString(args?.input_path, 'input_path'));
  const secPath = path.resolve(requireNonEmptyString(args?.sec_path, 'sec_path'));
  const outputPath = path.resolve(requireNonEmptyString(args?.output_path, 'output_path'));
  const force = Boolean(args?.force);

  ensureNotExisting(outputPath, force, 'output file');
  if (!fs.existsSync(inputPath)) {
    throw new Error(`Sealed container not found: '${inputPath}'`);
  }
  if (!fs.existsSync(secPath)) {
    throw new Error(`Secret key not found: '${secPath}'`);
  }

  const t0 = performance.now();
  const secBytes = new Uint8Array(fs.readFileSync(secPath));
  const ctBytes = new Uint8Array(fs.readFileSync(inputPath));

  let res;
  try {
    // Authenticates header, all 3 KEMs, every chunk GCM tag, final flag, and exact EOF
    // BEFORE any output file is created on disk.
    res = await pivaultDecrypt(secBytes, ctBytes);
  } finally {
    // Always wipe secret key buffer from memory even on authentication failure
    secBytes.fill(0);
  }

  const plaintextSha256 = crypto.createHash('sha256').update(res.plaintext).digest('hex');
  try {
    writeFileExactMode(outputPath, res.plaintext, 0o600);
  } finally {
    res.plaintext.fill(0);
  }
  const elapsedMs = Number((performance.now() - t0).toFixed(2));

  return {
    output_path: outputPath,
    input_path: inputPath,
    plaintext_bytes: res.plaintextBytes,
    plaintext_sha256: plaintextSha256,
    chunks: res.chunks,
    header_sha3_256: res.headerSha3_256,
    recipient_fingerprint_sha3_256: res.recipientFingerprint,
    aead_backend: res.aeadBackend,
    elapsed_ms: elapsedMs,
    verified: true
  };
}

function toolInspect(args) {
  const inputPath = path.resolve(requireNonEmptyString(args?.input_path, 'input_path'));
  if (!fs.existsSync(inputPath)) {
    throw new Error(`Sealed container not found: '${inputPath}'`);
  }
  const bytes = new Uint8Array(fs.readFileSync(inputPath));
  const info = pivaultInspect(bytes);

  return {
    input_path: inputPath,
    magic: info.magic,
    version: info.version,
    suite_id: info.suiteHex,
    chunk_size: info.chunkSize,
    total_file_bytes: info.totalFileBytes,
    header_bytes: info.headerBytes,
    payload_bytes: info.payloadBytes,
    estimated_plaintext_bytes: info.estimatedPlaintextBytes,
    chunks: info.chunks,
    framing_valid: info.framingValid,
    recipient_fingerprint_sha3_256: info.recipientFingerprint,
    header_sha3_256: info.headerSha3_256,
    file_salt_hex: info.fileSaltHex,
    locks: {
      x25519_ct_bytes: info.components.x25519CtBytes,
      mlkem1024_ct_bytes: info.components.mlkem1024CtBytes,
      pihqc256_ct_bytes: info.components.pihqc256CtBytes,
      combiner: 'Domain-separated SHA3-512 (binds all 3 secrets, all 3 ciphertexts, PK hash, and file salt)',
      bulk_aead: 'AES-256-GCM (64 KiB streaming chunks, 45 B per-chunk AAD)'
    }
  };
}

function toolSelfTest() {
  const t0 = performance.now();
  const kats = {};
  let allPassed = true;

  for (const level of [128, 192, 256]) {
    const exp = EXPECTED_KATS[level];
    const p = PIHQC_PARAMS[level];
    const drbg = createShake256();
    drbg.absorb(asciiBytes(exp.name));
    drbg.finalize();
    const coinsKg = drbg.squeeze(96);
    const coinsEnc = drbg.squeeze(exp.coinsEncBytes);

    const { ek, dk } = pihqcKeyGenDerand(level, coinsKg);
    const { ct, ss: ssEnc } = pihqcEncapsDerand(level, ek, coinsEnc);
    const ssDec = pihqcDecaps(level, ct, dk);

    const ekH = bytesToHex(sha3_256(ek));
    const dkH = bytesToHex(sha3_256(dk));
    const ctH = bytesToHex(sha3_256(ct));
    const ssEncHex = bytesToHex(ssEnc);
    const ssDecHex = bytesToHex(ssDec);

    const matched =
      ek.length === p.ekBytes &&
      dk.length === p.dkBytes &&
      ct.length === p.ctBytes &&
      ekH === exp.ekSha3_256 &&
      dkH === exp.dkSha3_256 &&
      ctH === exp.ctSha3_256 &&
      ssEncHex === exp.ssHex &&
      ssDecHex === exp.ssHex;

    if (!matched) allPassed = false;
    kats[exp.name] = {
      passed: matched,
      sha3_256_ek: ekH,
      sha3_256_dk: dkH,
      sha3_256_ct: ctH,
      ss_hex: ssEncHex,
      decaps_match: ssEncHex === ssDecHex
    };
  }

  const elapsedMs = Number((performance.now() - t0).toFixed(2));
  if (!allPassed) {
    throw new Error(`pi-HQC KAT self-test failed: ${JSON.stringify(kats)}`);
  }

  return {
    passed: true,
    engine: 'brave.new zero-dependency ES2022 crypto-engine (bit-exact with C11 libpihqc.a)',
    kats,
    elapsed_ms: elapsedMs
  };
}

// ---------------------------------------------------------------------------
// MCP Tool & Resource Definitions
// ---------------------------------------------------------------------------

const TOOLS = [
  {
    name: 'pivault_keygen',
    description:
      'Generate a local triple-hybrid pi-vault keypair (X25519 + NIST FIPS 203 ML-KEM-1024 + Lean-4-certified pi-HQC-256). Writes <out_prefix>.sec atomically with mode 0600 and <out_prefix>.pub with mode 0644. Never returns raw secret-key material in JSON output.',
    inputSchema: {
      type: 'object',
      properties: {
        out_prefix: {
          type: 'string',
          description: 'Output file path prefix (creates <out_prefix>.pub and <out_prefix>.sec).'
        },
        force: {
          type: 'boolean',
          description: 'Allow overwriting existing .pub/.sec files (default: false).',
          default: false
        }
      },
      required: ['out_prefix'],
      additionalProperties: false
    },
    annotations: {
      readOnlyHint: false,
      destructiveHint: false,
      idempotentHint: false,
      openWorldHint: false
    }
  },
  {
    name: 'pivault_seal',
    description:
      'Encrypt and authenticate a local file into a bit-exact C11-compatible .pivault v1 container locked under X25519 + ML-KEM-1024 + pi-HQC-256 + streaming AES-256-GCM.',
    inputSchema: {
      type: 'object',
      properties: {
        input_path: {
          type: 'string',
          description: 'Path to the plaintext file to seal.'
        },
        pub_path: {
          type: 'string',
          description: 'Path to the recipient 14,007-byte .pub file.'
        },
        output_path: {
          type: 'string',
          description: 'Path for the output .pivault sealed container.'
        },
        force: {
          type: 'boolean',
          description: 'Allow overwriting an existing output file (default: false).',
          default: false
        }
      },
      required: ['input_path', 'pub_path', 'output_path'],
      additionalProperties: false
    },
    annotations: {
      readOnlyHint: false,
      destructiveHint: false,
      idempotentHint: false,
      openWorldHint: false
    }
  },
  {
    name: 'pivault_unseal',
    description:
      'Authenticate and decrypt a local .pivault v1 container using a local .sec key. Verifies all three KEMs, header hash, per-chunk AES-256-GCM tags, final-chunk flag, and exact EOF before writing plaintext. Never leaves partial files on authentication failure.',
    inputSchema: {
      type: 'object',
      properties: {
        input_path: {
          type: 'string',
          description: 'Path to the sealed .pivault file.'
        },
        sec_path: {
          type: 'string',
          description: 'Path to the recipient 17,271-byte .sec secret key file.'
        },
        output_path: {
          type: 'string',
          description: 'Path where verified plaintext will be written (mode 0600).'
        },
        force: {
          type: 'boolean',
          description: 'Allow overwriting an existing output file (default: false).',
          default: false
        }
      },
      required: ['input_path', 'sec_path', 'output_path'],
      additionalProperties: false
    },
    annotations: {
      readOnlyHint: false,
      destructiveHint: false,
      idempotentHint: false,
      openWorldHint: false
    }
  },
  {
    name: 'pivault_inspect',
    description:
      'Inspect the quantum-safety manifest and chunk framing of a .pivault v1 container without needing any secret key.',
    inputSchema: {
      type: 'object',
      properties: {
        input_path: {
          type: 'string',
          description: 'Path to the .pivault file to inspect.'
        }
      },
      required: ['input_path'],
      additionalProperties: false
    },
    annotations: {
      readOnlyHint: true,
      destructiveHint: false,
      idempotentHint: true,
      openWorldHint: false
    }
  },
  {
    name: 'pihqc_self_test',
    description:
      'Run a live bit-exact Known-Answer Test (KAT) self-check for pi-HQC-128, pi-HQC-192, and pi-HQC-256 against canonical C11 SHA3-256 digests.',
    inputSchema: {
      type: 'object',
      properties: {},
      additionalProperties: false
    },
    annotations: {
      readOnlyHint: true,
      destructiveHint: false,
      idempotentHint: true,
      openWorldHint: false
    }
  }
];

const RESOURCES = [
  {
    uri: 'brave-new://spec/summary',
    name: 'pi-HQC Canonical Parameter Summary',
    description: 'Compact machine-readable parameters for pi-HQC-128/192/256 and pi-vault suite 0x0105.',
    mimeType: 'application/json'
  },
  {
    uri: 'brave-new://kats/canonical',
    name: 'pi-HQC Canonical KAT Digests',
    description: 'Exact SHA3-256 KAT hashes for pi-HQC-128/192/256 matching c/tests/test_pihqc.c.',
    mimeType: 'application/json'
  },
  {
    uri: 'brave-new://security/policy',
    name: 'Hybrid-First Deployment & Agent Security Policy',
    description: 'Mandatory agent security rules for handling .sec keys and deploying triple-hybrid encryption.',
    mimeType: 'text/plain'
  }
];

function readResource(uri) {
  if (uri === 'brave-new://spec/summary') {
    const payload = {
      protocol: 'pi-HQC',
      pivault_suite: '0x0105 (X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM)',
      parameters: {
        'pi-HQC-128': { n: 26947, n1: 28, k_rs: 16, delta: 6, m: 5, w: 67, w_r: 67, w_e: 134, W_det: 9112, ek_bytes: 3401, ct_bytes: 5625, wc_dfr_lt: '2^-129.43' },
        'pi-HQC-192': { n: 59083, n1: 48, k_rs: 24, delta: 12, m: 5, w: 101, w_r: 101, w_e: 202, W_det: 20604, ek_bytes: 7418, ct_bytes: 11242, wc_dfr_lt: '2^-192.75' },
        'pi-HQC-256': { n: 98869, n1: 70, k_rs: 32, delta: 19, m: 5, w: 132, w_r: 132, w_e: 264, W_det: 35112, ek_bytes: 12391, ct_bytes: 17975, wc_dfr_lt: '2^-256.58' }
      },
      lean4_verification: {
        toolchain: 'leanprover/lean4:v4.36.0',
        loc: 4071,
        modules: 11,
        axioms: ['propext', 'Classical.choice', 'Quot.sound']
      }
    };
    return [{ uri, mimeType: 'application/json', text: JSON.stringify(payload, null, 2) }];
  }
  if (uri === 'brave-new://kats/canonical') {
    return [{ uri, mimeType: 'application/json', text: JSON.stringify(EXPECTED_KATS, null, 2) }];
  }
  if (uri === 'brave-new://security/policy') {
    const text = [
      'HYBRID-FIRST DEPLOYMENT POLICY (brave.new):',
      '1. Never deploy standalone pi-HQC as the sole confidentiality layer prior to multi-year public cryptanalysis.',
      '2. Use pi-vault (X25519 + NIST FIPS 203 ML-KEM-1024 + pi-HQC-256 + AES-256-GCM) for real files today.',
      '3. Never read, print, log, commit, or paste .sec secret key files into LLM prompts or chat history.',
      '4. Never compress attacker-influenced plaintext before encrypting (CRIME/BREACH length side channel).',
      '5. Always verify key fingerprints out-of-band before sealing sensitive files to a recipient .pub key.'
    ].join('\n');
    return [{ uri, mimeType: 'text/plain', text }];
  }
  throw new Error(`Unknown resource URI: ${uri}`);
}

// ---------------------------------------------------------------------------
// JSON-RPC 2.0 over stdio Transport (Newline-Delimited + Content-Length Safe)
// ---------------------------------------------------------------------------

let transportFraming = 'ndjson'; // Switches to 'lsp' automatically if client sends Content-Length

function sendJsonRpc(msg) {
  const json = JSON.stringify(msg);
  if (transportFraming === 'lsp') {
    const len = Buffer.byteLength(json, 'utf8');
    process.stdout.write(`Content-Length: ${len}\r\n\r\n${json}`);
  } else {
    process.stdout.write(`${json}\n`);
  }
}

function sendResult(id, result) {
  sendJsonRpc({ jsonrpc: '2.0', id, result });
}

function sendError(id, code, message, data) {
  const err = { code, message };
  if (data !== undefined) err.data = data;
  sendJsonRpc({ jsonrpc: '2.0', id, error: err });
}

async function handleRequest(msg) {
  if (!msg || typeof msg !== 'object' || msg.jsonrpc !== '2.0' || typeof msg.method !== 'string') {
    if (msg && msg.id !== undefined) {
      sendError(msg.id, -32600, 'Invalid JSON-RPC 2.0 request');
    }
    return;
  }

  const { id, method, params } = msg;
  const isNotification = id === undefined || id === null;

  try {
    switch (method) {
      case 'initialize': {
        const requested = params?.protocolVersion;
        const negotiated = SUPPORTED_PROTOCOL_VERSIONS.has(requested)
          ? requested
          : DEFAULT_PROTOCOL_VERSION;
        sendResult(id, {
          protocolVersion: negotiated,
          capabilities: {
            tools: { listChanged: false },
            resources: { subscribe: false, listChanged: false }
          },
          serverInfo: {
            name: SERVER_NAME,
            version: SERVER_VERSION
          },
          instructions:
            'Local triple-hybrid post-quantum file encryption server (X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM). Secret keys (.sec) stay on disk with mode 0600 and are never returned in tool output. Never read or print .sec file contents into context.'
        });
        return;
      }

      case 'notifications/initialized':
      case 'notifications/cancelled':
        return;

      case 'ping':
        if (!isNotification) sendResult(id, {});
        return;

      case 'tools/list':
        sendResult(id, { tools: TOOLS });
        return;

      case 'tools/call': {
        const toolName = params?.name;
        const toolArgs = params?.arguments ?? {};
        let result;
        try {
          switch (toolName) {
            case 'pivault_keygen':
              result = toolKeyGen(toolArgs);
              break;
            case 'pivault_seal':
              result = await toolSeal(toolArgs);
              break;
            case 'pivault_unseal':
              result = await toolUnseal(toolArgs);
              break;
            case 'pivault_inspect':
              result = toolInspect(toolArgs);
              break;
            case 'pihqc_self_test':
              result = toolSelfTest();
              break;
            default:
              sendError(id, -32602, `Unknown tool: ${String(toolName)}`);
              return;
          }
          sendResult(id, {
            content: [{ type: 'text', text: JSON.stringify(result, null, 2) }],
            structuredContent: result,
            isError: false
          });
        } catch (toolErr) {
          const message = toolErr instanceof Error ? toolErr.message : String(toolErr);
          sendResult(id, {
            content: [{ type: 'text', text: JSON.stringify({ error: message }, null, 2) }],
            isError: true
          });
        }
        return;
      }

      case 'resources/list':
        sendResult(id, { resources: RESOURCES });
        return;

      case 'resources/read': {
        const uri = requireNonEmptyString(params?.uri, 'uri');
        const contents = readResource(uri);
        sendResult(id, { contents });
        return;
      }

      default:
        if (!isNotification) {
          sendError(id, -32601, `Method not found: ${method}`);
        }
        return;
    }
  } catch (err) {
    if (!isNotification) {
      sendError(id, -32603, err instanceof Error ? err.message : String(err));
    }
  }
}

// Serialized stdin message pump
let rawBuffer = Buffer.alloc(0);
let queue = Promise.resolve();

function enqueuePayload(jsonText) {
  queue = queue.then(async () => {
    let msg;
    try {
      msg = JSON.parse(jsonText);
    } catch (_err) {
      sendError(null, -32700, 'Parse error: malformed JSON');
      return;
    }
    await handleRequest(msg);
  }).catch((err) => {
    process.stderr.write(`[pivault-mcp] unhandled error: ${err}\n`);
  });
}

function drainBuffer() {
  while (rawBuffer.length > 0) {
    // Strip leading CR/LF whitespace between messages
    let start = 0;
    while (start < rawBuffer.length && (rawBuffer[start] === 0x0a || rawBuffer[start] === 0x0d)) {
      start++;
    }
    if (start > 0) {
      rawBuffer = rawBuffer.subarray(start);
      if (rawBuffer.length === 0) break;
    }

    // Detect optional LSP Content-Length framing
    const prefix = rawBuffer.subarray(0, Math.min(rawBuffer.length, 16)).toString('ascii');
    if (prefix.startsWith('Content-Length:')) {
      transportFraming = 'lsp';
      const sepIdx = rawBuffer.indexOf('\r\n\r\n');
      if (sepIdx === -1) break;
      const header = rawBuffer.subarray(0, sepIdx).toString('ascii');
      const match = /Content-Length:\s*(\d+)/i.exec(header);
      if (!match) {
        sendError(null, -32700, 'Malformed Content-Length header');
        rawBuffer = Buffer.alloc(0);
        break;
      }
      const contentLen = parseInt(match[1], 10);
      const bodyStart = sepIdx + 4;
      if (rawBuffer.length < bodyStart + contentLen) break;
      const body = rawBuffer.subarray(bodyStart, bodyStart + contentLen).toString('utf8');
      rawBuffer = rawBuffer.subarray(bodyStart + contentLen);
      enqueuePayload(body);
    } else {
      // Standard MCP stdio newline-delimited JSON-RPC 2.0
      const nlIdx = rawBuffer.indexOf(0x0a);
      if (nlIdx === -1) break;
      const line = rawBuffer.subarray(0, nlIdx).toString('utf8').trim();
      rawBuffer = rawBuffer.subarray(nlIdx + 1);
      if (line.length > 0) {
        enqueuePayload(line);
      }
    }
  }
}

process.stdin.on('data', (chunk) => {
  rawBuffer = Buffer.concat([rawBuffer, chunk]);
  drainBuffer();
});

process.stdin.on('end', () => {
  const trailing = rawBuffer.toString('utf8').trim();
  if (trailing.length > 0 && !trailing.startsWith('Content-Length:')) {
    enqueuePayload(trailing);
  }
  queue.finally(() => process.exit(0));
});
