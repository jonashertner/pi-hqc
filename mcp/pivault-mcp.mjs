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
  PIVAULT_CONSTANTS,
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
const DEFAULT_MAX_PAYLOAD_BYTES = 256 * 1024 * 1024; // 256 MiB
const MAX_RPC_FRAME_BYTES = 1024 * 1024;             // 1 MiB cap on incoming JSON-RPC frames
const MAX_LSP_HEADER_BYTES = 4096;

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
// File System Helpers (Workspace Confinement, O_NOFOLLOW, Atomic Permissions)
// ---------------------------------------------------------------------------

function requireNonEmptyString(val, fieldName) {
  if (typeof val !== 'string' || val.trim().length === 0) {
    throw new Error(`Invalid parameter '${fieldName}': expected non-empty string`);
  }
  return val;
}

function getMaxPayloadBytes() {
  const raw = process.env.PIVAULT_MCP_MAX_BYTES;
  if (raw === undefined || raw.trim() === '') {
    return DEFAULT_MAX_PAYLOAD_BYTES;
  }
  const parsed = Number(raw);
  if (!Number.isSafeInteger(parsed) || parsed <= 0) {
    throw new Error(`Invalid PIVAULT_MCP_MAX_BYTES environment variable: '${raw}'`);
  }
  return parsed;
}

function getWorkspaceRoot() {
  const rawRoot =
    process.env.PIVAULT_MCP_ROOT && process.env.PIVAULT_MCP_ROOT.trim().length > 0
      ? process.env.PIVAULT_MCP_ROOT
      : process.cwd();
  return fs.realpathSync(path.resolve(rawRoot));
}

function isWithinRoot(candidate, root) {
  const rel = path.relative(root, candidate);
  return rel === '' || (!rel.startsWith('..') && !path.isAbsolute(rel));
}

function resolveConfinedPath(rawPath, fieldName) {
  const val = requireNonEmptyString(rawPath, fieldName);
  if (val.includes('\0')) {
    throw new Error(`Invalid parameter '${fieldName}': NUL byte not permitted`);
  }
  const realRoot = getWorkspaceRoot();
  const absInput = path.isAbsolute(val) ? path.resolve(val) : path.resolve(realRoot, val);

  const base = path.basename(absInput);
  if (!base || base === '.' || base === '..') {
    throw new Error(`Invalid file path for '${fieldName}': '${val}'`);
  }
  const parentDir = path.dirname(absInput);

  // Walk upward to deepest existing ancestor while validating confinement & rejecting dangling dir symlinks
  let cur = parentDir;
  const missing = [];
  while (true) {
    try {
      fs.lstatSync(cur);
    } catch (err) {
      if (err && err.code === 'ENOENT') {
        const up = path.dirname(cur);
        if (up === cur) {
          throw new Error(`Cannot resolve parent directory for '${fieldName}': '${val}'`);
        }
        missing.unshift(path.basename(cur));
        cur = up;
        continue;
      }
      throw err;
    }

    let realCur;
    try {
      realCur = fs.realpathSync(cur);
    } catch (_err) {
      throw new Error(`Refusing to follow broken or dangling directory symlink for '${fieldName}': '${cur}'`);
    }
    const realCurStat = fs.statSync(realCur);
    if (!realCurStat.isDirectory()) {
      throw new Error(`Parent path for '${fieldName}' is not a directory: '${cur}'`);
    }
    if (!isWithinRoot(realCur, realRoot)) {
      throw new Error(
        `Path '${val}' escapes confined workspace root '${realRoot}' (set PIVAULT_MCP_ROOT to adjust root)`
      );
    }

    for (const seg of missing) {
      if (!seg || seg === '.' || seg === '..') {
        throw new Error(`Invalid path segment in '${fieldName}': '${val}'`);
      }
    }

    const canonicalDir = missing.length > 0 ? path.join(realCur, ...missing) : realCur;
    const canonicalPath = path.join(canonicalDir, base);
    if (!isWithinRoot(canonicalPath, realRoot)) {
      throw new Error(
        `Path '${val}' escapes confined workspace root '${realRoot}' (set PIVAULT_MCP_ROOT to adjust root)`
      );
    }

    // Check target via lstatSync so BOTH live and dangling symlinks are caught immediately
    try {
      const targetStat = fs.lstatSync(canonicalPath);
      if (targetStat.isSymbolicLink()) {
        throw new Error(`Refusing to follow or overwrite symbolic link for '${fieldName}': '${canonicalPath}'`);
      }
    } catch (lstatErr) {
      if (!lstatErr || lstatErr.code !== 'ENOENT') {
        throw lstatErr;
      }
    }

    return { canonicalPath, canonicalDir, realRoot };
  }
}

function assertTargetWritable(filePath, force, label) {
  try {
    const st = fs.lstatSync(filePath);
    if (st.isSymbolicLink()) {
      throw new Error(`Refusing to overwrite symbolic link for ${label}: '${filePath}'`);
    }
    if (!st.isFile()) {
      throw new Error(`Refusing to overwrite non-regular ${label}: '${filePath}'`);
    }
    if (!force) {
      throw new Error(
        `Refusing to overwrite existing ${label} at '${filePath}' (pass force: true to overwrite)`
      );
    }
  } catch (err) {
    if (err && err.code === 'ENOENT') {
      return;
    }
    throw err;
  }
}

function readFileNoFollow(filePath, { exactBytes = null, maxBytes = getMaxPayloadBytes(), label = 'file' } = {}) {
  const flags =
    fs.constants.O_RDONLY |
    (fs.constants.O_NOFOLLOW || 0) |
    (fs.constants.O_NONBLOCK || 0);

  let fd;
  try {
    fd = fs.openSync(filePath, flags);
  } catch (err) {
    if (err && err.code === 'ELOOP') {
      throw new Error(`Refusing to follow symbolic link for ${label}: '${filePath}'`);
    }
    throw new Error(`Cannot open ${label} '${filePath}': ${err.message}`);
  }

  try {
    const st = fs.fstatSync(fd);
    if (!st.isFile()) {
      throw new Error(`Refusing to read non-regular ${label} (FIFO/device/directory): '${filePath}'`);
    }
    if (exactBytes !== null && st.size !== exactBytes) {
      throw new Error(`Invalid ${label} size: expected exactly ${exactBytes} bytes, got ${st.size}`);
    }
    if (st.size > maxBytes) {
      throw new Error(`${label} exceeds maximum allowed size (${st.size} > ${maxBytes} bytes)`);
    }

    // Buffer.alloc always allocates a dedicated unpooled ArrayBuffer so zero-copy views
    // can be scrubbed in place via buf.fill(0) with zero unwiped heap copies.
    const buf = Buffer.alloc(st.size);
    let offset = 0;
    while (offset < st.size) {
      const n = fs.readSync(fd, buf, offset, st.size - offset, null);
      if (n === 0) {
        throw new Error(`Unexpected EOF while reading ${label}: '${filePath}'`);
      }
      offset += n;
    }
    const probe = Buffer.allocUnsafe(1);
    if (fs.readSync(fd, probe, 0, 1, null) !== 0) {
      throw new Error(`${label} changed size concurrently during read: '${filePath}'`);
    }
    return buf;
  } finally {
    try { fs.closeSync(fd); } catch (_e) { /* ignore */ }
  }
}

function ensureDirConfined(canonicalDir, realRoot) {
  fs.mkdirSync(canonicalDir, { recursive: true });
  const realDir = fs.realpathSync(canonicalDir);
  if (!isWithinRoot(realDir, realRoot)) {
    throw new Error(`Output directory '${canonicalDir}' escaped workspace root '${realRoot}'`);
  }
}

function writeFileExactMode(filePath, bytes, mode, { force = false, label = 'output file', realRoot } = {}) {
  assertTargetWritable(filePath, force, label);
  const dir = path.dirname(filePath);
  ensureDirConfined(dir, realRoot ?? getWorkspaceRoot());

  const noFollow = fs.constants.O_NOFOLLOW || 0;

  if (!force) {
    const flags = fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL | noFollow;
    let fd;
    try {
      fd = fs.openSync(filePath, flags, mode);
    } catch (err) {
      if (err && err.code === 'EEXIST') {
        throw new Error(
          `Refusing to overwrite existing ${label} at '${filePath}' (pass force: true to overwrite)`
        );
      }
      if (err && err.code === 'ELOOP') {
        throw new Error(`Refusing to follow symbolic link for ${label}: '${filePath}'`);
      }
      throw err;
    }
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
    return;
  }

  // force === true: atomic sibling temp file (O_CREAT | O_EXCL | O_NOFOLLOW) + lstat check + rename
  let tmpPath = null;
  let fd = null;
  for (let attempt = 0; attempt < 16; attempt++) {
    const randHex = crypto.randomBytes(8).toString('hex');
    const candidate = path.join(dir, `.pivault-mcp.tmp.${randHex}`);
    try {
      fd = fs.openSync(
        candidate,
        fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL | noFollow,
        mode
      );
      tmpPath = candidate;
      break;
    } catch (err) {
      if (err && err.code === 'EEXIST') continue;
      throw err;
    }
  }
  if (fd === null || tmpPath === null) {
    throw new Error(`Failed to allocate unique temporary file in '${dir}'`);
  }

  try {
    fs.fchmodSync(fd, mode);
    let written = 0;
    while (written < bytes.length) {
      written += fs.writeSync(fd, bytes, written, bytes.length - written);
    }
    fs.fsyncSync(fd);
    fs.closeSync(fd);
    fd = null;

    // Re-check right before rename so we never overwrite a symlink or non-regular file
    assertTargetWritable(filePath, true, label);
    fs.renameSync(tmpPath, filePath);
    tmpPath = null;
  } catch (err) {
    if (fd !== null) {
      try { fs.closeSync(fd); } catch (_e) { /* ignore */ }
    }
    if (tmpPath !== null) {
      try { fs.unlinkSync(tmpPath); } catch (_e) { /* ignore */ }
    }
    throw err;
  }
}

// ---------------------------------------------------------------------------
// Tool Implementations (5 Practical, Agent-Safe Cryptographic Tools)
// ---------------------------------------------------------------------------

function toolKeyGen(args) {
  const outPrefix = requireNonEmptyString(args?.out_prefix, 'out_prefix');
  if (outPrefix.endsWith('/') || outPrefix.endsWith(path.sep)) {
    throw new Error(`Invalid parameter 'out_prefix': must not end with a directory separator`);
  }
  const force = Boolean(args?.force);

  const pubResolved = resolveConfinedPath(`${outPrefix}.pub`, 'out_prefix');
  const secResolved = resolveConfinedPath(`${outPrefix}.sec`, 'out_prefix');
  const pubPath = pubResolved.canonicalPath;
  const secPath = secResolved.canonicalPath;

  // Check both targets upfront before creating anything
  assertTargetWritable(pubPath, force, 'public key');
  assertTargetWritable(secPath, force, 'secret key');

  const t0 = performance.now();
  const kp = pivaultKeyGen();
  let pubWritten = false;
  try {
    writeFileExactMode(pubPath, kp.pubFile, 0o644, {
      force,
      label: 'public key',
      realRoot: pubResolved.realRoot
    });
    pubWritten = true;
    writeFileExactMode(secPath, kp.secFile, 0o600, {
      force,
      label: 'secret key',
      realRoot: secResolved.realRoot
    });
  } catch (err) {
    if (pubWritten) {
      try { fs.unlinkSync(pubPath); } catch (_e) { /* ignore */ }
    }
    throw err;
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
  const inputResolved = resolveConfinedPath(args?.input_path, 'input_path');
  const pubResolved = resolveConfinedPath(args?.pub_path, 'pub_path');
  const outputResolved = resolveConfinedPath(args?.output_path, 'output_path');
  const force = Boolean(args?.force);

  const inputPath = inputResolved.canonicalPath;
  const pubPath = pubResolved.canonicalPath;
  const outputPath = outputResolved.canonicalPath;

  assertTargetWritable(outputPath, force, 'output file');

  const t0 = performance.now();
  const maxBytes = getMaxPayloadBytes();
  const pubBuf = readFileNoFollow(pubPath, {
    exactBytes: PIVAULT_CONSTANTS.PUB_FILE_BYTES,
    label: 'recipient public key'
  });
  const ptBuf = readFileNoFollow(inputPath, {
    maxBytes,
    label: 'plaintext input file'
  });

  const pubBytes = new Uint8Array(pubBuf.buffer, pubBuf.byteOffset, pubBuf.byteLength);
  const ptBytes = new Uint8Array(ptBuf.buffer, ptBuf.byteOffset, ptBuf.byteLength);

  let res;
  try {
    res = await pivaultEncrypt(pubBytes, ptBytes);
  } finally {
    ptBuf.fill(0);
  }

  writeFileExactMode(outputPath, res.sealedBytes, 0o644, {
    force,
    label: 'output file',
    realRoot: outputResolved.realRoot
  });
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
  const inputResolved = resolveConfinedPath(args?.input_path, 'input_path');
  const secResolved = resolveConfinedPath(args?.sec_path, 'sec_path');
  const outputResolved = resolveConfinedPath(args?.output_path, 'output_path');
  const force = Boolean(args?.force);

  const inputPath = inputResolved.canonicalPath;
  const secPath = secResolved.canonicalPath;
  const outputPath = outputResolved.canonicalPath;

  assertTargetWritable(outputPath, force, 'output file');

  const t0 = performance.now();
  const maxBytes = getMaxPayloadBytes();
  const secBuf = readFileNoFollow(secPath, {
    exactBytes: PIVAULT_CONSTANTS.SEC_FILE_BYTES,
    label: 'secret key'
  });

  // Zero-copy Uint8Array view over secBuf's dedicated ArrayBuffer so secBuf.fill(0)
  // wipes the exact bytes used by pivaultDecrypt with zero unwiped heap copy.
  const secBytes = new Uint8Array(secBuf.buffer, secBuf.byteOffset, secBuf.byteLength);

  let res;
  try {
    const ctBuf = readFileNoFollow(inputPath, {
      maxBytes,
      label: 'sealed container'
    });
    const ctBytes = new Uint8Array(ctBuf.buffer, ctBuf.byteOffset, ctBuf.byteLength);

    // Authenticates header, all 3 KEMs, every chunk GCM tag, final flag, and exact EOF
    // BEFORE any output file is created on disk.
    res = await pivaultDecrypt(secBytes, ctBytes);
  } finally {
    // Always wipe the backing secret key buffer in place even on error or auth failure
    secBuf.fill(0);
  }

  const plaintextSha256 = crypto.createHash('sha256').update(res.plaintext).digest('hex');
  try {
    writeFileExactMode(outputPath, res.plaintext, 0o600, {
      force,
      label: 'output file',
      realRoot: outputResolved.realRoot
    });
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
  const inputResolved = resolveConfinedPath(args?.input_path, 'input_path');
  const inputPath = inputResolved.canonicalPath;
  const maxBytes = getMaxPayloadBytes();
  const buf = readFileNoFollow(inputPath, {
    maxBytes,
    label: 'sealed container'
  });
  const bytes = new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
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
      destructiveHint: true,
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
      destructiveHint: true,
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
      destructiveHint: true,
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

// Serialized stdin message pump (strict 1 MiB cap on rawBuffer and RPC frames)
let rawBuffer = Buffer.alloc(0);
let queue = Promise.resolve();
let discardingOversizedLine = false;
let discardingLspBytes = 0;

function enqueueError(id, code, message) {
  queue = queue.then(() => {
    sendError(id, code, message);
  }).catch((err) => {
    process.stderr.write(`[pivault-mcp] unhandled error: ${err}\n`);
  });
}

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
      if (sepIdx === -1) {
        if (rawBuffer.length > MAX_LSP_HEADER_BYTES) {
          enqueueError(null, -32600, `LSP header exceeds maximum size (${MAX_LSP_HEADER_BYTES} bytes)`);
          rawBuffer = Buffer.alloc(0);
          discardingOversizedLine = true;
        }
        break;
      }
      if (sepIdx > MAX_LSP_HEADER_BYTES) {
        enqueueError(null, -32600, `LSP header exceeds maximum size (${MAX_LSP_HEADER_BYTES} bytes)`);
        rawBuffer = Buffer.alloc(0);
        break;
      }
      const header = rawBuffer.subarray(0, sepIdx).toString('ascii');
      const match = /Content-Length:\s*(\d+)/i.exec(header);
      if (!match) {
        enqueueError(null, -32700, 'Malformed Content-Length header');
        rawBuffer = Buffer.alloc(0);
        break;
      }
      const contentLen = parseInt(match[1], 10);
      if (!Number.isSafeInteger(contentLen) || contentLen < 0 || contentLen > MAX_RPC_FRAME_BYTES) {
        enqueueError(
          null,
          -32600,
          `JSON-RPC frame exceeds maximum size (${MAX_RPC_FRAME_BYTES} bytes)`
        );
        const bodyStart = sepIdx + 4;
        const alreadyHave = Math.max(0, rawBuffer.length - bodyStart);
        if (Number.isSafeInteger(contentLen) && contentLen > alreadyHave) {
          discardingLspBytes = contentLen - alreadyHave;
          rawBuffer = Buffer.alloc(0);
        } else if (Number.isSafeInteger(contentLen) && contentLen >= 0) {
          rawBuffer = rawBuffer.subarray(bodyStart + contentLen);
        } else {
          rawBuffer = Buffer.alloc(0);
        }
        continue;
      }
      const bodyStart = sepIdx + 4;
      if (rawBuffer.length < bodyStart + contentLen) break;
      const body = rawBuffer.subarray(bodyStart, bodyStart + contentLen).toString('utf8');
      rawBuffer = rawBuffer.subarray(bodyStart + contentLen);
      enqueuePayload(body);
    } else {
      // Standard MCP stdio newline-delimited JSON-RPC 2.0
      const nlIdx = rawBuffer.indexOf(0x0a);
      if (nlIdx === -1) {
        if (rawBuffer.length > MAX_RPC_FRAME_BYTES) {
          enqueueError(
            null,
            -32600,
            `JSON-RPC frame exceeds maximum size (${MAX_RPC_FRAME_BYTES} bytes)`
          );
          rawBuffer = Buffer.alloc(0);
          discardingOversizedLine = true;
        }
        break;
      }
      if (nlIdx > MAX_RPC_FRAME_BYTES) {
        enqueueError(
          null,
          -32600,
          `JSON-RPC frame exceeds maximum size (${MAX_RPC_FRAME_BYTES} bytes)`
        );
        rawBuffer = rawBuffer.subarray(nlIdx + 1);
        continue;
      }
      const line = rawBuffer.subarray(0, nlIdx).toString('utf8').trim();
      rawBuffer = rawBuffer.subarray(nlIdx + 1);
      if (line.length > 0) {
        enqueuePayload(line);
      }
    }
  }
}

function feedStdinChunk(chunk) {
  let slice = chunk;
  while (slice.length > 0) {
    if (discardingLspBytes > 0) {
      if (slice.length <= discardingLspBytes) {
        discardingLspBytes -= slice.length;
        return;
      }
      slice = slice.subarray(discardingLspBytes);
      discardingLspBytes = 0;
      continue;
    }

    if (discardingOversizedLine) {
      const nl = slice.indexOf(0x0a);
      if (nl === -1) {
        return;
      }
      discardingOversizedLine = false;
      slice = slice.subarray(nl + 1);
      continue;
    }

    const available = MAX_RPC_FRAME_BYTES - rawBuffer.length;
    if (slice.length <= available) {
      rawBuffer = Buffer.concat([rawBuffer, slice]);
      drainBuffer();
      return;
    }

    // Chunk would exceed MAX_RPC_FRAME_BYTES: process up to any valid newline within budget first
    const head = slice.subarray(0, available);
    const nlInHead = head.indexOf(0x0a);
    if (nlInHead !== -1) {
      rawBuffer = Buffer.concat([rawBuffer, slice.subarray(0, nlInHead + 1)]);
      slice = slice.subarray(nlInHead + 1);
      drainBuffer();
      continue;
    }

    // No newline within 1 MiB cap -> reject oversized frame cleanly without growing rawBuffer
    rawBuffer = Buffer.alloc(0);
    enqueueError(
      null,
      -32600,
      `JSON-RPC frame exceeds maximum size (${MAX_RPC_FRAME_BYTES} bytes)`
    );
    const nlLater = slice.indexOf(0x0a);
    if (nlLater === -1) {
      discardingOversizedLine = true;
      return;
    }
    slice = slice.subarray(nlLater + 1);
  }
}

process.stdin.on('data', (chunk) => {
  feedStdinChunk(chunk);
});

process.stdin.on('end', () => {
  if (!discardingOversizedLine && discardingLspBytes === 0 && rawBuffer.length > 0) {
    if (rawBuffer.length > MAX_RPC_FRAME_BYTES) {
      enqueueError(
        null,
        -32600,
        `JSON-RPC frame exceeds maximum size (${MAX_RPC_FRAME_BYTES} bytes)`
      );
    } else {
      const trailing = rawBuffer.toString('utf8').trim();
      if (trailing.length > 0 && !trailing.startsWith('Content-Length:')) {
        enqueuePayload(trailing);
      }
    }
  }
  rawBuffer = Buffer.alloc(0);
  queue.finally(() => process.exit(0));
});
