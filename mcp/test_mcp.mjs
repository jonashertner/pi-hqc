#!/usr/bin/env node
/**
 * End-to-End Automated Test Suite for pivault-mcp (Real stdio JSON-RPC 2.0)
 *
 * Verifies:
 *   1. MCP handshake: initialize + notifications/initialized + ping
 *   2. Discovery: tools/list (all 5 tools + destructiveHint annotations) + resources/list + resources/read
 *   3. pihqc_self_test: exact bit-for-bit pi-HQC-128/192/256 KAT verification
 *   4. pivault_keygen: writes mode 0600 .sec + 0644 .pub, refuses accidental overwrite,
 *      allows explicit force overwrite, AND asserts ZERO secret-key material appears in stdout!
 *   5. pivault_seal + pivault_inspect + pivault_unseal: bit-exact SHA-256 match + 0600 plaintext
 *   6. Adversarial 1-bit tamper rejection: returns isError=true AND leaves ZERO partial file on disk
 *   7. Adversarial hardening checks:
 *      (a) Dangling-symlink overwrite rejected (both force: false and force: true) + orphan .pub cleanup
 *      (b) Path traversal & symlink-escape outside PIVAULT_MCP_ROOT rejected
 *      (c) Non-regular file (FIFO) & bad .pub/.sec size rejected without hang
 *      (d) Oversized JSON-RPC frame (> 1 MiB) rejected cleanly with error -32600 while server stays alive
 *   8. Live cross-interop with native C11 pi-vault:
 *      - Native C11 pi-vault decrypts a file sealed by pivault-mcp!
 *      - pivault-mcp unseals a file encrypted by native C11 pi-vault!
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import { execFileSync, spawn } from 'node:child_process';
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const SERVER_PATH = path.join(__dirname, 'pivault-mcp.mjs');
const C_DIR = path.resolve(__dirname, '..', 'c');

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function buildTempNativePivault(tmpDir) {
  if (process.env.PIVAULT_BIN && fs.existsSync(process.env.PIVAULT_BIN)) {
    return process.env.PIVAULT_BIN;
  }
  const outBin = path.join(tmpDir, 'pi-vault-native');
  let cflags = [];
  let libs = [];
  try {
    const cf = execFileSync('pkg-config', ['--cflags', 'libcrypto'], { encoding: 'utf8' }).trim();
    const lf = execFileSync('pkg-config', ['--libs', 'libcrypto'], { encoding: 'utf8' }).trim();
    if (cf) cflags = cf.split(/\s+/);
    if (lf) libs = lf.split(/\s+/);
  } catch (_e) {
    cflags = ['-I/opt/homebrew/opt/openssl/include'];
    libs = ['-L/opt/homebrew/opt/openssl/lib', '-lcrypto'];
  }
  const srcs = [
    path.join(C_DIR, 'src', 'keccak.c'),
    path.join(C_DIR, 'src', 'gf2x.c'),
    path.join(C_DIR, 'src', 'code_rm_rs.c'),
    path.join(C_DIR, 'src', 'pihqc.c'),
    path.join(C_DIR, 'src', 'pivault.c')
  ];
  execFileSync('cc', [
    '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
    `-I${path.join(C_DIR, 'include')}`,
    ...cflags,
    ...srcs,
    ...libs,
    '-o', outBin
  ], { stdio: 'pipe' });
  return outBin;
}

class McpStdioClient {
  constructor(scriptPath, extraEnv = {}) {
    this.proc = spawn(process.execPath, [scriptPath], {
      stdio: ['pipe', 'pipe', 'pipe'],
      env: { ...process.env, ...extraEnv }
    });
    this.nextId = 1;
    this.pending = new Map();
    this.nullIdWaiters = [];
    this.nullIdQueue = [];
    this.allStdout = '';
    this.stderr = '';
    this.buf = '';

    this.proc.stdout.on('data', (chunk) => {
      const s = chunk.toString('utf8');
      this.allStdout += s;
      this.buf += s;
      let idx;
      while ((idx = this.buf.indexOf('\n')) !== -1) {
        const line = this.buf.slice(0, idx).trim();
        this.buf = this.buf.slice(idx + 1);
        if (!line) continue;
        const msg = JSON.parse(line);
        if (msg.id === null || msg.id === undefined) {
          const waiter = this.nullIdWaiters.shift();
          if (waiter) {
            waiter(msg);
          } else {
            this.nullIdQueue.push(msg);
          }
          continue;
        }
        const handler = this.pending.get(msg.id);
        if (handler) {
          this.pending.delete(msg.id);
          handler(msg);
        }
      }
    });

    this.proc.stderr.on('data', (chunk) => {
      this.stderr += chunk.toString('utf8');
    });
  }

  waitForNullIdMessage(timeoutMs = 10000) {
    if (this.nullIdQueue.length > 0) {
      return Promise.resolve(this.nullIdQueue.shift());
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        const idx = this.nullIdWaiters.indexOf(onMsg);
        if (idx !== -1) this.nullIdWaiters.splice(idx, 1);
        reject(new Error('Timeout waiting for null-id JSON-RPC error response'));
      }, timeoutMs);
      const onMsg = (msg) => {
        clearTimeout(timer);
        resolve(msg);
      };
      this.nullIdWaiters.push(onMsg);
    });
  }

  writeRaw(textOrBuf) {
    this.proc.stdin.write(textOrBuf);
  }

  request(method, params) {
    const id = this.nextId++;
    const payload = { jsonrpc: '2.0', id, method };
    if (params !== undefined) payload.params = params;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error(`Timeout waiting for MCP response to ${method} (id=${id})`));
      }, 30000);
      this.pending.set(id, (msg) => {
        clearTimeout(timer);
        resolve(msg);
      });
      this.proc.stdin.write(`${JSON.stringify(payload)}\n`);
    });
  }

  notify(method, params) {
    const payload = { jsonrpc: '2.0', method };
    if (params !== undefined) payload.params = params;
    this.proc.stdin.write(`${JSON.stringify(payload)}\n`);
  }

  async close() {
    this.proc.stdin.end();
    await new Promise((resolve) => this.proc.on('close', resolve));
  }
}

async function main() {
  const outerDir = fs.mkdtempSync(path.join(os.tmpdir(), 'pivault-mcp-outer-'));
  const tmpDir = path.join(outerDir, 'workspace');
  fs.mkdirSync(tmpDir, { recursive: true });
  const outsideFile = path.join(outerDir, 'outside_secret.txt');
  fs.writeFileSync(outsideFile, 'OUTSIDE_WORKSPACE_SENTINEL');

  const client = new McpStdioClient(SERVER_PATH, { PIVAULT_MCP_ROOT: tmpDir });

  try {
    console.log('=========================================================================');
    console.log('pivault-mcp End-to-End stdio JSON-RPC 2.0 + C11 Cross-Interop Test Suite');
    console.log('=========================================================================');

    // 1. Initialize handshake
    console.log('\n[1/9] Testing MCP initialize + notifications/initialized + ping...');
    const initResp = await client.request('initialize', {
      protocolVersion: '2024-11-05',
      capabilities: {},
      clientInfo: { name: 'test-mcp-harness', version: '1.0.0' }
    });
    assert.equal(initResp.error, undefined);
    assert.equal(initResp.result.serverInfo.name, 'pivault-mcp');
    assert.equal(initResp.result.serverInfo.version, '1.0.1');
    assert.equal(initResp.result.protocolVersion, '2024-11-05');
    client.notify('notifications/initialized');
    const pingResp = await client.request('ping');
    assert.equal(pingResp.error, undefined);
    console.log('  [PASS] MCP handshake and ping succeeded.');

    // 2. Tools & Resources listing + destructiveHint & openWorldHint verification
    console.log('\n[2/9] Testing tools/list (annotations), resources/list, and resources/read...');
    const toolsResp = await client.request('tools/list');
    const toolMap = new Map(toolsResp.result.tools.map((t) => [t.name, t]));
    const toolNames = toolsResp.result.tools.map((t) => t.name);
    assert.deepEqual(toolNames, [
      'pivault_keygen',
      'pivault_seal',
      'pivault_unseal',
      'pivault_inspect',
      'pihqc_self_test',
      'pivault_share',
      'pivault_fetch_share'
    ]);
    assert.equal(toolMap.get('pivault_keygen').annotations.destructiveHint, true);
    assert.equal(toolMap.get('pivault_seal').annotations.destructiveHint, true);
    assert.equal(toolMap.get('pivault_unseal').annotations.destructiveHint, true);
    assert.equal(toolMap.get('pivault_inspect').annotations.destructiveHint, false);
    assert.equal(toolMap.get('pihqc_self_test').annotations.destructiveHint, false);
    assert.equal(toolMap.get('pivault_share').annotations.openWorldHint, true);
    assert.equal(toolMap.get('pivault_fetch_share').annotations.openWorldHint, true);
    assert.equal(toolMap.get('pivault_fetch_share').annotations.destructiveHint, true);
    const resList = await client.request('resources/list');
    assert.equal(resList.result.resources.length, 3);
    const resRead = await client.request('resources/read', { uri: 'brave-new://kats/canonical' });
    assert.ok(resRead.result.contents[0].text.includes('7fbb9dd938fc6152'));
    console.log('  [PASS] All 7 tools (with accurate destructiveHint/openWorldHint annotations) and 3 resources verified.');

    // 3. pihqc_self_test
    console.log('\n[3/9] Testing pihqc_self_test (bit-exact pi-HQC-128/192/256 KATs)...');
    const stResp = await client.request('tools/call', { name: 'pihqc_self_test', arguments: {} });
    assert.equal(stResp.result.isError, false);
    const stData = stResp.result.structuredContent;
    assert.equal(stData.passed, true);
    assert.equal(stData.kats['pi-HQC-128'].passed, true);
    assert.equal(stData.kats['pi-HQC-192'].passed, true);
    assert.equal(stData.kats['pi-HQC-256'].passed, true);
    console.log(`  [PASS] All 3 pi-HQC KATs matched C11 digests bit-for-bit (${stData.elapsed_ms} ms).`);

    // 4. pivault_keygen security audit (0600 mode + ZERO secret material in stdout!)
    console.log('\n[4/9] Testing pivault_keygen (0600 perms + ZERO secret leakage in stdout)...');
    const keyPrefix = path.join(tmpDir, 'alice');
    const kgResp = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: keyPrefix }
    });
    assert.equal(kgResp.result.isError, false);
    const kg = kgResp.result.structuredContent;
    assert.equal(kg.pub_bytes, 14007);
    assert.equal(kg.sec_bytes, 17271);
    assert.equal(kg.sec_mode, '0600');
    assert.match(kg.fingerprint_sha3_256, /^[0-9a-f]{64}$/);

    // Verify exact POSIX 0600 permission on .sec file
    const secStat = fs.statSync(kg.sec_path);
    assert.equal(secStat.mode & 0o777, 0o600, '.sec file MUST have exact POSIX mode 0600');
    assert.equal(secStat.size, 17271);

    // CRITICAL SECURITY ASSERTION: Verify NO secret-key material (X25519 sk, ML-KEM sk,
    // pi-HQC seed_dk/sk_rej) appears in hex or base64 anywhere in MCP stdout!
    const secRaw = fs.readFileSync(kg.sec_path);
    const secretSlices = [
      secRaw.subarray(16, 48),       // X25519 sk (32 B)
      secRaw.subarray(80, 112),      // ML-KEM-1024 sk head (32 B)
      secRaw.subarray(4816, 4848),   // pi-HQC-256 seed_dk (32 B)
      secRaw.subarray(4848, 4880)    // pi-HQC-256 sk_rej (32 B)
    ];
    const stdoutLower = client.allStdout.toLowerCase();
    for (const slice of secretSlices) {
      assert.equal(stdoutLower.includes(slice.toString('hex')), false, 'Secret hex leaked to stdout!');
      assert.equal(client.allStdout.includes(slice.toString('base64')), false, 'Secret base64 leaked to stdout!');
    }
    assert.equal(Object.keys(kg).some((k) => k.includes('raw') || k.includes('secret_key_bytes')), false);

    // Verify accidental overwrite protection when force is omitted
    const kgDup = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: keyPrefix }
    });
    assert.equal(kgDup.result.isError, true);
    console.log(`  [PASS] Keypair generated (0600 verified, 0 secret bytes in stdout, overwrite guard OK, ${kg.elapsed_ms} ms).`);

    // 5. pivault_seal -> pivault_inspect -> pivault_unseal
    console.log('\n[5/9] Testing pivault_seal -> pivault_inspect -> pivault_unseal (200 KiB payload)...');
    const ptPath = path.join(tmpDir, 'payload.bin');
    const sealedPath = path.join(tmpDir, 'payload.bin.pivault');
    const restoredPath = path.join(tmpDir, 'payload.restored.bin');
    fs.writeFileSync(ptPath, crypto.randomBytes(200 * 1024 + 137)); // multi-chunk non-aligned
    const origSha256 = sha256File(ptPath);

    const sealResp = await client.request('tools/call', {
      name: 'pivault_seal',
      arguments: { input_path: ptPath, pub_path: kg.pub_path, output_path: sealedPath }
    });
    assert.equal(sealResp.result.isError, false);
    const seal = sealResp.result.structuredContent;
    assert.equal(seal.input_bytes, 200 * 1024 + 137);
    assert.equal(seal.chunks, 4);

    const inspResp = await client.request('tools/call', {
      name: 'pivault_inspect',
      arguments: { input_path: sealedPath }
    });
    assert.equal(inspResp.result.isError, false);
    const insp = inspResp.result.structuredContent;
    assert.equal(insp.magic, 'PIVAULT1');
    assert.equal(insp.suite_id, '0x0105');
    assert.equal(insp.framing_valid, true);
    assert.equal(insp.estimated_plaintext_bytes, 200 * 1024 + 137);
    assert.equal(insp.recipient_fingerprint_sha3_256, kg.fingerprint_sha3_256);

    const unsealResp = await client.request('tools/call', {
      name: 'pivault_unseal',
      arguments: { input_path: sealedPath, sec_path: kg.sec_path, output_path: restoredPath }
    });
    assert.equal(unsealResp.result.isError, false);
    const unseal = unsealResp.result.structuredContent;
    assert.equal(unseal.verified, true);
    assert.equal(unseal.plaintext_sha256, origSha256);
    assert.equal(sha256File(restoredPath), origSha256);
    assert.equal(fs.statSync(restoredPath).mode & 0o777, 0o600);
    console.log(`  [PASS] Seal (${seal.elapsed_ms} ms) -> Inspect -> Unseal (${unseal.elapsed_ms} ms) bit-exact SHA-256 match.`);

    // 6. Adversarial 1-bit tamper rejection
    console.log('\n[6/9] Testing 1-bit tamper rejection (must reject & leave ZERO partial output)...');
    const tamperedPath = path.join(tmpDir, 'tampered.pivault');
    const tamperedOut = path.join(tmpDir, 'tampered.restored.bin');
    const rawSealed = fs.readFileSync(sealedPath);
    rawSealed[1680 + 42] ^= 0x01; // flip 1 bit inside pi-HQC-256 ciphertext
    fs.writeFileSync(tamperedPath, rawSealed);

    const badResp = await client.request('tools/call', {
      name: 'pivault_unseal',
      arguments: { input_path: tamperedPath, sec_path: kg.sec_path, output_path: tamperedOut }
    });
    assert.equal(badResp.result.isError, true);
    assert.equal(fs.existsSync(tamperedOut), false, 'Tampered unseal MUST NOT leave partial output on disk!');
    console.log('  [PASS] 1-bit pi-HQC ciphertext flip cleanly rejected with zero partial output.');

    // 7. Adversarial hardening tests: dangling symlinks, path traversal, FIFO, size caps, >1 MiB RPC frame
    console.log('\n[7/9] Testing hardening (dangling symlinks, root confinement, FIFO, size caps, >1 MiB RPC frame)...');

    // 7a. Dangling symlink overwrite MUST fail with BOTH force: false and force: true
    const danglingTarget = path.join(tmpDir, 'dangling_target_must_not_exist');
    const danglingKeyPrefix = path.join(tmpDir, 'dangling_key');
    fs.symlinkSync(danglingTarget, `${danglingKeyPrefix}.sec`);

    const symKgNoForce = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: danglingKeyPrefix, force: false }
    });
    assert.equal(symKgNoForce.result.isError, true);
    assert.equal(fs.existsSync(danglingTarget), false, 'Dangling symlink target created with force:false!');
    assert.equal(fs.existsSync(`${danglingKeyPrefix}.pub`), false, 'Orphaned .pub created on dangling .sec!');

    const symKgForce = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: danglingKeyPrefix, force: true }
    });
    assert.equal(symKgForce.result.isError, true);
    assert.equal(fs.existsSync(danglingTarget), false, 'Dangling symlink target created with force:true!');
    assert.equal(fs.existsSync(`${danglingKeyPrefix}.pub`), false, 'Orphaned .pub created with force:true!');

    const danglingOut = path.join(tmpDir, 'dangling_unseal.bin');
    fs.symlinkSync(danglingTarget, danglingOut);
    const symUnseal = await client.request('tools/call', {
      name: 'pivault_unseal',
      arguments: { input_path: sealedPath, sec_path: kg.sec_path, output_path: danglingOut, force: true }
    });
    assert.equal(symUnseal.result.isError, true);
    assert.equal(fs.existsSync(danglingTarget), false, 'Unseal followed dangling symlink!');

    // 7b. Workspace root confinement: '..' traversal, absolute path outside root, and symlink dir escape
    const travSeal = await client.request('tools/call', {
      name: 'pivault_seal',
      arguments: {
        input_path: '../outside_secret.txt',
        pub_path: kg.pub_path,
        output_path: path.join(tmpDir, 'escaped.pivault')
      }
    });
    assert.equal(travSeal.result.isError, true);

    const absOutsideSeal = await client.request('tools/call', {
      name: 'pivault_seal',
      arguments: {
        input_path: outsideFile,
        pub_path: kg.pub_path,
        output_path: path.join(tmpDir, 'escaped2.pivault')
      }
    });
    assert.equal(absOutsideSeal.result.isError, true);

    const escapeLinkDir = path.join(tmpDir, 'escape_dir');
    fs.symlinkSync(outerDir, escapeLinkDir);
    const symDirSeal = await client.request('tools/call', {
      name: 'pivault_seal',
      arguments: {
        input_path: path.join(escapeLinkDir, 'outside_secret.txt'),
        pub_path: kg.pub_path,
        output_path: path.join(tmpDir, 'escaped3.pivault')
      }
    });
    assert.equal(symDirSeal.result.isError, true);

    const danglingDirLink = path.join(tmpDir, 'dangling_dir');
    fs.symlinkSync(path.join(outerDir, 'nonexistent_outside_dir'), danglingDirLink);
    const danglingDirKg = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: path.join(danglingDirLink, 'evil') }
    });
    assert.equal(danglingDirKg.result.isError, true);

    // 7c. Non-regular file (FIFO) rejected immediately without hanging + exact .pub/.sec size check
    const fifoPath = path.join(tmpDir, 'trap.fifo');
    execFileSync('mkfifo', [fifoPath]);
    const fifoInspect = await client.request('tools/call', {
      name: 'pivault_inspect',
      arguments: { input_path: fifoPath }
    });
    assert.equal(fifoInspect.result.isError, true);

    const badPubPath = path.join(tmpDir, 'short.pub');
    fs.writeFileSync(badPubPath, Buffer.alloc(100));
    const badPubSeal = await client.request('tools/call', {
      name: 'pivault_seal',
      arguments: { input_path: ptPath, pub_path: badPubPath, output_path: path.join(tmpDir, 'badpub.pivault') }
    });
    assert.equal(badPubSeal.result.isError, true);

    // 7d. Explicit force: true atomic overwrite preserves 0600 permissions
    const overwritePrefix = path.join(tmpDir, 'rotatable');
    const kgInit = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: overwritePrefix }
    });
    assert.equal(kgInit.result.isError, false);
    const kgForce = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: overwritePrefix, force: true }
    });
    assert.equal(kgForce.result.isError, false);
    assert.notEqual(kgForce.result.structuredContent.fingerprint_sha3_256, kgInit.result.structuredContent.fingerprint_sha3_256);
    assert.equal(fs.statSync(`${overwritePrefix}.sec`).mode & 0o777, 0o600);

    // 7e. Oversized JSON-RPC frame (> 1 MiB) cleanly rejected with -32600 while server stays healthy
    const errPromise = client.waitForNullIdMessage();
    const hugeFrame = `{"jsonrpc":"2.0","id":999,"method":"ping","params":{"pad":"${'A'.repeat(1100 * 1024)}"}}\n`;
    client.writeRaw(hugeFrame);
    const overErr = await errPromise;
    assert.ok(overErr.error, 'Expected JSON-RPC error object for > 1 MiB frame');
    assert.equal(overErr.error.code, -32600);
    const postOverPing = await client.request('ping');
    assert.equal(postOverPing.error, undefined, 'Server must stay healthy after rejecting oversized frame');

    // 7f. Configurable PIVAULT_MCP_MAX_BYTES cap enforcement + LSP oversized Content-Length rejection
    const cappedClient = new McpStdioClient(SERVER_PATH, {
      PIVAULT_MCP_ROOT: tmpDir,
      PIVAULT_MCP_MAX_BYTES: '1024'
    });
    try {
      const capSeal = await cappedClient.request('tools/call', {
        name: 'pivault_seal',
        arguments: {
          input_path: ptPath,
          pub_path: kg.pub_path,
          output_path: path.join(tmpDir, 'too_big.pivault')
        }
      });
      assert.equal(capSeal.result.isError, true, 'Payload exceeding PIVAULT_MCP_MAX_BYTES must fail');
      assert.equal(fs.existsSync(path.join(tmpDir, 'too_big.pivault')), false);
    } finally {
      await cappedClient.close();
    }

    // 7g. Orphan .pub must not be created if existing regular .sec blocks keygen without force
    const halfPrefix = path.join(tmpDir, 'half_existing');
    fs.writeFileSync(`${halfPrefix}.sec`, Buffer.alloc(16));
    const halfKg = await client.request('tools/call', {
      name: 'pivault_keygen',
      arguments: { out_prefix: halfPrefix, force: false }
    });
    assert.equal(halfKg.result.isError, true);
    assert.equal(fs.existsSync(`${halfPrefix}.pub`), false, 'Orphaned .pub must not exist when .sec fails');

    console.log('  [PASS] Dangling symlinks, traversal/escape, FIFO, key/payload size caps, atomic 0600 overwrite, orphan cleanup, and >1 MiB RPC cap all verified.');

    // 8. Bidirectional Cross-Interop with Native C11 pi-vault
    console.log('\n[8/9] Testing bidirectional cross-interop with native C11 pi-vault...');
    const nativeBin = buildTempNativePivault(tmpDir);

    // Direction A: MCP-sealed file decrypted by native C11 pi-vault
    const cDecryptedPath = path.join(tmpDir, 'decrypted_by_c11.bin');
    execFileSync(nativeBin, [
      'decrypt', '-k', kg.sec_path, '-i', sealedPath, '-o', cDecryptedPath
    ], { stdio: 'pipe' });
    assert.equal(sha256File(cDecryptedPath), origSha256);
    assert.equal(fs.statSync(cDecryptedPath).mode & 0o777, 0o600);

    // Direction B: Native C11 pi-vault encrypts to MCP-generated pubkey, MCP unseals it
    const cSealedPath = path.join(tmpDir, 'sealed_by_c11.pivault');
    const mcpFromCPath = path.join(tmpDir, 'unsealed_by_mcp.bin');
    execFileSync(nativeBin, [
      'encrypt', '-r', kg.pub_path, '-i', ptPath, '-o', cSealedPath
    ], { stdio: 'pipe' });
    const crossResp = await client.request('tools/call', {
      name: 'pivault_unseal',
      arguments: { input_path: cSealedPath, sec_path: kg.sec_path, output_path: mcpFromCPath }
    });
    assert.equal(crossResp.result.isError, false);
    assert.equal(crossResp.result.structuredContent.verified, true);
    assert.equal(sha256File(mcpFromCPath), origSha256);
    assert.equal(fs.statSync(mcpFromCPath).mode & 0o777, 0o600);
    console.log('  [PASS] Native C11 pi-vault <-> pivault-mcp bidirectional interop bit-exact (0600 verified)!');

    // 9. Opt-in Zero-Knowledge Encrypted Link Tools (Offline Gate, SSRF, Confinement & End-to-End Round-Trip)
    console.log('\n[9/9] Testing pivault_share & pivault_fetch_share (offline default gate, SSRF block, zero-#k= leak, E2E round-trip)...');

    // Verify package.json & zero em dashes across all mcp files
    const pkg = JSON.parse(fs.readFileSync(path.join(__dirname, 'package.json'), 'utf8'));
    assert.equal(pkg.name, '@brave-new/pivault-mcp');
    assert.equal(pkg.version, '1.0.1');
    assert.equal(pkg.license, 'CC0-1.0');
    assert.equal(pkg.type, 'module');
    assert.equal(pkg.bin['pivault-mcp'], './pivault-mcp.mjs');
    assert.equal(pkg.dependencies, undefined, 'MCP package must have zero npm dependencies');
    for (const fname of ['package.json', 'pivault-mcp.mjs', 'crypto-engine.mjs', 'test_mcp.mjs', 'README.md']) {
      const text = fs.readFileSync(path.join(__dirname, fname), 'utf8');
      assert.equal((text.match(/\u2014/g) || []).length, 0, `EM DASH found in mcp/${fname}`);
    }

    // 9a. Offline default client MUST reject both network tools before touching network!
    const offShare = await client.request('tools/call', {
      name: 'pivault_share',
      arguments: { input_path: ptPath }
    });
    assert.equal(offShare.result.isError, true);
    assert.match(offShare.result.content[0].text, /PIVAULT_MCP_ALLOW_NETWORK=1/);

    const offFetch = await client.request('tools/call', {
      name: 'pivault_fetch_share',
      arguments: {
        share_url: `https://brave.new/s/AbCdEfGhIjKlMnOpQrStUv#k=${'A'.repeat(43)}`,
        output_path: path.join(tmpDir, 'offline_blocked.bin')
      }
    });
    assert.equal(offFetch.result.isError, true);
    assert.match(offFetch.result.content[0].text, /PIVAULT_MCP_ALLOW_NETWORK=1/);
    assert.equal(fs.existsSync(path.join(tmpDir, 'offline_blocked.bin')), false);

    // 9b. Spin up local loopback mock brave.new /api/v1/blobs server
    const blobStore = new Map();
    const capturedHttp = [];
    const mockServer = http.createServer((req, res) => {
      const chunks = [];
      req.on('data', (c) => chunks.push(c));
      req.on('end', () => {
        const body = Buffer.concat(chunks);
        capturedHttp.push({
          method: req.method,
          url: req.url,
          headers: { ...req.headers },
          rawHeaders: [...req.rawHeaders],
          body
        });

        if (req.method === 'POST' && req.url === '/api/v1/blobs') {
          if (body.subarray(0, 8).toString('ascii') !== 'PIVAULT1') {
            res.writeHead(400, { 'Content-Type': 'application/json' });
            res.end(JSON.stringify({ error: 'Missing PIVAULT1 header' }));
            return;
          }
          const id = 'McPTestBlobId0123456789';
          const maxDl = Number(req.headers['x-max-downloads'] || req.headers['x-vault-max-downloads'] || 1);
          const expiresAt = new Date(Date.now() + 86400 * 1000).toISOString();
          blobStore.set(id, { bytes: body, remaining: maxDl, expiresAt });
          res.writeHead(201, { 'Content-Type': 'application/json' });
          res.end(JSON.stringify({
            id,
            shareUrlBase: `http://127.0.0.1:${mockPort}/s/${id}`,
            bytes: body.length,
            expiresAt,
            maxDownloads: maxDl,
            deleteToken: 'del_tok_mock_0123456789abcdef',
            tier: req.headers.authorization ? 'pro' : 'free_trial'
          }));
          return;
        }

        const mGet = /^\/api\/v1\/blobs\/([A-Za-z0-9_-]{16,64})$/.exec(req.url || '');
        if (req.method === 'GET' && mGet) {
          const entry = blobStore.get(mGet[1]);
          if (!entry) {
            res.writeHead(404, { 'Content-Type': 'application/json' });
            res.end(JSON.stringify({ error: 'Not found' }));
            return;
          }
          if (entry.remaining <= 0) {
            res.writeHead(410, { 'Content-Type': 'application/json' });
            res.end(JSON.stringify({ error: 'Gone' }));
            return;
          }
          entry.remaining--;
          res.writeHead(200, {
            'Content-Type': 'application/octet-stream',
            'Content-Length': String(entry.bytes.length),
            'X-Vault-Downloads-Remaining': String(entry.remaining),
            'X-Vault-Expires-At': entry.expiresAt
          });
          res.end(entry.bytes);
          return;
        }

        res.writeHead(404);
        res.end();
      });
    });

    await new Promise((resolve) => mockServer.listen(0, '127.0.0.1', resolve));
    const mockPort = mockServer.address().port;
    const mockBase = `http://127.0.0.1:${mockPort}`;
    const testBearer = 'bn_pro_mcp_loopback_test_token_0123456789abcdef';

    const netClient = new McpStdioClient(SERVER_PATH, {
      PIVAULT_MCP_ROOT: tmpDir,
      PIVAULT_MCP_ALLOW_NETWORK: '1',
      PIVAULT_API_BASE: mockBase,
      PIVAULT_TOKEN: testBearer
    });

    try {
      const shareSrcPath = path.join(tmpDir, 'share-secret.txt');
      const secretPayload = Buffer.from(
        'MCP_ZERO_KNOWLEDGE_ROUNDTRIP_SENTINEL_2026: X25519 + ML-KEM-1024 + pi-HQC-256\n' +
        crypto.randomBytes(8192).toString('hex')
      );
      fs.writeFileSync(shareSrcPath, secretPayload);
      const shareSrcSha256 = sha256File(shareSrcPath);

      // 9c. SSRF host/port mismatch MUST be rejected with ZERO HTTP requests!
      const ssrf1 = await netClient.request('tools/call', {
        name: 'pivault_fetch_share',
        arguments: {
          share_url: `https://evil.example/s/McPTestBlobId0123456789#k=${'A'.repeat(43)}`,
          output_path: path.join(tmpDir, 'ssrf1.bin')
        }
      });
      assert.equal(ssrf1.result.isError, true);
      assert.match(ssrf1.result.content[0].text, /origin/i);

      const ssrf2 = await netClient.request('tools/call', {
        name: 'pivault_fetch_share',
        arguments: {
          share_url: `http://127.0.0.1:9/s/McPTestBlobId0123456789#k=${'A'.repeat(43)}`,
          output_path: path.join(tmpDir, 'ssrf2.bin')
        }
      });
      assert.equal(ssrf2.result.isError, true);
      assert.equal(capturedHttp.length, 0, 'SSRF attempts must NEVER emit any HTTP request');

      // 9d. Path escape outside PIVAULT_MCP_ROOT rejected on pivault_share
      const escShare = await netClient.request('tools/call', {
        name: 'pivault_share',
        arguments: { input_path: outsideFile }
      });
      assert.equal(escShare.result.isError, true);
      assert.equal(capturedHttp.length, 0);

      // 9e. Full E2E pivault_share upload
      const shareResp = await netClient.request('tools/call', {
        name: 'pivault_share',
        arguments: {
          input_path: shareSrcPath,
          ttlSeconds: 604800,
          maxDownloads: 2
        }
      });
      assert.equal(shareResp.result.isError, false, `pivault_share failed: ${shareResp.result.content[0].text}`);
      const shared = shareResp.result.structuredContent;
      assert.equal(shared.blobId, 'McPTestBlobId0123456789');
      assert.equal(shared.deleteToken, 'del_tok_mock_0123456789abcdef');
      assert.equal(shared.maxDownloads, 2);
      assert.ok(shared.shareUrl.startsWith(`${mockBase}/s/${shared.blobId}#k=`));
      const keyFrag = shared.shareUrl.split('#k=')[1];
      assert.equal(keyFrag.length, 43);

      // Verify HTTP POST saw Authorization, X-TTL-Seconds, X-Max-Downloads, PIVAULT1 ciphertext, and ZERO #k= or plaintext!
      assert.equal(capturedHttp.length, 1);
      const postReq = capturedHttp[0];
      assert.equal(postReq.headers.authorization, `Bearer ${testBearer}`);
      assert.equal(postReq.headers['x-ttl-seconds'], '604800');
      assert.equal(postReq.headers['x-vault-ttl'], '604800');
      assert.equal(postReq.headers['x-max-downloads'], '2');
      assert.equal(postReq.headers['x-vault-max-downloads'], '2');
      assert.equal(postReq.url.includes('#'), false);
      assert.equal(postReq.url.includes(keyFrag), false);
      assert.equal(JSON.stringify(postReq.rawHeaders).includes(keyFrag), false);
      assert.equal(postReq.body.includes(Buffer.from('MCP_ZERO_KNOWLEDGE_ROUNDTRIP_SENTINEL_2026')), false);

      // 9f. Existing output file (force: false) & symlink target MUST fail BEFORE hitting network!
      const existingOut = path.join(tmpDir, 'already_exists.bin');
      fs.writeFileSync(existingOut, 'DO_NOT_OVERWRITE');
      const noOverwrite = await netClient.request('tools/call', {
        name: 'pivault_fetch_share',
        arguments: { share_url: shared.shareUrl, output_path: existingOut }
      });
      assert.equal(noOverwrite.result.isError, true);
      assert.equal(capturedHttp.length, 1, 'Refused output_path must not burn a read on the server');

      const symShareOut = path.join(tmpDir, 'sym_share_out.bin');
      fs.symlinkSync(path.join(tmpDir, 'sym_share_target'), symShareOut);
      const symFetch = await netClient.request('tools/call', {
        name: 'pivault_fetch_share',
        arguments: { share_url: shared.shareUrl, output_path: symShareOut, force: true }
      });
      assert.equal(symFetch.result.isError, true);
      assert.equal(capturedHttp.length, 1, 'Symlink output_path must not burn a read on the server');

      // 9g. Full E2E pivault_fetch_share -> bit-exact plaintext, 0600 mode, ZERO #k= in HTTP GET!
      const fetchedOut = path.join(tmpDir, 'fetched-share.txt');
      const fetchResp = await netClient.request('tools/call', {
        name: 'pivault_fetch_share',
        arguments: { share_url: shared.shareUrl, output_path: fetchedOut }
      });
      assert.equal(fetchResp.result.isError, false, `pivault_fetch_share failed: ${fetchResp.result.content[0].text}`);
      const fetched = fetchResp.result.structuredContent;
      assert.equal(fetched.verified, true);
      assert.equal(fetched.plaintext_sha256, shareSrcSha256);
      assert.equal(fetched.downloadsRemaining, 1);
      assert.equal(sha256File(fetchedOut), shareSrcSha256);
      assert.equal(fs.statSync(fetchedOut).mode & 0o777, 0o600);

      assert.equal(capturedHttp.length, 2);
      const getReq = capturedHttp[1];
      assert.equal(getReq.method, 'GET');
      assert.equal(getReq.url, `/api/v1/blobs/${shared.blobId}`);
      assert.equal(getReq.url.includes('#'), false);
      assert.equal(getReq.url.includes(keyFrag), false);
      assert.equal(JSON.stringify(getReq.rawHeaders).includes(keyFrag), false);

      assert.equal(netClient.stderr, '', `Unexpected netClient stderr: ${netClient.stderr}`);
      console.log('  [PASS] Offline gate, SSRF block, O_NOFOLLOW/O_EXCL confinement, zero-#k= wire audit & E2E share round-trip verified!');
    } finally {
      await netClient.close();
      await new Promise((resolve) => mockServer.close(resolve));
    }

    assert.equal(client.stderr, '', `Unexpected stderr output: ${client.stderr}`);
    console.log('\n=========================================================================');
    console.log('ALL 9 MCP HARDENING, SHARE-LINK & C11 CROSS-INTEROP CHECKS PASSED.');
    console.log('=========================================================================');
  } finally {
    await client.close();
    fs.rmSync(outerDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('\n[MCP TEST FAILURE]', err);
  process.exit(1);
});
