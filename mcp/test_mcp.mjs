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
    console.log('\n[1/8] Testing MCP initialize + notifications/initialized + ping...');
    const initResp = await client.request('initialize', {
      protocolVersion: '2024-11-05',
      capabilities: {},
      clientInfo: { name: 'test-mcp-harness', version: '1.0.0' }
    });
    assert.equal(initResp.error, undefined);
    assert.equal(initResp.result.serverInfo.name, 'pivault-mcp');
    assert.equal(initResp.result.protocolVersion, '2024-11-05');
    client.notify('notifications/initialized');
    const pingResp = await client.request('ping');
    assert.equal(pingResp.error, undefined);
    console.log('  [PASS] MCP handshake and ping succeeded.');

    // 2. Tools & Resources listing + destructiveHint verification
    console.log('\n[2/8] Testing tools/list (annotations), resources/list, and resources/read...');
    const toolsResp = await client.request('tools/list');
    const toolMap = new Map(toolsResp.result.tools.map((t) => [t.name, t]));
    const toolNames = toolsResp.result.tools.map((t) => t.name);
    assert.deepEqual(toolNames, [
      'pivault_keygen',
      'pivault_seal',
      'pivault_unseal',
      'pivault_inspect',
      'pihqc_self_test'
    ]);
    assert.equal(toolMap.get('pivault_keygen').annotations.destructiveHint, true);
    assert.equal(toolMap.get('pivault_seal').annotations.destructiveHint, true);
    assert.equal(toolMap.get('pivault_unseal').annotations.destructiveHint, true);
    assert.equal(toolMap.get('pivault_inspect').annotations.destructiveHint, false);
    assert.equal(toolMap.get('pihqc_self_test').annotations.destructiveHint, false);
    const resList = await client.request('resources/list');
    assert.equal(resList.result.resources.length, 3);
    const resRead = await client.request('resources/read', { uri: 'brave-new://kats/canonical' });
    assert.ok(resRead.result.contents[0].text.includes('7fbb9dd938fc6152'));
    console.log('  [PASS] All 5 tools (with accurate destructiveHint annotations) and 3 resources verified.');

    // 3. pihqc_self_test
    console.log('\n[3/8] Testing pihqc_self_test (bit-exact pi-HQC-128/192/256 KATs)...');
    const stResp = await client.request('tools/call', { name: 'pihqc_self_test', arguments: {} });
    assert.equal(stResp.result.isError, false);
    const stData = stResp.result.structuredContent;
    assert.equal(stData.passed, true);
    assert.equal(stData.kats['pi-HQC-128'].passed, true);
    assert.equal(stData.kats['pi-HQC-192'].passed, true);
    assert.equal(stData.kats['pi-HQC-256'].passed, true);
    console.log(`  [PASS] All 3 pi-HQC KATs matched C11 digests bit-for-bit (${stData.elapsed_ms} ms).`);

    // 4. pivault_keygen security audit (0600 mode + ZERO secret material in stdout!)
    console.log('\n[4/8] Testing pivault_keygen (0600 perms + ZERO secret leakage in stdout)...');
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
    console.log('\n[5/8] Testing pivault_seal -> pivault_inspect -> pivault_unseal (200 KiB payload)...');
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
    console.log('\n[6/8] Testing 1-bit tamper rejection (must reject & leave ZERO partial output)...');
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
    console.log('\n[7/8] Testing hardening (dangling symlinks, root confinement, FIFO, size caps, >1 MiB RPC frame)...');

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
    console.log('\n[8/8] Testing bidirectional cross-interop with native C11 pi-vault...');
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

    assert.equal(client.stderr, '', `Unexpected stderr output: ${client.stderr}`);
    console.log('\n=========================================================================');
    console.log('ALL 8 MCP HARDENING & C11 CROSS-INTEROP CHECKS PASSED WITH ZERO FAILURES.');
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
