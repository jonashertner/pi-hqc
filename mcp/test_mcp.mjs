#!/usr/bin/env node
/**
 * End-to-End Automated Test Suite for pivault-mcp (Real stdio JSON-RPC 2.0)
 *
 * Verifies:
 *   1. MCP handshake: initialize + notifications/initialized + ping
 *   2. Discovery: tools/list (all 5 tools) + resources/list + resources/read
 *   3. pihqc_self_test: exact bit-for-bit pi-HQC-128/192/256 KAT verification
 *   4. pivault_keygen: writes mode 0600 .sec + 0644 .pub, refuses accidental overwrite,
 *      AND asserts ZERO secret-key material appears anywhere in MCP stdout!
 *   5. pivault_seal + pivault_inspect + pivault_unseal: bit-exact SHA-256 match
 *   6. Adversarial 1-bit tamper rejection: returns isError=true AND leaves ZERO partial file on disk
 *   7. Live cross-interop with native C11 pi-vault:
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
  constructor(scriptPath) {
    this.proc = spawn(process.execPath, [scriptPath], {
      stdio: ['pipe', 'pipe', 'pipe']
    });
    this.nextId = 1;
    this.pending = new Map();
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
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'pivault-mcp-test-'));
  const client = new McpStdioClient(SERVER_PATH);

  try {
    console.log('=========================================================================');
    console.log('pivault-mcp End-to-End stdio JSON-RPC 2.0 + C11 Cross-Interop Test Suite');
    console.log('=========================================================================');

    // 1. Initialize handshake
    console.log('\n[1/7] Testing MCP initialize + notifications/initialized + ping...');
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

    // 2. Tools & Resources listing
    console.log('\n[2/7] Testing tools/list and resources/list + resources/read...');
    const toolsResp = await client.request('tools/list');
    const toolNames = toolsResp.result.tools.map((t) => t.name);
    assert.deepEqual(toolNames, [
      'pivault_keygen',
      'pivault_seal',
      'pivault_unseal',
      'pivault_inspect',
      'pihqc_self_test'
    ]);
    const resList = await client.request('resources/list');
    assert.equal(resList.result.resources.length, 3);
    const resRead = await client.request('resources/read', { uri: 'brave-new://kats/canonical' });
    assert.ok(resRead.result.contents[0].text.includes('7fbb9dd938fc6152'));
    console.log('  [PASS] All 5 tools and 3 resources advertised and readable.');

    // 3. pihqc_self_test
    console.log('\n[3/7] Testing pihqc_self_test (bit-exact pi-HQC-128/192/256 KATs)...');
    const stResp = await client.request('tools/call', { name: 'pihqc_self_test', arguments: {} });
    assert.equal(stResp.result.isError, false);
    const stData = stResp.result.structuredContent;
    assert.equal(stData.passed, true);
    assert.equal(stData.kats['pi-HQC-128'].passed, true);
    assert.equal(stData.kats['pi-HQC-192'].passed, true);
    assert.equal(stData.kats['pi-HQC-256'].passed, true);
    console.log(`  [PASS] All 3 pi-HQC KATs matched C11 digests bit-for-bit (${stData.elapsed_ms} ms).`);

    // 4. pivault_keygen security audit (0600 mode + ZERO secret material in stdout!)
    console.log('\n[4/7] Testing pivault_keygen (0600 perms + ZERO secret leakage in stdout)...');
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
    console.log('\n[5/7] Testing pivault_seal -> pivault_inspect -> pivault_unseal (200 KiB payload)...');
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
    console.log('\n[6/7] Testing 1-bit tamper rejection (must reject & leave ZERO partial output)...');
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

    // 7. Bidirectional Cross-Interop with Native C11 pi-vault
    console.log('\n[7/7] Testing bidirectional cross-interop with native C11 pi-vault...');
    const nativeBin = buildTempNativePivault(tmpDir);

    // Direction A: MCP-sealed file decrypted by native C11 pi-vault
    const cDecryptedPath = path.join(tmpDir, 'decrypted_by_c11.bin');
    execFileSync(nativeBin, [
      'decrypt', '-k', kg.sec_path, '-i', sealedPath, '-o', cDecryptedPath
    ], { stdio: 'pipe' });
    assert.equal(sha256File(cDecryptedPath), origSha256);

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
    console.log('  [PASS] Native C11 pi-vault <-> pivault-mcp bidirectional interop bit-exact!');

    assert.equal(client.stderr, '', `Unexpected stderr output: ${client.stderr}`);
    console.log('\n=========================================================================');
    console.log('ALL 7 MCP & C11 CROSS-INTEROP CHECKS PASSED WITH ZERO FAILURES.');
    console.log('=========================================================================');
  } finally {
    await client.close();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('\n[MCP TEST FAILURE]', err);
  process.exit(1);
});
