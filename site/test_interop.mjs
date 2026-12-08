#!/usr/bin/env node
/**
 * brave.new Live Cryptographic Cross-Interop & Performance Verification Suite
 *
 * Verifies:
 *   1. FIPS 202 Keccak (SHA3-256, SHA3-512, SHAKE128, SHAKE256) official KATs
 *   2. RFC 7748 X25519 official test vectors
 *   3. Exact bit-for-bit pi-HQC-128 / 192 / 256 KAT match against native C11 test_pihqc
 *   4. Bidirectional .pivault wire interop with native C11 pi-vault (OpenSSL 4.1.0 + libpihqc.a)
 *      - C11 keygen -> JS encrypt -> C11 decrypt (0 B, 1 B, 65536 B, 65537 B, 1 MiB)
 *      - JS keygen -> C11 encrypt -> JS decrypt (0 B, 1 B, 65536 B, 65537 B, 1 MiB)
 *      - Both WebCrypto AES-256-GCM and Pure-JS AES-256-GCM offline fallback
 *      - Bidirectional inspect verification
 *   5. Adversarial tamper rejection (8 distinct mutation classes)
 *   6. Live Node.js KeyGen / Encaps / Decaps / 1 MiB Encrypt+Decrypt timings
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { performance } from 'node:perf_hooks';

import {
  asciiBytes,
  bytesToHex,
  hexToBytes,
  createShake256,
  shake128,
  shake256,
  sha3_256,
  sha3_512,
  PIHQC_PARAMS,
  pihqcKeyGen,
  pihqcKeyGenDerand,
  pihqcEncaps,
  pihqcEncapsDerand,
  pihqcDecaps,
  x25519ScalarMult,
  mlkem1024KeyGen,
  mlkem1024Encaps,
  mlkem1024Decaps,
  mlkem1024ValidateEk,
  mlkem1024ValidateDk,
  pivaultKeyGen,
  pivaultKeyGenFromSeed,
  pivaultParsePub,
  pivaultParseSec,
  pivaultInspect,
  pivaultEncrypt,
  pivaultDecrypt,
  packTar,
  unpackTar,
  formatSeedPaperKey,
  parseSeedPaperKey,
  formatPaperKeyRows,
  parsePaperKeyText,
  isPassphraseWrappedSec,
  wrapSecWithPassphrase,
  unwrapSecWithPassphrase
} from './crypto-engine.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PIVAULT_CANDIDATES = [
  process.env.PIVAULT_BIN,
  path.resolve(__dirname, '../c/pi-vault'),
  path.resolve(__dirname, '../pi-hqc/c/pi-vault')
].filter(Boolean);
const PIVAULT_BIN = PIVAULT_CANDIDATES.find((p) => fs.existsSync(p)) || PIVAULT_CANDIDATES[0];

function sha256Hex(bytes) {
  return crypto.createHash('sha256').update(bytes).digest('hex');
}

function median(arr) {
  const s = [...arr].sort((a, b) => a - b);
  const m = s.length >>> 1;
  return (s.length & 1) ? s[m] : 0.5 * (s[m - 1] + s[m]);
}

async function runTests() {
  console.log('=========================================================================');
  console.log('brave.new Zero-Server ES2022 Crypto Engine: Cross-Interop Verification');
  console.log('=========================================================================');

  // -------------------------------------------------------------------------
  // [1/6] FIPS 202 Keccak KATs
  // -------------------------------------------------------------------------
  console.log('\n[1/8] Verifying FIPS 202 Keccak (SHA3-256, SHA3-512, SHAKE128, SHAKE256)...');
  assert.equal(
    bytesToHex(sha3_256(new Uint8Array(0))),
    'a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a'
  );
  assert.equal(
    bytesToHex(sha3_256(asciiBytes('abc'))),
    '3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532'
  );
  assert.equal(
    bytesToHex(sha3_512(asciiBytes('abc'))),
    'b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e' +
    '10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0'
  );
  const a3_200 = new Uint8Array(200).fill(0xa3);
  assert.equal(
    bytesToHex(shake256(a3_200, 64)),
    'cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d' +
    '2d700caae7396ece96604440577da4f3aa22aeb8857f961c4cd8e06f0ae6610b'
  );
  // SHAKE128("", 32) NIST KAT
  assert.equal(
    bytesToHex(shake128(new Uint8Array(0), 32)),
    '7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26'
  );
  console.log('  [PASS] All FIPS 202 Keccak KATs matched bit-for-bit.');

  // -------------------------------------------------------------------------
  // [2/6] RFC 7748 X25519 Official Test Vectors
  // -------------------------------------------------------------------------
  console.log('\n[2/8] Verifying RFC 7748 X25519 official test vectors...');
  assert.equal(
    bytesToHex(
      x25519ScalarMult(
        hexToBytes('a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4'),
        hexToBytes('e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c')
      )
    ),
    'c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552'
  );
  assert.equal(
    bytesToHex(
      x25519ScalarMult(
        hexToBytes('4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d'),
        hexToBytes('e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493')
      )
    ),
    '95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957'
  );
  // Alice-Bob DH vector from RFC 7748 Section 6.1
  const alicePriv = hexToBytes('77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a');
  const bobPub = hexToBytes('de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f');
  assert.equal(
    bytesToHex(x25519ScalarMult(alicePriv, bobPub)),
    '4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742'
  );
  // RFC 7748 Section 5.2 iterated scalar multiplication (k = u = 9; 1 and 1,000 iterations)
  let iterK = new Uint8Array(32);
  let iterU = new Uint8Array(32);
  iterK[0] = 9;
  iterU[0] = 9;
  for (let iter = 1; iter <= 1000; iter++) {
    const next = x25519ScalarMult(iterK, iterU);
    iterU = iterK;
    iterK = next;
    if (iter === 1) {
      assert.equal(
        bytesToHex(iterK),
        '422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079',
        'RFC 7748 iterated X25519 (1 iter) mismatch'
      );
    }
  }
  assert.equal(
    bytesToHex(iterK),
    '684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51',
    'RFC 7748 iterated X25519 (1,000 iters) mismatch'
  );
  // Top-bit masking on u-coordinate (RFC 7748 Section 5)
  const bobPubTopBit = new Uint8Array(bobPub);
  bobPubTopBit[31] |= 0x80;
  assert.equal(
    bytesToHex(x25519ScalarMult(alicePriv, bobPubTopBit)),
    '4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742'
  );

  // Verify self-test of ML-KEM-1024 round-trip, implicit rejection, AND FIPS 203 Sections 7.2 / 7.3 checks
  const mlk = mlkem1024KeyGen();
  const mle = mlkem1024Encaps(mlk.pk);
  const mlss = mlkem1024Decaps(mle.ct, mlk.sk);
  assert.equal(bytesToHex(mle.ss), bytesToHex(mlss));
  const badMlCt = new Uint8Array(mle.ct);
  badMlCt[777] ^= 0x04;
  const mlRej = mlkem1024Decaps(badMlCt, mlk.sk);
  assert.notEqual(bytesToHex(mlRej), bytesToHex(mle.ss));

  // FIPS 203 Section 7.2: reject non-canonical encapsulation keys (coeff = 3329 and coeff = 4095)
  const badEk3329 = new Uint8Array(mlk.pk);
  // First 12-bit coeff at bytes [0..1]: 3329 = 0xD01 -> b0 = 0x01, low nibble of b1 = 0x0D
  badEk3329[0] = 0x01;
  badEk3329[1] = (badEk3329[1] & 0xf0) | 0x0d;
  assert.throws(() => mlkem1024ValidateEk(badEk3329), /FIPS 203 Section 7\.2 modulus check/);
  assert.throws(() => mlkem1024Encaps(badEk3329), /FIPS 203 Section 7\.2 modulus check/);

  const badEk4095 = new Uint8Array(mlk.pk);
  // Last 12-bit coeff of poly 3 at bytes [1534..1535]: high nibble of b1534 + b1535 = 0xFFF = 4095
  badEk4095[1534] = (badEk4095[1534] & 0x0f) | 0xf0;
  badEk4095[1535] = 0xff;
  assert.throws(() => mlkem1024Encaps(badEk4095), /FIPS 203 Section 7\.2 modulus check/);

  // FIPS 203 Section 7.3: reject corrupted H(ek) or tampered embedded ek in decapsulation key
  const badDkHash = new Uint8Array(mlk.sk);
  badDkHash[3104] ^= 0x01;
  assert.throws(() => mlkem1024ValidateDk(badDkHash), /FIPS 203 Section 7\.3 hash check/);
  assert.throws(() => mlkem1024Decaps(mle.ct, badDkHash), /FIPS 203 Section 7\.3 hash check/);

  const badDkEmbEk = new Uint8Array(mlk.sk);
  badDkEmbEk[1536] ^= 0x01;
  assert.throws(() => mlkem1024Decaps(mle.ct, badDkEmbEk), /FIPS 203 Section 7\.3 hash check/);

  // Verify pivaultParsePub and pivaultParseSec enforce FIPS 203 Sections 7.2 & 7.3 too
  const fipsKp = pivaultKeyGen();
  const badPub3329 = new Uint8Array(fipsKp.pubFile);
  badPub3329[48] = 0x01;
  badPub3329[49] = (badPub3329[49] & 0xf0) | 0x0d;
  assert.throws(() => pivaultParsePub(badPub3329), /FIPS 203 Section 7\.2 modulus check/);
  await assert.rejects(() => pivaultEncrypt(badPub3329, asciiBytes('test')), /FIPS 203 Section 7\.2 modulus check/);

  const badSecH = new Uint8Array(fipsKp.secFile);
  badSecH[80 + 3104] ^= 0x80;
  assert.throws(() => pivaultParseSec(badSecH), /FIPS 203 Section 7\.3 hash check/);
  const badSecPkMismatch = new Uint8Array(fipsKp.secFile);
  badSecPkMismatch[3248] ^= 0x01;
  assert.throws(() => pivaultParseSec(badSecPkMismatch), /does not match embedded dk\.ek/);

  // Verify low-order X25519 public key (all zeros) is rejected cleanly by pivaultEncrypt
  const lowOrderPub = new Uint8Array(fipsKp.pubFile);
  lowOrderPub.fill(0, 16, 48);
  await assert.rejects(() => pivaultEncrypt(lowOrderPub, asciiBytes('test')), /low-order public key/i);

  console.log('  [PASS] Branchless Float64 X25519 (RFC 7748 1 & 1,000 iters) + FIPS 203 §7.2/§7.3 checks OK.');

  // -------------------------------------------------------------------------
  // [3/6] Deterministic pi-HQC-128 / 192 / 256 KATs vs Native C11 test_pihqc
  // -------------------------------------------------------------------------
  console.log('\n[3/8] Verifying pi-HQC-128 / 192 / 256 deterministic KATs vs C11 test_pihqc...');
  const expectedKats = [
    {
      level: 128,
      name: 'pi-HQC-128',
      ekPrefix: '7fbb9dd938fc6152',
      ctPrefix: '1856c4c1e332cef7',
      ssPrefix: '8b748addde6a0780'
    },
    {
      level: 192,
      name: 'pi-HQC-192',
      ekPrefix: '4cbcd4e91b429859',
      ctPrefix: '44a247b4037d3c47',
      ssPrefix: 'e1990eddf9098e73'
    },
    {
      level: 256,
      name: 'pi-HQC-256',
      ekPrefix: '70d268b159976b67',
      ctPrefix: '04514b822a173e30',
      ssPrefix: '2474f34c1506b40b'
    }
  ];

  for (const kat of expectedKats) {
    const p = PIHQC_PARAMS[kat.level];
    const drbg = createShake256().absorb(asciiBytes(kat.name)).finalize();
    const coinsKg = drbg.squeeze(96);
    const coinsEnc = drbg.squeeze(p.msgBytes + p.saltBytes);

    const { ek, dk } = pihqcKeyGenDerand(kat.level, coinsKg);
    const { ct, ss } = pihqcEncapsDerand(kat.level, ek, coinsEnc);
    const ssDec = pihqcDecaps(kat.level, ct, dk);

    const ekHex = bytesToHex(sha3_256(ek));
    const ctHex = bytesToHex(sha3_256(ct));
    const ssHex = bytesToHex(ss);
    const ssDecHex = bytesToHex(ssDec);

    assert.equal(ssDecHex, ssHex, `${kat.name} decaps mismatch`);
    assert.ok(ekHex.startsWith(kat.ekPrefix), `${kat.name} ek SHA3-256 mismatch: got ${ekHex}`);
    assert.ok(ctHex.startsWith(kat.ctPrefix), `${kat.name} ct SHA3-256 mismatch: got ${ctHex}`);
    assert.ok(ssHex.startsWith(kat.ssPrefix), `${kat.name} ss mismatch: got ${ssHex}`);

    // Verify implicit rejection on tampered ciphertext (including unused padding bit in u)
    const ctBad = new Uint8Array(ct);
    ctBad[p.nBytes - 1] ^= 0x80;
    const ssRej = pihqcDecaps(kat.level, ctBad, dk);
    assert.notEqual(bytesToHex(ssRej), ssHex, `${kat.name} failed to reject tampered padding bit`);

    console.log(
      `  [PASS] ${kat.name}: SHA3-256(ek)=${ekHex.slice(0, 16)}.. ` +
      `SHA3-256(ct)=${ctHex.slice(0, 16)}.. ss=${ssHex.slice(0, 16)}.. (EXACT C11 MATCH)`
    );
  }

  // -------------------------------------------------------------------------
  // [4/6] LIVE BIDIRECTIONAL .pivault INTEROP AGAINST NATIVE C11 pi-vault
  // -------------------------------------------------------------------------
  console.log('\n[4/8] Running LIVE BIDIRECTIONAL .pivault interop with native C11 pi-vault...');
  assert.ok(fs.existsSync(PIVAULT_BIN), `Native C11 binary not found at ${PIVAULT_BIN}`);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'brave-new-interop-'));
  try {
    // 4A. Generate keys with C11 pi-vault
    const cPrefix = path.join(tmpDir, 'c11_key');
    execFileSync(PIVAULT_BIN, ['keygen', '-o', cPrefix], { encoding: 'utf8' });
    const cPub = new Uint8Array(fs.readFileSync(`${cPrefix}.pub`));
    const cSec = new Uint8Array(fs.readFileSync(`${cPrefix}.sec`));
    assert.equal(cPub.length, 14007);
    assert.equal(cSec.length, 17271);

    // 4B. Generate keys in JS crypto-engine.js
    const jsKp = pivaultKeyGen();
    const jsPrefix = path.join(tmpDir, 'js_key');
    fs.writeFileSync(`${jsPrefix}.pub`, jsKp.pubFile);
    fs.writeFileSync(`${jsPrefix}.sec`, jsKp.secFile, { mode: 0o600 });
    assert.equal(jsKp.pubFile.length, 14007);
    assert.equal(jsKp.secFile.length, 17271);

    const testSizes = [0, 1, 65536, 65537, 1024 * 1024];

    for (const sz of testSizes) {
      const pt = sz === 0 ? new Uint8Array(0) : crypto.randomBytes(sz);
      const ptHash = sha256Hex(pt);
      const ptPath = path.join(tmpDir, `plain_${sz}.bin`);
      fs.writeFileSync(ptPath, pt);

      // Direction 1: C11 key -> JS encrypt (WebCrypto) -> C11 decrypt + C11 inspect
      const jsEnc = await pivaultEncrypt(cPub, pt);
      const jsVaultPath = path.join(tmpDir, `js_sealed_${sz}.pivault`);
      const cDecOutPath = path.join(tmpDir, `c_dec_${sz}.bin`);
      fs.writeFileSync(jsVaultPath, jsEnc.sealedBytes);

      const cInspectOut = execFileSync(PIVAULT_BIN, ['inspect', '-i', jsVaultPath], { encoding: 'utf8' });
      assert.ok(cInspectOut.includes('PIVAULT1 (version 1, suite 0x0105)'), 'C11 inspect failed');
      assert.ok(cInspectOut.includes(jsEnc.headerSha3_256), 'C11 inspect header hash mismatch');

      execFileSync(PIVAULT_BIN, ['decrypt', '-k', `${cPrefix}.sec`, '-i', jsVaultPath, '-o', cDecOutPath], {
        encoding: 'utf8'
      });
      const cDecBytes = fs.readFileSync(cDecOutPath);
      assert.equal(sha256Hex(cDecBytes), ptHash, `Direction 1 SHA-256 mismatch at size ${sz}`);

      // Direction 2: JS key -> C11 encrypt -> JS inspect + JS decrypt (WebCrypto)
      const cVaultPath = path.join(tmpDir, `c_sealed_${sz}.pivault`);
      execFileSync(PIVAULT_BIN, ['encrypt', '-r', `${jsPrefix}.pub`, '-i', ptPath, '-o', cVaultPath], {
        encoding: 'utf8'
      });
      const cVaultBytes = new Uint8Array(fs.readFileSync(cVaultPath));

      const jsInsp = pivaultInspect(cVaultBytes);
      assert.equal(jsInsp.magic, 'PIVAULT1');
      assert.equal(jsInsp.suiteHex, '0x0105');
      assert.equal(jsInsp.recipientFingerprint, jsKp.fingerprint);
      assert.equal(jsInsp.framingValid, true);
      assert.equal(jsInsp.estimatedPlaintextBytes, sz);

      const jsDec = await pivaultDecrypt(jsKp.secFile, cVaultBytes);
      assert.equal(sha256Hex(jsDec.plaintext), ptHash, `Direction 2 SHA-256 mismatch at size ${sz}`);

      // Direction 3 (on 65537 B): Verify Pure-JS AES-256-GCM fallback matches C11 bit-for-bit!
      if (sz === 65537) {
        const jsPureEnc = await pivaultEncrypt(cPub, pt, { forcePureJsGcm: true });
        const pureVaultPath = path.join(tmpDir, `js_pure_sealed_${sz}.pivault`);
        const pureDecPath = path.join(tmpDir, `c_dec_pure_${sz}.bin`);
        fs.writeFileSync(pureVaultPath, jsPureEnc.sealedBytes);
        execFileSync(PIVAULT_BIN, ['decrypt', '-k', `${cPrefix}.sec`, '-i', pureVaultPath, '-o', pureDecPath]);
        assert.equal(sha256Hex(fs.readFileSync(pureDecPath)), ptHash, 'Pure-JS GCM encrypt -> C11 decrypt failed');

        const jsPureDec = await pivaultDecrypt(jsKp.secFile, cVaultBytes, { forcePureJsGcm: true });
        assert.equal(sha256Hex(jsPureDec.plaintext), ptHash, 'C11 encrypt -> Pure-JS GCM decrypt failed');
      }

      console.log(
        `  [PASS] Size ${String(sz).padStart(7, ' ')} B | ` +
        `C11->JS->C11 & JS->C11->JS SHA-256=${ptHash.slice(0, 16)}.. | inspect OK`
      );
    }

    // 4C. Verify 32-byte ephemeral share seed (pivaultKeyGenFromSeed) determinism & C11 pi-vault interop
    const seed32 = crypto.randomBytes(32);
    const seedKp1 = pivaultKeyGenFromSeed(seed32);
    const seedKp2 = pivaultKeyGenFromSeed(seed32);
    assert.deepEqual(seedKp1.pubFile, seedKp2.pubFile, 'pivaultKeyGenFromSeed pubFile must be deterministic');
    assert.deepEqual(seedKp1.secFile, seedKp2.secFile, 'pivaultKeyGenFromSeed secFile must be deterministic');
    assert.throws(() => pivaultKeyGenFromSeed(new Uint8Array(31)), /expected 32 bytes/);

    const seedPrefix = path.join(tmpDir, 'seed_key');
    fs.writeFileSync(`${seedPrefix}.pub`, seedKp1.pubFile);
    fs.writeFileSync(`${seedPrefix}.sec`, seedKp1.secFile, { mode: 0o600 });
    const seedPt = crypto.randomBytes(4096);
    const seedJsEnc = await pivaultEncrypt(seedKp1.pubFile, seedPt);
    const seedVaultPath = path.join(tmpDir, 'seed_js.pivault');
    const seedCDecPath = path.join(tmpDir, 'seed_c_dec.bin');
    fs.writeFileSync(seedVaultPath, seedJsEnc.sealedBytes);
    execFileSync(PIVAULT_BIN, ['decrypt', '-k', `${seedPrefix}.sec`, '-i', seedVaultPath, '-o', seedCDecPath]);
    assert.equal(sha256Hex(fs.readFileSync(seedCDecPath)), sha256Hex(seedPt), 'Seed-derived JS encrypt -> C11 decrypt failed');

    const seedPtPath = path.join(tmpDir, 'seed_pt.bin');
    const seedCVaultPath = path.join(tmpDir, 'seed_c.pivault');
    fs.writeFileSync(seedPtPath, seedPt);
    execFileSync(PIVAULT_BIN, ['encrypt', '-r', `${seedPrefix}.pub`, '-i', seedPtPath, '-o', seedCVaultPath]);
    const seedJsDec = await pivaultDecrypt(seedKp2.secFile, new Uint8Array(fs.readFileSync(seedCVaultPath)));
    assert.equal(sha256Hex(seedJsDec.plaintext), sha256Hex(seedPt), 'C11 encrypt -> Seed-derived JS decrypt failed');
    console.log('  [PASS] 32-byte ephemeral seed (pivaultKeyGenFromSeed): deterministic + bidirectional C11 pi-vault interop OK');

    // -------------------------------------------------------------------------
    // [5/6] Adversarial Tamper Rejection Suite (JS Decrypt)
    // -------------------------------------------------------------------------
    console.log('\n[5/8] Verifying JS adversarial tamper rejection (8 attack classes)...');
    const samplePt = crypto.randomBytes(70000);
    const sampleSealed = (await pivaultEncrypt(jsKp.pubFile, samplePt)).sealedBytes;
    const wrongKp = pivaultKeyGen();

    const tamperCases = [
      {
        name: 'Wrong secret key',
        sec: wrongKp.secFile,
        ct: sampleSealed
      },
      {
        name: '1-bit flip in file_salt (offset 48)',
        sec: jsKp.secFile,
        ct: (() => { const b = new Uint8Array(sampleSealed); b[48] ^= 0x01; return b; })()
      },
      {
        name: '1-bit flip in X25519 ciphertext (offset 80)',
        sec: jsKp.secFile,
        ct: (() => { const b = new Uint8Array(sampleSealed); b[80] ^= 0x04; return b; })()
      },
      {
        name: '1-bit flip in ML-KEM-1024 ciphertext (offset 200)',
        sec: jsKp.secFile,
        ct: (() => { const b = new Uint8Array(sampleSealed); b[200] ^= 0x10; return b; })()
      },
      {
        name: '1-bit flip in pi-HQC-256 ciphertext (offset 5000)',
        sec: jsKp.secFile,
        ct: (() => { const b = new Uint8Array(sampleSealed); b[5000] ^= 0x80; return b; })()
      },
      {
        name: '1-bit flip in encrypted payload body',
        sec: jsKp.secFile,
        ct: (() => { const b = new Uint8Array(sampleSealed); b[19655 + 100] ^= 0x01; return b; })()
      },
      {
        name: 'Truncated final chunk',
        sec: jsKp.secFile,
        ct: sampleSealed.subarray(0, sampleSealed.length - 10)
      },
      {
        name: 'Trailing unauthenticated byte appended',
        sec: jsKp.secFile,
        ct: (() => {
          const b = new Uint8Array(sampleSealed.length + 1);
          b.set(sampleSealed, 0);
          b[sampleSealed.length] = 0x42;
          return b;
        })()
      }
    ];

    for (const tc of tamperCases) {
      let rejected = false;
      try {
        await pivaultDecrypt(tc.sec, tc.ct);
      } catch (_err) {
        rejected = true;
      }
      assert.equal(rejected, true, `Tamper test FAILED to reject: ${tc.name}`);
      console.log(`  [PASS] Rejected: ${tc.name}`);
    }

    // -------------------------------------------------------------------------
    // [6/6] Live Node.js Performance Benchmarks
    // -------------------------------------------------------------------------
    console.log('\n[6/8] Measuring live Node.js ES2022 benchmarks...');
    for (const lvl of [128, 192, 256]) {
      const iters = lvl === 256 ? 15 : 25;
      // Warmup
      for (let w = 0; w < 3; w++) {
        const k = pihqcKeyGen(lvl);
        const e = pihqcEncaps(lvl, k.ek);
        pihqcDecaps(lvl, e.ct, k.dk);
      }
      const tKg = [], tEnc = [], tDec = [];
      for (let i = 0; i < iters; i++) {
        const t0 = performance.now();
        const k = pihqcKeyGen(lvl);
        const t1 = performance.now();
        const e = pihqcEncaps(lvl, k.ek);
        const t2 = performance.now();
        const ss = pihqcDecaps(lvl, e.ct, k.dk);
        const t3 = performance.now();
        assert.equal(bytesToHex(ss), bytesToHex(e.ss));
        tKg.push(t1 - t0);
        tEnc.push(t2 - t1);
        tDec.push(t3 - t2);
      }
      console.log(
        `  pi-HQC-${lvl} (median over ${iters} iters): ` +
        `KeyGen=${median(tKg).toFixed(2)} ms | ` +
        `Encaps=${median(tEnc).toFixed(2)} ms | ` +
        `Decaps=${median(tDec).toFixed(2)} ms`
      );
    }

    // Triple-hybrid keygen + 1 MiB encrypt/decrypt
    const tVaultKg = [];
    for (let i = 0; i < 5; i++) {
      const t0 = performance.now();
      pivaultKeyGen();
      tVaultKg.push(performance.now() - t0);
    }

    const oneMiB = crypto.randomBytes(1024 * 1024);
    const tVaultEnc = [];
    const tVaultDec = [];
    for (let i = 0; i < 5; i++) {
      const t0 = performance.now();
      const enc = await pivaultEncrypt(jsKp.pubFile, oneMiB);
      const t1 = performance.now();
      const dec = await pivaultDecrypt(jsKp.secFile, enc.sealedBytes);
      const t2 = performance.now();
      assert.equal(dec.plaintext.length, oneMiB.length);
      tVaultEnc.push(t1 - t0);
      tVaultDec.push(t2 - t1);
    }
    const medEnc = median(tVaultEnc);
    const medDec = median(tVaultDec);
    console.log(
      `  pi-vault Triple-Hybrid (X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM):\n` +
      `    KeyGen (14.0 KB pub)   : ${median(tVaultKg).toFixed(2)} ms\n` +
      `    1 MiB Seal (Encrypt)   : ${medEnc.toFixed(2)} ms (${(1000 / medEnc).toFixed(1)} MiB/s)\n` +
      `    1 MiB Unseal (Decrypt) : ${medDec.toFixed(2)} ms (${(1000 / medDec).toFixed(1)} MiB/s)`
    );

    // -------------------------------------------------------------------------
    // [7/8] POSIX ustar (.tar) Round-Trip, Real BSD/macOS tar -tf/-xf & Adversarial Tests
    // -------------------------------------------------------------------------
    console.log('\n[7/8] Verifying POSIX ustar (.tar) pack/unpack, macOS tar interop & adversarial rejection...');
    const tarEntries = [
      { name: 'report.txt', data: asciiBytes('Quarter 4 post-quantum migration checklist\n') },
      { name: 'empty.dat', data: new Uint8Array(0) },
      { name: 'exact-512.bin', data: crypto.randomBytes(512) },
      { name: 'boundary-513.bin', data: crypto.randomBytes(513) },
      { name: 'unicode-zurich-ümlaut.txt', data: asciiBytes('Zurich / Geneva test payload') },
      // Colliding names & traversal attempts sanitized cleanly by packTar
      { name: '/leading/../../report.txt', data: asciiBytes('deduplicated second report') },
      // Long path exercising POSIX 155-byte prefix + 100-byte name split
      {
        name: `${'nested-folder/'.repeat(9)}very-long-document-name-for-ustar-prefix-split.txt`,
        data: asciiBytes('prefix-split-ok')
      }
    ];
    const tar1 = packTar(tarEntries);
    const tar2 = packTar(tarEntries);
    assert.deepEqual(tar1, tar2, 'packTar must be deterministic');
    assert.equal(tar1.byteLength % 512, 0);

    // Verify unpackTar round-trip matches every sanitized entry bit-for-bit
    const unpacked = unpackTar(tar1);
    assert.equal(unpacked.length, tarEntries.length);
    const byName = new Map(unpacked.map((f) => [f.name, f.data]));
    assert.ok(byName.has('report.txt'));
    assert.ok(byName.has('leading/report.txt') || byName.has('report-2.txt'));
    assert.equal(sha256Hex(byName.get('exact-512.bin')), sha256Hex(tarEntries[2].data));
    assert.equal(sha256Hex(byName.get('boundary-513.bin')), sha256Hex(tarEntries[3].data));
    assert.equal(byName.get('empty.dat').byteLength, 0);

    // Verify exact colliding basenames deduplicate cleanly to report.txt + report-2.txt
    const dupTar = packTar([
      { name: 'report.pdf', data: asciiBytes('first') },
      { name: 'report.pdf', data: asciiBytes('second') },
      { name: 'REPORT.PDF', data: asciiBytes('third') }
    ]);
    const dupOut = unpackTar(dupTar);
    assert.deepEqual(dupOut.map((f) => f.name), ['REPORT-3.PDF', 'report-2.pdf', 'report.pdf']);

    // Verify REAL macOS/BSD `tar -tf` and `tar -xf` extract every file bit-identically!
    const tarFilePath = path.join(tmpDir, 'bundle.tar');
    const tarExtractDir = path.join(tmpDir, 'tar-extracted');
    fs.mkdirSync(tarExtractDir);
    fs.writeFileSync(tarFilePath, tar1);
    const tarList = execFileSync('tar', ['-tf', tarFilePath], { encoding: 'utf8' })
      .trim()
      .split('\n')
      .filter(Boolean);
    assert.equal(tarList.length, tarEntries.length, `macOS tar -tf expected ${tarEntries.length} entries, got ${tarList.length}`);
    execFileSync('tar', ['-xf', tarFilePath, '-C', tarExtractDir]);
    for (const f of unpacked) {
      const diskBytes = fs.readFileSync(path.join(tarExtractDir, f.name));
      assert.equal(sha256Hex(diskBytes), sha256Hex(f.data), `macOS tar -xf mismatch for ${f.name}`);
    }

    // Verify full .tar -> .pivault -> decrypt -> unpackTar pipeline
    const sealedTar = await pivaultEncrypt(jsKp.pubFile, tar1);
    const decTar = await pivaultDecrypt(jsKp.secFile, sealedTar.sealedBytes);
    const reUnpacked = unpackTar(decTar.plaintext);
    assert.equal(reUnpacked.length, unpacked.length);
    assert.equal(sha256Hex(reUnpacked.find((f) => f.name === 'boundary-513.bin').data), sha256Hex(tarEntries[3].data));

    // Helper to re-sign a mutated 512-byte tar header so checksum passes and structural checks are exercised
    function resignTarHeader(buf, offset = 0) {
      const copy = new Uint8Array(buf);
      for (let i = 148; i < 156; i++) copy[offset + i] = 0x20;
      let sum = 0;
      for (let i = 0; i < 512; i++) sum += copy[offset + i];
      const oct = sum.toString(8).padStart(6, '0');
      for (let i = 0; i < 6; i++) copy[offset + 148 + i] = oct.charCodeAt(i);
      copy[offset + 154] = 0;
      copy[offset + 155] = 0x20;
      return copy;
    }

    const baseTar = packTar([{ name: 'safe.txt', data: asciiBytes('hello') }]);

    // Adversarial 1: Bad header checksum
    const badChk = new Uint8Array(baseTar);
    badChk[0] ^= 0x01;
    assert.throws(() => unpackTar(badChk), /checksum/i);

    // Adversarial 2: Missing ustar magic
    const badMagic = new Uint8Array(baseTar);
    badMagic[257] = 0x58;
    assert.throws(() => unpackTar(resignTarHeader(badMagic)), /ustar/i);

    // Adversarial 3: Path traversal ("../evil.txt")
    const travTar = new Uint8Array(baseTar);
    travTar.fill(0, 0, 100);
    travTar.set(asciiBytes('../evil.txt'), 0);
    assert.throws(() => unpackTar(resignTarHeader(travTar)), /traversal/i);

    // Adversarial 4: Leading slash ("/etc/passwd")
    const absTar = new Uint8Array(baseTar);
    absTar.fill(0, 0, 100);
    absTar.set(asciiBytes('/etc/passwd'), 0);
    assert.throws(() => unpackTar(resignTarHeader(absTar)), /unsafe tar path/i);

    // Adversarial 5: Embedded NUL byte smuggling
    const nulTar = new Uint8Array(baseTar);
    nulTar.fill(0, 0, 100);
    nulTar.set(asciiBytes('ok.txt'), 0);
    nulTar[6] = 0x00;
    nulTar.set(asciiBytes('../pwn'), 7);
    assert.throws(() => unpackTar(resignTarHeader(nulTar)), /embedded NUL/i);

    // Adversarial 6: Symlink ('2'), hardlink ('1'), char device ('3')
    for (const flag of ['1', '2', '3', '5', '6', 'x']) {
      const nonReg = new Uint8Array(baseTar);
      nonReg[156] = flag.charCodeAt(0);
      assert.throws(() => unpackTar(resignTarHeader(nonReg)), /non-regular/i);
    }

    // Adversarial 7: Tar bomb file count & total size caps
    assert.throws(() => unpackTar(tar1, { maxFiles: 2 }), /file count cap/i);
    assert.throws(() => unpackTar(tar1, { maxTotalBytes: 256 }), /total unpacked size cap/i);

    // Adversarial 8: Trailing non-zero garbage after EOF zero block
    const garbageTar = new Uint8Array(baseTar);
    garbageTar[garbageTar.length - 1] = 0x7f;
    assert.throws(() => unpackTar(garbageTar), /trailing data/i);

    console.log('  [PASS] POSIX ustar pack/unpack, macOS tar -tf/-xf, and 8 adversarial tar-bomb/traversal classes verified.');

    // -------------------------------------------------------------------------
    // [8/8] Archival Paper Key Format, Per-Row Checksum & Restore Verification
    // -------------------------------------------------------------------------
    console.log('\n[8/8] Verifying Paper Key format, per-row [XXXX] typo detection, legacy 8-row block & restore...');
    const pkFormatted = formatPaperKeyRows(jsKp.secFile);
    assert.equal(pkFormatted.rowCount, 480);
    assert.equal(pkFormatted.fingerprint, jsKp.fingerprint);

    // 8A. Clean full round-trip with optional SHA3-256 verification line
    const fullWithSha = `Secret File SHA3-256: ${pkFormatted.secSha3_256}\n${pkFormatted.text}`;
    const restoredOk = parsePaperKeyText(fullWithSha);
    assert.equal(restoredOk.ok, true, `Paper Key restore failed: ${JSON.stringify(restoredOk.errors)}`);
    assert.equal(restoredOk.expectedSha3Matched, true);
    assert.equal(restoredOk.checksumsVerified, 480);
    assert.deepEqual(restoredOk.secBytes, jsKp.secFile, 'Restored .sec must be byte-identical to original');

    // 8B. Flip 1 character in row 17 -> exact row 17 reported!
    const badRows = pkFormatted.rows.slice();
    const orig17 = badRows[16]; // 1-indexed row 17
    const flippedChar = orig17[10] === 'A' ? 'B' : 'A';
    badRows[16] = orig17.slice(0, 10) + flippedChar + orig17.slice(11);
    const badRes = parsePaperKeyText(badRows.join('\n'));
    assert.equal(badRes.ok, false);
    assert.deepEqual(badRes.failingRows, [17], `Expected exact failing row [17], got ${JSON.stringify(badRes.failingRows)}`);

    // 8C. Flip 1 char inside SHA3-256 verification line -> caught even when rows match!
    const badSha = `Secret File SHA3-256: ${'0'.repeat(64)}\n${pkFormatted.text}`;
    const badShaRes = parsePaperKeyText(badSha);
    assert.equal(badShaRes.ok, false);
    assert.match(badShaRes.errors[0], /SHA3-256 mismatch/);

    // 8D. Legacy 8-row block Paper Key compatibility
    const b64All = Buffer.from(jsKp.secFile).toString('base64');
    const legacyLines = [];
    for (let i = 0; i < b64All.length; i += 48) legacyLines.push(b64All.slice(i, i + 48));
    const legacyRows = [];
    for (let i = 0; i < legacyLines.length; i += 8) {
      const group = legacyLines.slice(i, i + 8);
      const blockHash = bytesToHex(sha3_256(asciiBytes(group.join('')))).slice(0, 4).toUpperCase();
      for (let j = 0; j < group.length; j++) {
        const num = String(i + j + 1).padStart(3, '0');
        legacyRows.push(`${num}  ${group[j]}${j === group.length - 1 ? `  [${blockHash}]` : ''}`);
      }
    }
    const legacyOk = parsePaperKeyText(legacyRows.join('\n'));
    assert.equal(legacyOk.ok, true);
    assert.deepEqual(legacyOk.secBytes, jsKp.secFile);

    // 8E. Raw Base64 fallback
    const rawOk = parsePaperKeyText(b64All);
    assert.equal(rawOk.ok, true);
    assert.equal(rawOk.mode, 'raw-base64');
    assert.deepEqual(rawOk.secBytes, jsKp.secFile);

    // 8F. 1-line PIVAULT-SEED-V1 Crockford Base32 paper key round-trip, aliases & typo checks
    const paperSeed = crypto.randomBytes(32);
    const paperSeedKp = pivaultKeyGenFromSeed(paperSeed);
    const seedPaper = formatSeedPaperKey(paperSeed, paperSeedKp.fingerprint);
    assert.match(seedPaper.line, /^PIVAULT-SEED-V1  ([0-9A-HJKMNP-TV-Z]{4}-){12}[0-9A-HJKMNP-TV-Z]{4}  \[[0-9A-F]{4}\]$/);

    // Round-trip via parsePaperKeyText (auto-detects seed-v1) with optional verification lines
    const seedCardText =
      `${seedPaper.line}\n` +
      `Recipient SHA3-256: ${paperSeedKp.fingerprint}\n` +
      `Secret File SHA3-256: ${bytesToHex(sha3_256(paperSeedKp.secFile))}\n`;
    const seedRestored = parsePaperKeyText(seedCardText);
    assert.equal(seedRestored.ok, true, `Seed paper restore failed: ${JSON.stringify(seedRestored.errors)}`);
    assert.equal(seedRestored.mode, 'seed-v1');
    assert.equal(seedRestored.expectedFingerprintMatched, true);
    assert.equal(seedRestored.expectedSha3Matched, true);
    assert.deepEqual(seedRestored.pubBytes, paperSeedKp.pubFile, 'Seed restore must reproduce exact 14,007 B .pub');
    assert.deepEqual(seedRestored.secBytes, paperSeedKp.secFile, 'Seed restore must reproduce exact 17,271 B .sec');

    // Crockford transcription resilience: lowercase + O->0 + I/L->1 + stripped hyphens inside payload
    const noisyBody = seedPaper.grouped.toLowerCase().replace(/0/g, 'o').replace(/1/g, 'l').replace(/-/g, ' ');
    const noisyLine = `pivault-seed-v1  ${noisyBody}  [${seedPaper.checksum.toLowerCase()}]`;
    const noisyRestored = parseSeedPaperKey(noisyLine);
    assert.equal(noisyRestored.ok, true, `Crockford alias restore failed: ${JSON.stringify(noisyRestored.errors)}`);
    assert.deepEqual(noisyRestored.secBytes, paperSeedKp.secFile);

    // 1-char typo in seed body -> checksum mismatch rejected
    const payloadStart = seedPaper.line.indexOf('  ') + 2;
    const origCh = seedPaper.line[payloadStart];
    const flipCh = origCh === 'A' ? 'B' : 'A';
    const badSeedLine = seedPaper.line.slice(0, payloadStart) + flipCh + seedPaper.line.slice(payloadStart + 1);
    const badSeedRes = parsePaperKeyText(badSeedLine);
    assert.equal(badSeedRes.ok, false);
    assert.match(badSeedRes.errors[0], /checksum mismatch/i);

    // 1-char typo in [XXXX] checksum -> rejected
    const badTagLine = seedPaper.line.replace(/\[([0-9A-F]{4})\]/, (_, h) => `[${h[0] === '0' ? '1' : '0'}${h.slice(1)}]`);
    const badTagRes = parseSeedPaperKey(badTagLine);
    assert.equal(badTagRes.ok, false);
    assert.match(badTagRes.errors[0], /checksum mismatch/i);

    // 8G. Passphrase-wrapped .sec (PIVSENC1: WebCrypto PBKDF2-SHA256 600k + AES-256-GCM)
    const testPass = 'correct-horse-battery-staple-2026!';
    const wrapped = await wrapSecWithPassphrase(paperSeedKp.secFile, testPass);
    assert.equal(wrapped.wrappedBytes.byteLength, 17327);
    assert.equal(wrapped.iterations, 600000);
    assert.equal(isPassphraseWrappedSec(wrapped.wrappedBytes), true);
    assert.equal(isPassphraseWrappedSec(paperSeedKp.secFile), false);

    const unwrapped = await unwrapSecWithPassphrase(wrapped.wrappedBytes, testPass);
    assert.deepEqual(unwrapped.secBytes, paperSeedKp.secFile);
    assert.equal(unwrapped.fingerprint, paperSeedKp.fingerprint);
    assert.equal(unwrapped.iterations, 600000);

    // Wrong passphrase rejected cleanly
    await assert.rejects(
      () => unwrapSecWithPassphrase(wrapped.wrappedBytes, 'wrong-passphrase'),
      /Incorrect passphrase/
    );

    // 1-bit tamper in PIVSENC1 header (salt/IV/iters AAD), ciphertext, and GCM tag -> all rejected
    for (const [label, offset] of [
      ['salt (AAD)', 10],
      ['IV (AAD)', 28],
      ['iterations (AAD)', 39],
      ['ciphertext body', 200],
      ['GCM auth tag', wrapped.wrappedBytes.byteLength - 1]
    ]) {
      const tampered = new Uint8Array(wrapped.wrappedBytes);
      tampered[offset] ^= 0x01;
      await assert.rejects(
        () => unwrapSecWithPassphrase(tampered, testPass),
        /(Incorrect passphrase|Unsupported PBKDF2)/,
        `PIVSENC1 failed to reject 1-bit tamper in ${label}`
      );
    }

    // Pure-JS PBKDF2-SHA256 + AES-GCM fallback bit-exact parity with WebCrypto (100k iters)
    const pureWrapped = await wrapSecWithPassphrase(paperSeedKp.secFile, testPass, {
      iterations: 100000,
      forcePureJs: true
    });
    const webUnwrapped = await unwrapSecWithPassphrase(pureWrapped.wrappedBytes, testPass);
    assert.deepEqual(webUnwrapped.secBytes, paperSeedKp.secFile, 'Pure-JS PIVSENC1 wrap must unwrap cleanly via WebCrypto');

    console.log('  [PASS] 1-line PIVAULT-SEED-V1 paper key, legacy 480-row restore, & PIVSENC1 (600k PBKDF2 + AES-GCM) verified.');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }

  console.log('\n=========================================================================');
  console.log('ALL INTEROP, KAT, TAMPER, AND BENCHMARK CHECKS PASSED WITH ZERO FAILURES.');
  console.log('=========================================================================');
}

runTests().catch((err) => {
  console.error('\n[FATAL FAILURE]', err);
  process.exit(1);
});
