/**
 * brave.new Zero-Dependency ES2022 Cryptographic Engine
 *
 * Bit-exact standalone implementations:
 *   1. FIPS 202 Keccak-f[1600]: SHAKE128, SHAKE256, SHA3-256, SHA3-512 (32-bit split lanes)
 *   2. pi-HQC-128, pi-HQC-192, pi-HQC-256 (matching C11 src/pihqc.c bit-for-bit; non-constant-time in JS)
 *   3. RFC 7748 X25519 (branchless 16-limb Float64Array Montgomery ladder; zero BigInt, zero secret branches)
 *   4. NIST FIPS 203 ML-KEM-1024 (pure JS NTT, K-PKE, IND-CCA2 KEM with Section 7.2/7.3 key validation)
 *   5. AES-256-GCM (WebCrypto crypto.subtle preferred; bit-exact non-constant-time pure-JS fallback if unavailable)
 *   6. Exact .pivault v1 wire format (compatible with native C11 pi-vault CLI) + PIVSENC1 passphrase wrapping
 *   7. Zero-dependency POSIX ustar (.tar) archiver and hardened extractor
 *   8. 1-line PIVAULT-SEED-V1 Crockford Base32 paper key + legacy 480-row Base64 recovery
 *
 * Security & timing note: Browser JavaScript uses WebCrypto crypto.subtle for AES-256-GCM and PBKDF2
 * when available, and a branchless typed-array Montgomery ladder for X25519. pi-HQC in JS is
 * non-constant-time, and JavaScript runtimes do not provide hardware constant-time guarantees.
 * For constant-time design, use the native C11 pi-vault CLI with OpenSSL (automated timing tests
 * such as dudect/ctgrind are not yet in CI).
 *
 * Zero external dependencies. Zero network requests.
 */

// ---------------------------------------------------------------------------
// Utility Helpers
// ---------------------------------------------------------------------------

const TEXT_ENCODER = new TextEncoder();

export function asciiBytes(str) {
  return TEXT_ENCODER.encode(str);
}

export function bytesToHex(bytes) {
  let out = '';
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, '0');
  }
  return out;
}

export function hexToBytes(hex) {
  const clean = hex.replace(/\s+/g, '');
  if ((clean.length & 1) !== 0) throw new Error('Invalid hex string length');
  const out = new Uint8Array(clean.length >>> 1);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function randomBytes(len) {
  const out = new Uint8Array(len);
  const cryptoObj = globalThis.crypto;
  if (!cryptoObj || typeof cryptoObj.getRandomValues !== 'function') {
    throw new Error('Cryptographic CSPRNG (crypto.getRandomValues) is unavailable');
  }
  // Browser getRandomValues caps at 65536 bytes per call
  for (let off = 0; off < len; off += 65536) {
    const chunk = Math.min(65536, len - off);
    cryptoObj.getRandomValues(out.subarray(off, off + chunk));
  }
  return out;
}

export function concatBytes(...arrays) {
  let total = 0;
  for (let i = 0; i < arrays.length; i++) total += arrays[i].length;
  const out = new Uint8Array(total);
  let off = 0;
  for (let i = 0; i < arrays.length; i++) {
    out.set(arrays[i], off);
    off += arrays[i].length;
  }
  return out;
}

function readU16LE(buf, off) {
  return buf[off] | (buf[off + 1] << 8);
}

function writeU16LE(buf, off, val) {
  buf[off] = val & 0xff;
  buf[off + 1] = (val >>> 8) & 0xff;
}

function readU32LE(buf, off) {
  return (
    (buf[off] |
      (buf[off + 1] << 8) |
      (buf[off + 2] << 16) |
      (buf[off + 3] << 24)) >>> 0
  );
}

function writeU32LE(buf, off, val) {
  buf[off] = val & 0xff;
  buf[off + 1] = (val >>> 8) & 0xff;
  buf[off + 2] = (val >>> 16) & 0xff;
  buf[off + 3] = (val >>> 24) & 0xff;
}

function readU32BE(buf, off) {
  return (
    ((buf[off] << 24) |
      (buf[off + 1] << 16) |
      (buf[off + 2] << 8) |
      buf[off + 3]) >>> 0
  );
}

function writeU32BE(buf, off, val) {
  buf[off] = (val >>> 24) & 0xff;
  buf[off + 1] = (val >>> 16) & 0xff;
  buf[off + 2] = (val >>> 8) & 0xff;
  buf[off + 3] = val & 0xff;
}

function writeU64LE(buf, off, valBigOrNum) {
  const v = typeof valBigOrNum === 'bigint' ? valBigOrNum : BigInt(valBigOrNum);
  const lo = Number(v & 0xffffffffn);
  const hi = Number((v >> 32n) & 0xffffffffn);
  writeU32LE(buf, off, lo);
  writeU32LE(buf, off + 4, hi);
}

export function ctMemEq(a, b) {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i++) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

function ctSelectBytes(a, b, okBool) {
  const mask = okBool ? 0xff : 0x00;
  const inv = mask ^ 0xff;
  const out = new Uint8Array(a.length);
  for (let i = 0; i < a.length; i++) {
    out[i] = (a[i] & mask) | (b[i] & inv);
  }
  return out;
}

function isAllZero(buf) {
  let acc = 0;
  for (let i = 0; i < buf.length; i++) acc |= buf[i];
  return acc === 0;
}

// ---------------------------------------------------------------------------
// 1. Standalone FIPS 202 Keccak-f[1600] (Fast Split 32-Bit Lanes)
// ---------------------------------------------------------------------------

const KECCAK_RC_LO = new Uint32Array([
  0x00000001, 0x00008082, 0x0000808a, 0x80008000,
  0x0000808b, 0x80000001, 0x80008081, 0x00008009,
  0x0000008a, 0x00000088, 0x80008009, 0x8000000a,
  0x8000808b, 0x0000008b, 0x00008089, 0x00008003,
  0x00008002, 0x00000080, 0x0000800a, 0x8000000a,
  0x80008081, 0x00008080, 0x80000001, 0x80008008
]);

const KECCAK_RC_HI = new Uint32Array([
  0x00000000, 0x00000000, 0x80000000, 0x80000000,
  0x00000000, 0x00000000, 0x80000000, 0x80000000,
  0x00000000, 0x00000000, 0x00000000, 0x00000000,
  0x00000000, 0x80000000, 0x80000000, 0x80000000,
  0x80000000, 0x80000000, 0x00000000, 0x80000000,
  0x80000000, 0x80000000, 0x00000000, 0x80000000
]);

const KECCAK_ROTC = new Uint8Array([
  1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
  27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
]);

const KECCAK_PILN = new Uint8Array([
  10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
  15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
]);

// Reusable scratch buffers for Keccak-f[1600] (zero per-call GC allocations)
const _kBcLo = new Int32Array(5);
const _kBcHi = new Int32Array(5);

function keccakF1600(sLo, sHi) {
  const bcLo = _kBcLo;
  const bcHi = _kBcHi;

  for (let round = 0; round < 24; round++) {
    // Theta
    for (let i = 0; i < 5; i++) {
      bcLo[i] = sLo[i] ^ sLo[i + 5] ^ sLo[i + 10] ^ sLo[i + 15] ^ sLo[i + 20];
      bcHi[i] = sHi[i] ^ sHi[i + 5] ^ sHi[i + 10] ^ sHi[i + 15] ^ sHi[i + 20];
    }
    for (let i = 0; i < 5; i++) {
      const i1 = (i + 1) % 5;
      const i4 = (i + 4) % 5;
      const tLo = bcLo[i4] ^ ((bcLo[i1] << 1) | (bcHi[i1] >>> 31));
      const tHi = bcHi[i4] ^ ((bcHi[i1] << 1) | (bcLo[i1] >>> 31));
      sLo[i] ^= tLo;      sHi[i] ^= tHi;
      sLo[i + 5] ^= tLo;  sHi[i + 5] ^= tHi;
      sLo[i + 10] ^= tLo; sHi[i + 10] ^= tHi;
      sLo[i + 15] ^= tLo; sHi[i + 15] ^= tHi;
      sLo[i + 20] ^= tLo; sHi[i + 20] ^= tHi;
    }

    // Rho and Pi
    let tLo = sLo[1];
    let tHi = sHi[1];
    for (let i = 0; i < 24; i++) {
      const j = KECCAK_PILN[i];
      const nextLo = sLo[j];
      const nextHi = sHi[j];
      const r = KECCAK_ROTC[i];
      if (r < 32) {
        sLo[j] = (tLo << r) | (tHi >>> (32 - r));
        sHi[j] = (tHi << r) | (tLo >>> (32 - r));
      } else {
        const k = r - 32;
        sLo[j] = (tHi << k) | (tLo >>> (32 - k));
        sHi[j] = (tLo << k) | (tHi >>> (32 - k));
      }
      tLo = nextLo;
      tHi = nextHi;
    }

    // Chi
    for (let j = 0; j < 25; j += 5) {
      const a0L = sLo[j],     a0H = sHi[j];
      const a1L = sLo[j + 1], a1H = sHi[j + 1];
      const a2L = sLo[j + 2], a2H = sHi[j + 2];
      const a3L = sLo[j + 3], a3H = sHi[j + 3];
      const a4L = sLo[j + 4], a4H = sHi[j + 4];
      sLo[j]     = a0L ^ (~a1L & a2L); sHi[j]     = a0H ^ (~a1H & a2H);
      sLo[j + 1] = a1L ^ (~a2L & a3L); sHi[j + 1] = a1H ^ (~a2H & a3H);
      sLo[j + 2] = a2L ^ (~a3L & a4L); sHi[j + 2] = a2H ^ (~a3H & a4H);
      sLo[j + 3] = a3L ^ (~a4L & a0L); sHi[j + 3] = a3H ^ (~a4H & a0H);
      sLo[j + 4] = a4L ^ (~a0L & a1L); sHi[j + 4] = a4H ^ (~a0H & a1H);
    }

    // Iota
    sLo[0] ^= KECCAK_RC_LO[round];
    sHi[0] ^= KECCAK_RC_HI[round];
  }
}

export class KeccakSponge {
  constructor(rate, domainSep) {
    this.rate = rate;
    this.domainSep = domainSep;
    this.sLo = new Int32Array(25);
    this.sHi = new Int32Array(25);
    this.buf = new Uint8Array(rate);
    this.pos = 0;
    this.finalized = false;
  }

  _xorBlock(src, off) {
    const lanes = this.rate >>> 3;
    const sLo = this.sLo;
    const sHi = this.sHi;
    for (let i = 0; i < lanes; i++) {
      const p = off + (i << 3);
      sLo[i] ^= src[p] | (src[p + 1] << 8) | (src[p + 2] << 16) | (src[p + 3] << 24);
      sHi[i] ^= src[p + 4] | (src[p + 5] << 8) | (src[p + 6] << 16) | (src[p + 7] << 24);
    }
  }

  _extractBlock() {
    const lanes = this.rate >>> 3;
    const sLo = this.sLo;
    const sHi = this.sHi;
    const buf = this.buf;
    for (let i = 0; i < lanes; i++) {
      const p = i << 3;
      const lo = sLo[i];
      const hi = sHi[i];
      buf[p] = lo & 0xff;
      buf[p + 1] = (lo >>> 8) & 0xff;
      buf[p + 2] = (lo >>> 16) & 0xff;
      buf[p + 3] = (lo >>> 24) & 0xff;
      buf[p + 4] = hi & 0xff;
      buf[p + 5] = (hi >>> 8) & 0xff;
      buf[p + 6] = (hi >>> 16) & 0xff;
      buf[p + 7] = (hi >>> 24) & 0xff;
    }
  }

  absorb(input) {
    if (this.finalized) throw new Error('Keccak sponge already finalized');
    const data = input instanceof Uint8Array ? input : new Uint8Array(input);
    const rate = this.rate;
    let off = 0;
    let len = data.length;

    if (this.pos > 0) {
      const take = Math.min(rate - this.pos, len);
      this.buf.set(data.subarray(0, take), this.pos);
      this.pos += take;
      off += take;
      len -= take;
      if (this.pos === rate) {
        this._xorBlock(this.buf, 0);
        keccakF1600(this.sLo, this.sHi);
        this.pos = 0;
      }
    }

    while (len >= rate) {
      this._xorBlock(data, off);
      keccakF1600(this.sLo, this.sHi);
      off += rate;
      len -= rate;
    }

    if (len > 0) {
      this.buf.set(data.subarray(off, off + len), 0);
      this.pos = len;
    }
    return this;
  }

  absorbByte(b) {
    if (this.finalized) throw new Error('Keccak sponge already finalized');
    this.buf[this.pos++] = b & 0xff;
    if (this.pos === this.rate) {
      this._xorBlock(this.buf, 0);
      keccakF1600(this.sLo, this.sHi);
      this.pos = 0;
    }
    return this;
  }

  finalize() {
    if (this.finalized) return this;
    const rate = this.rate;
    this.buf.fill(0, this.pos, rate);
    this.buf[this.pos] ^= this.domainSep;
    this.buf[rate - 1] ^= 0x80;
    this._xorBlock(this.buf, 0);
    keccakF1600(this.sLo, this.sHi);
    this._extractBlock();
    this.pos = 0;
    this.finalized = true;
    return this;
  }

  squeezeInto(out, off = 0, len = out.length - off) {
    if (!this.finalized) this.finalize();
    const rate = this.rate;
    let dst = off;
    let rem = len;
    while (rem > 0) {
      if (this.pos === rate) {
        keccakF1600(this.sLo, this.sHi);
        this._extractBlock();
        this.pos = 0;
      }
      const avail = rate - this.pos;
      const take = rem < avail ? rem : avail;
      out.set(this.buf.subarray(this.pos, this.pos + take), dst);
      this.pos += take;
      dst += take;
      rem -= take;
    }
    return out;
  }

  squeeze(len) {
    const out = new Uint8Array(len);
    return this.squeezeInto(out, 0, len);
  }
}

export function createShake128() { return new KeccakSponge(168, 0x1f); }
export function createShake256() { return new KeccakSponge(136, 0x1f); }
export function createSha3_256() { return new KeccakSponge(136, 0x06); }
export function createSha3_512() { return new KeccakSponge(72, 0x06); }

export function shake128(input, outLen) {
  return createShake128().absorb(input).finalize().squeeze(outLen);
}

export function shake256(input, outLen) {
  return createShake256().absorb(input).finalize().squeeze(outLen);
}

export function sha3_256(input) {
  return createSha3_256().absorb(input).finalize().squeeze(32);
}

export function sha3_512(input) {
  return createSha3_512().absorb(input).finalize().squeeze(64);
}

// ---------------------------------------------------------------------------
// 2. pi-HQC-128, pi-HQC-192, pi-HQC-256 (100% Bit-Exact Match to C11)
// ---------------------------------------------------------------------------

export const PIHQC_PARAMS = Object.freeze({
  128: Object.freeze({
    level: 1,
    name: 'pi-HQC-128',
    paramId: 0x01,
    n: 26947,
    nBytes: 3369,
    nU32: 843,            // ceil(26947 / 32)
    lastU32Mask: 0x00000007, // (1 << (26947 & 31)) - 1
    n1: 28,
    kRs: 16,
    delta: 6,
    mRm: 5,
    n2: 640,
    nCode: 17920,
    nCodeBytes: 2240,
    nCodeU32: 560,
    w: 67,
    wr: 67,
    we: 134,
    wDet: 9112,
    ekBytes: 3401,
    dkBytes: 3465,
    ctBytes: 5625,
    msgBytes: 16,
    saltBytes: 16,
    seedBytes: 32,
    ssBytes: 32
  }),
  192: Object.freeze({
    level: 3,
    name: 'pi-HQC-192',
    paramId: 0x03,
    n: 59083,
    nBytes: 7386,
    nU32: 1847,           // ceil(59083 / 32)
    lastU32Mask: 0x000007ff, // (1 << (59083 & 31)) - 1
    n1: 48,
    kRs: 24,
    delta: 12,
    mRm: 5,
    n2: 640,
    nCode: 30720,
    nCodeBytes: 3840,
    nCodeU32: 960,
    w: 101,
    wr: 101,
    we: 202,
    wDet: 20604,
    ekBytes: 7418,
    dkBytes: 7482,
    ctBytes: 11242,
    msgBytes: 24,
    saltBytes: 16,
    seedBytes: 32,
    ssBytes: 32
  }),
  256: Object.freeze({
    level: 5,
    name: 'pi-HQC-256',
    paramId: 0x05,
    n: 98869,
    nBytes: 12359,
    nU32: 3090,           // ceil(98869 / 32)
    lastU32Mask: 0x001fffff, // (1 << (98869 & 31)) - 1
    n1: 70,
    kRs: 32,
    delta: 19,
    mRm: 5,
    n2: 640,
    nCode: 44800,
    nCodeBytes: 5600,
    nCodeU32: 1400,
    w: 132,
    wr: 132,
    we: 264,
    wDet: 35112,
    ekBytes: 12391,
    dkBytes: 12455,
    ctBytes: 17975,
    msgBytes: 32,
    saltBytes: 16,
    seedBytes: 32,
    ssBytes: 32
  })
});

function getPiHqcParams(level) {
  if (level === 128 || level === 1 || level === 'pi-HQC-128') return PIHQC_PARAMS[128];
  if (level === 192 || level === 3 || level === 'pi-HQC-192') return PIHQC_PARAMS[192];
  if (level === 256 || level === 5 || level === 'pi-HQC-256') return PIHQC_PARAMS[256];
  throw new Error(`Unsupported pi-HQC level: ${level}`);
}

// GF(256) with p(x) = x^8 + x^4 + x^3 + x^2 + 1 (0x11D), alpha = 2
const GF_EXP = new Uint8Array([
  0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80,
  0x1d, 0x3a, 0x74, 0xe8, 0xcd, 0x87, 0x13, 0x26,
  0x4c, 0x98, 0x2d, 0x5a, 0xb4, 0x75, 0xea, 0xc9,
  0x8f, 0x03, 0x06, 0x0c, 0x18, 0x30, 0x60, 0xc0,
  0x9d, 0x27, 0x4e, 0x9c, 0x25, 0x4a, 0x94, 0x35,
  0x6a, 0xd4, 0xb5, 0x77, 0xee, 0xc1, 0x9f, 0x23,
  0x46, 0x8c, 0x05, 0x0a, 0x14, 0x28, 0x50, 0xa0,
  0x5d, 0xba, 0x69, 0xd2, 0xb9, 0x6f, 0xde, 0xa1,
  0x5f, 0xbe, 0x61, 0xc2, 0x99, 0x2f, 0x5e, 0xbc,
  0x65, 0xca, 0x89, 0x0f, 0x1e, 0x3c, 0x78, 0xf0,
  0xfd, 0xe7, 0xd3, 0xbb, 0x6b, 0xd6, 0xb1, 0x7f,
  0xfe, 0xe1, 0xdf, 0xa3, 0x5b, 0xb6, 0x71, 0xe2,
  0xd9, 0xaf, 0x43, 0x86, 0x11, 0x22, 0x44, 0x88,
  0x0d, 0x1a, 0x34, 0x68, 0xd0, 0xbd, 0x67, 0xce,
  0x81, 0x1f, 0x3e, 0x7c, 0xf8, 0xed, 0xc7, 0x93,
  0x3b, 0x76, 0xec, 0xc5, 0x97, 0x33, 0x66, 0xcc,
  0x85, 0x17, 0x2e, 0x5c, 0xb8, 0x6d, 0xda, 0xa9,
  0x4f, 0x9e, 0x21, 0x42, 0x84, 0x15, 0x2a, 0x54,
  0xa8, 0x4d, 0x9a, 0x29, 0x52, 0xa4, 0x55, 0xaa,
  0x49, 0x92, 0x39, 0x72, 0xe4, 0xd5, 0xb7, 0x73,
  0xe6, 0xd1, 0xbf, 0x63, 0xc6, 0x91, 0x3f, 0x7e,
  0xfc, 0xe5, 0xd7, 0xb3, 0x7b, 0xf6, 0xf1, 0xff,
  0xe3, 0xdb, 0xab, 0x4b, 0x96, 0x31, 0x62, 0xc4,
  0x95, 0x37, 0x6e, 0xdc, 0xa5, 0x57, 0xae, 0x41,
  0x82, 0x19, 0x32, 0x64, 0xc8, 0x8d, 0x07, 0x0e,
  0x1c, 0x38, 0x70, 0xe0, 0xdd, 0xa7, 0x53, 0xa6,
  0x51, 0xa2, 0x59, 0xb2, 0x79, 0xf2, 0xf9, 0xef,
  0xc3, 0x9b, 0x2b, 0x56, 0xac, 0x45, 0x8a, 0x09,
  0x12, 0x24, 0x48, 0x90, 0x3d, 0x7a, 0xf4, 0xf5,
  0xf7, 0xf3, 0xfb, 0xeb, 0xcb, 0x8b, 0x0b, 0x16,
  0x2c, 0x58, 0xb0, 0x7d, 0xfa, 0xe9, 0xcf, 0x83,
  0x1b, 0x36, 0x6c, 0xd8, 0xad, 0x47, 0x8e
]);

const RS_GEN = {
  1: new Uint8Array([120, 252, 175, 132, 170, 167, 147, 130, 51, 34, 193, 136, 1]),
  3: new Uint8Array([
    193, 108, 199, 208, 173, 79, 45, 133, 251, 125, 44, 167, 198,
    150, 174, 252, 218, 8, 197, 195, 20, 33, 197, 244, 1
  ]),
  5: new Uint8Array([
    245, 175, 87, 114, 20, 76, 222, 81, 234, 25, 47, 250, 50,
    205, 90, 195, 250, 218, 33, 153, 134, 93, 204, 185, 240, 39,
    227, 220, 61, 105, 136, 108, 190, 235, 247, 212, 37, 230, 1
  ])
};

function gf256Mul(a, b) {
  let r = 0;
  let aa = a & 0xff;
  let bb = b & 0xff;
  for (let i = 0; i < 8; i++) {
    const mask = -(bb & 1) & 0xff;
    r ^= aa & mask;
    const hi = -(aa >>> 7) & 0xff;
    aa = ((aa << 1) ^ (0x1d & hi)) & 0xff;
    bb >>>= 1;
  }
  return r;
}

function gf256Inv(a) {
  const a2 = gf256Mul(a, a);
  const a4 = gf256Mul(a2, a2);
  const a8 = gf256Mul(a4, a4);
  const a16 = gf256Mul(a8, a8);
  const a32 = gf256Mul(a16, a16);
  const a64 = gf256Mul(a32, a32);
  const a128 = gf256Mul(a64, a64);
  const p1 = gf256Mul(gf256Mul(a2, a4), gf256Mul(a8, a16));
  const p2 = gf256Mul(gf256Mul(a32, a64), a128);
  return gf256Mul(p1, p2);
}

function rsEncode(msg, p) {
  const g = RS_GEN[p.level];
  const gdeg = 2 * p.delta;
  const k = p.kRs;
  const cdw = new Uint8Array(p.n1);
  cdw.set(msg, gdeg);
  for (let i = k - 1; i >= 0; i--) {
    const gate = msg[i] ^ cdw[gdeg - 1];
    for (let j = gdeg - 1; j > 0; j--) {
      cdw[j] = cdw[j - 1] ^ gf256Mul(gate, g[j]);
    }
    cdw[0] = gf256Mul(gate, g[0]);
  }
  return cdw;
}

function rsDecode(rcv, p) {
  const n1 = p.n1;
  const delta = p.delta;
  const twoDelta = 2 * delta;
  const k = p.kRs;

  const y = new Uint8Array(rcv);
  const syn = new Uint8Array(twoDelta);
  const sigma = new Uint8Array(twoDelta + 1);
  const B = new Uint8Array(twoDelta + 1);
  const T = new Uint8Array(twoDelta + 1);
  const omega = new Uint8Array(delta);

  // 1. Syndromes
  for (let j = 0; j < twoDelta; j++) {
    const x = GF_EXP[j + 1];
    let acc = 0;
    for (let t = n1 - 1; t >= 0; t--) {
      acc = gf256Mul(acc, x) ^ y[t];
    }
    syn[j] = acc;
  }

  // 2. Berlekamp-Massey (portable JS functional reference; constant-time C11 implementation in libpihqc.a)
  sigma[0] = 1;
  B[1] = 1;
  let L = 0;
  let b = 1;

  for (let r = 0; r < twoDelta; r++) {
    let d = syn[r];
    for (let i = 1; i <= r; i++) {
      d ^= gf256Mul(sigma[i], syn[r - i]);
    }
    T.set(sigma);
    const coef = gf256Mul(d, gf256Inv(b));
    for (let i = 0; i <= twoDelta; i++) {
      sigma[i] ^= gf256Mul(coef, B[i]);
    }
    const upd = d !== 0 && 2 * L <= r;
    const upd8 = upd ? 0xff : 0x00;
    const inv8 = upd8 ^ 0xff;
    if (upd) {
      L = r + 1 - L;
      b = d;
    }
    for (let i = twoDelta; i >= 1; i--) {
      B[i] = (B[i - 1] & inv8) | (T[i - 1] & upd8);
    }
    B[0] = 0;
  }

  // 3. Error evaluator omega(z)
  for (let idx = 0; idx < delta; idx++) {
    let acc = 0;
    for (let i = 0; i <= idx; i++) {
      acc ^= gf256Mul(sigma[i], syn[idx - i]);
    }
    omega[idx] = acc;
  }

  // 4. Chien search + Forney error correction
  const maxOdd = (delta & 1) ? delta : delta - 1;
  for (let t = 0; t < n1; t++) {
    const invIdx = t === 0 ? 0 : 255 - t;
    const z = GF_EXP[invIdx];
    const z2 = gf256Mul(z, z);

    let val = sigma[delta];
    for (let i = delta - 1; i >= 0; i--) {
      val = gf256Mul(val, z) ^ sigma[i];
    }

    let num = omega[delta - 1];
    for (let i = delta - 2; i >= 0; i--) {
      num = gf256Mul(num, z) ^ omega[i];
    }

    let den = sigma[maxOdd];
    for (let i = maxOdd - 2; i >= 1; i -= 2) {
      den = gf256Mul(den, z2) ^ sigma[i];
    }

    const errVal = gf256Mul(num, gf256Inv(den));
    if (val === 0) {
      y[t] ^= errVal;
    }
  }

  return y.slice(twoDelta, twoDelta + k);
}

// RM(1, 7)^5 encoder & exact FWHT ML decoder (20 Uint32 words = 640 bits per byte)
function rm5EncodeByte(outU32, off, msgByte) {
  const m0 = -((msgByte >>> 0) & 1);
  const m1 = -((msgByte >>> 1) & 1);
  const m2 = -((msgByte >>> 2) & 1);
  const m3 = -((msgByte >>> 3) & 1);
  const m4 = -((msgByte >>> 4) & 1);
  const m5 = -((msgByte >>> 5) & 1);
  const m6 = -((msgByte >>> 6) & 1);
  const m7 = -((msgByte >>> 7) & 1);

  const u0 =
    ((0xaaaaaaaa & m0) ^
      (0xcccccccc & m1) ^
      (0xf0f0f0f0 & m2) ^
      (0xff00ff00 & m3) ^
      (0xffff0000 & m4) ^
      m7) >>> 0;
  const u1 = (u0 ^ m5) >>> 0;
  const u2 = (u0 ^ m6) >>> 0;
  const u3 = (u1 ^ m6) >>> 0;

  for (let r = 0; r < 5; r++) {
    const base = off + r * 4;
    outU32[base] = u0;
    outU32[base + 1] = u1;
    outU32[base + 2] = u2;
    outU32[base + 3] = u3;
  }
}

const _rmFwhtBuf = new Int32Array(128);

export function rmDecodeBlock(inU32, off, m) {
  const w = _rmFwhtBuf;
  for (let q = 0; q < 4; q++) {
    const baseBit = q << 5;
    for (let j = 0; j < 32; j++) {
      let ones = 0;
      for (let r = 0; r < m; r++) {
        ones += (inU32[off + r * 4 + q] >>> j) & 1;
      }
      w[baseBit + j] = m - 2 * ones;
    }
  }

  for (let h = 1; h < 128; h <<= 1) {
    const step = h << 1;
    for (let i = 0; i < 128; i += step) {
      for (let j = i; j < i + h; j++) {
        const x = w[j];
        const y = w[j + h];
        w[j] = x + y;
        w[j + h] = x - y;
      }
    }
  }

  let bestU = 0;
  let bestC = w[0] < 0 ? 1 : 0;
  let bestAbs = w[0] < 0 ? -w[0] : w[0];
  for (let u = 1; u < 128; u++) {
    const v = w[u];
    const curAbs = v < 0 ? -v : v;
    if (curAbs > bestAbs) {
      bestAbs = curAbs;
      bestU = u;
      bestC = v < 0 ? 1 : 0;
    }
  }
  return (bestU | (bestC << 7)) & 0xff;
}

function codeEncode(msg, p) {
  const rsCdw = rsEncode(msg, p);
  const out = new Uint32Array(p.nCodeU32);
  for (let i = 0; i < p.n1; i++) {
    rm5EncodeByte(out, i * 20, rsCdw[i]);
  }
  return out;
}

function codeDecode(inCode, p) {
  const rsRcv = new Uint8Array(p.n1);
  for (let i = 0; i < p.n1; i++) {
    rsRcv[i] = rmDecodeBlock(inCode, i * 20, p.mRm);
  }
  return rsDecode(rsRcv, p);
}

// Polynomial bit-vector utilities (little-endian Uint32Array, exact C11 layout)
function polyFromBytes(bytes, off, p) {
  const out = new Uint32Array(p.nU32);
  const full = p.nBytes >>> 2;
  const rem = p.nBytes & 3;
  for (let i = 0; i < full; i++) {
    out[i] = readU32LE(bytes, off + (i << 2));
  }
  if (rem > 0) {
    let last = 0;
    const base = off + (full << 2);
    for (let b = 0; b < rem; b++) {
      last |= bytes[base + b] << (8 * b);
    }
    out[full] = last >>> 0;
  }
  out[p.nU32 - 1] &= p.lastU32Mask;
  return out;
}

function polyToBytes(poly, p) {
  const out = new Uint8Array(p.nBytes);
  const full = p.nBytes >>> 2;
  const rem = p.nBytes & 3;
  for (let i = 0; i < full; i++) {
    let v = poly[i];
    if (i === p.nU32 - 1) v &= p.lastU32Mask;
    writeU32LE(out, i << 2, v);
  }
  if (rem > 0) {
    const last = poly[full] & p.lastU32Mask;
    const base = full << 2;
    for (let b = 0; b < rem; b++) {
      out[base + b] = (last >>> (8 * b)) & 0xff;
    }
  }
  return out;
}

function codeFromBytes(bytes, off, p) {
  const out = new Uint32Array(p.nCodeU32);
  for (let i = 0; i < p.nCodeU32; i++) {
    out[i] = readU32LE(bytes, off + (i << 2));
  }
  return out;
}

function codeToBytes(code, p) {
  const out = new Uint8Array(p.nCodeBytes);
  for (let i = 0; i < p.nCodeU32; i++) {
    writeU32LE(out, i << 2, code[i]);
  }
  return out;
}

function polyXor(a, b) {
  const out = new Uint32Array(a.length);
  for (let i = 0; i < a.length; i++) {
    out[i] = (a[i] ^ b[i]) >>> 0;
  }
  return out;
}

// Fast bit-exact GF(2)[X]/(X^n - 1) multiplication via sparse support shifts
// Matches C11 Karatsuba pihqc_gf2x_mul to the exact bit while running < 0.5 ms in JS.
export function gf2xMulBySupport(densePoly, support, n, nU32, lastU32Mask) {
  const prod = new Uint32Array(2 * nU32 + 2);
  for (let k = 0; k < support.length; k++) {
    const s = support[k];
    const sw = s >>> 5;
    const sb = s & 31;
    if (sb === 0) {
      for (let i = 0; i < nU32; i++) {
        prod[i + sw] ^= densePoly[i];
      }
    } else {
      const rb = 32 - sb;
      let carry = 0;
      for (let i = 0; i < nU32; i++) {
        const v = densePoly[i];
        prod[i + sw] ^= (v << sb) | carry;
        carry = v >>> rb;
      }
      prod[nU32 + sw] ^= carry;
    }
  }

  const out = new Uint32Array(nU32);
  const q = n >>> 5;
  const r = n & 31;
  if (r === 0) {
    for (let i = 0; i < nU32; i++) {
      out[i] = (prod[i] ^ prod[i + q]) >>> 0;
    }
  } else {
    const rInv = 32 - r;
    for (let i = 0; i < nU32; i++) {
      const hi = (prod[i + q] >>> r) | (prod[i + q + 1] << rInv);
      out[i] = (prod[i] ^ hi) >>> 0;
    }
  }
  out[nU32 - 1] = (out[nU32 - 1] & lastU32Mask) >>> 0;
  return out;
}

function supportToPoly(support, nU32) {
  const poly = new Uint32Array(nU32);
  for (let i = 0; i < support.length; i++) {
    const idx = support[i];
    poly[idx >>> 5] |= (1 << (idx & 31)) >>> 0;
  }
  return poly;
}

// Exact Sendrier fixed-weight sampler matching C11 gf2x.c lines 217-264
function mulHighU64U32(rLo, rHi, range) {
  // rLo, rHi < 2^32, range <= 98869 < 2^17 => all products < 2^49 < 2^53 (exact IEEE-754)
  const lo = rLo * range;
  const hi = rHi * range;
  const sum = hi + Math.floor(lo / 4294967296);
  return Math.floor(sum / 4294967296) >>> 0;
}

function sampleFixedWeightSupport(xof, n, weight) {
  const randBytes = xof.squeeze(weight * 8);
  const support = new Uint32Array(weight);
  for (let i = 0; i < weight; i++) {
    const rLo = readU32LE(randBytes, i * 8);
    const rHi = readU32LE(randBytes, i * 8 + 4);
    support[i] = (i + mulHighU64U32(rLo, rHi, n - i)) >>> 0;
  }
  for (let i = weight - 1; i >= 0; i--) {
    let found = 0;
    const si = support[i];
    for (let j = i + 1; j < weight; j++) {
      if (support[j] === si) found = 1;
    }
    if (found) support[i] = i;
  }
  return support;
}

// Exact unbiased Lemire 32-bit rejection-sampled partial Fisher-Yates (0.0 TV bias)
export function samplePermUnbiased(xof, n, nCode) {
  const pool = new Uint32Array(n);
  for (let i = 0; i < n; i++) pool[i] = i;

  const buf = new Uint8Array(544);
  let pos = 544;

  function nextU32() {
    if (pos >= 544) {
      xof.squeezeInto(buf, 0, 544);
      pos = 0;
    }
    const v =
      (buf[pos] |
        (buf[pos + 1] << 8) |
        (buf[pos + 2] << 16) |
        (buf[pos + 3] << 24)) >>> 0;
    pos += 4;
    return v;
  }

  for (let i = 0; i < nCode; i++) {
    const range = n - i;
    let x = nextU32();
    let l = Math.imul(x, range) >>> 0;
    if (l < range) {
      const t = (4294967296 - range) % range;
      while (l < t) {
        x = nextU32();
        l = Math.imul(x, range) >>> 0;
      }
    }
    const offset = Math.floor((x * range) / 4294967296);
    const j = i + offset;
    const tmp = pool[i];
    pool[i] = pool[j];
    pool[j] = tmp;
  }

  return pool.subarray(0, nCode);
}

function applyPermTrunc(inPoly, perm, nCode) {
  const nCodeU32 = nCode >>> 5;
  const out = new Uint32Array(nCodeU32);
  for (let w = 0; w < nCodeU32; w++) {
    let acc = 0;
    const base = w << 5;
    for (let b = 0; b < 32; b++) {
      const idx = perm[base + b];
      const bit = (inPoly[idx >>> 5] >>> (idx & 31)) & 1;
      acc |= bit << b;
    }
    out[w] = acc >>> 0;
  }
  return out;
}

// pi-HQC Domain-Separated XOF / Hash Helpers
const TAG_H = asciiBytes('h');
const TAG_SK = asciiBytes('sk');
const TAG_NOISE = asciiBytes('noise');
const TAG_PERM = asciiBytes('perm');
const TAG_KEY = asciiBytes('key');
const TAG_REJ = asciiBytes('rej');

function pihqcExpandH(seedEk, p) {
  const xof = createShake256();
  xof.absorb(TAG_H).absorbByte(p.paramId).absorb(seedEk).finalize();
  const hBytes = xof.squeeze(p.nBytes);
  return polyFromBytes(hBytes, 0, p);
}

function pihqcExpandSk(seedDk, p) {
  const xof = createShake256();
  xof.absorb(TAG_SK).absorbByte(p.paramId).absorb(seedDk).finalize();
  const suppX = sampleFixedWeightSupport(xof, p.n, p.w);
  const suppY = sampleFixedWeightSupport(xof, p.n, p.w);
  return {
    suppX,
    suppY,
    x: supportToPoly(suppX, p.nU32),
    y: supportToPoly(suppY, p.nU32)
  };
}

function pihqcExpandNoise(msg, ek, salt, p) {
  const xof = createShake256();
  xof.absorb(TAG_NOISE).absorbByte(p.paramId).absorb(msg).absorb(ek).absorb(salt).finalize();
  const suppR1 = sampleFixedWeightSupport(xof, p.n, p.wr);
  const suppR2 = sampleFixedWeightSupport(xof, p.n, p.wr);
  const suppE = sampleFixedWeightSupport(xof, p.n, p.we);
  return {
    suppR1,
    suppR2,
    suppE,
    r1: supportToPoly(suppR1, p.nU32),
    r2: supportToPoly(suppR2, p.nU32),
    e: supportToPoly(suppE, p.nU32)
  };
}

function pihqcDerivePerm(uBytes, salt, ek, p) {
  const xof = createShake256();
  xof.absorb(TAG_PERM).absorbByte(p.paramId).absorb(uBytes).absorb(salt).absorb(ek).finalize();
  return samplePermUnbiased(xof, p.n, p.nCode);
}

function pihqcDeriveKeyOk(msg, uBytes, vBytes, salt, p) {
  const h = createSha3_512();
  h.absorb(TAG_KEY).absorbByte(p.paramId).absorb(msg).absorb(uBytes).absorb(vBytes).absorb(salt).finalize();
  return h.squeeze(32);
}

function pihqcDeriveKeyRej(skRej, uBytes, vBytes, salt, p) {
  const h = createSha3_512();
  h.absorb(TAG_REJ).absorbByte(p.paramId).absorb(skRej).absorb(uBytes).absorb(vBytes).absorb(salt).finalize();
  return h.squeeze(32);
}

export function pihqcKeyGenDerand(level, coinsKg) {
  const p = getPiHqcParams(level);
  if (coinsKg.length !== 96) throw new Error('coinsKg must be 96 bytes');
  const seedEk = coinsKg.subarray(0, 32);
  const seedDk = coinsKg.subarray(32, 64);
  const skRej = coinsKg.subarray(64, 96);

  const h = pihqcExpandH(seedEk, p);
  const { x, suppY } = pihqcExpandSk(seedDk, p);
  const hy = gf2xMulBySupport(h, suppY, p.n, p.nU32, p.lastU32Mask);
  const s = polyXor(x, hy);

  const ek = new Uint8Array(p.ekBytes);
  ek.set(seedEk, 0);
  ek.set(polyToBytes(s, p), 32);

  const dk = new Uint8Array(p.dkBytes);
  dk.set(seedDk, 0);
  dk.set(skRej, 32);
  dk.set(ek, 64);
  return { ek, dk };
}

export function pihqcKeyGen(level) {
  return pihqcKeyGenDerand(level, randomBytes(96));
}

export function pihqcEncapsDerand(level, ek, coinsEnc) {
  const p = getPiHqcParams(level);
  if (ek.length !== p.ekBytes) throw new Error(`Invalid ek length for ${p.name}`);
  if (coinsEnc.length !== p.msgBytes + p.saltBytes) throw new Error('Invalid coinsEnc length');

  const msg = coinsEnc.subarray(0, p.msgBytes);
  const salt = coinsEnc.subarray(p.msgBytes, p.msgBytes + p.saltBytes);
  const seedEk = ek.subarray(0, 32);

  const h = pihqcExpandH(seedEk, p);
  const s = polyFromBytes(ek, 32, p);
  const { r1, suppR2, e } = pihqcExpandNoise(msg, ek, salt, p);

  const hr2 = gf2xMulBySupport(h, suppR2, p.n, p.nU32, p.lastU32Mask);
  const u = polyXor(r1, hr2);
  const uBytes = polyToBytes(u, p);

  const perm = pihqcDerivePerm(uBytes, salt, ek, p);

  const sr2 = gf2xMulBySupport(s, suppR2, p.n, p.nU32, p.lastU32Mask);
  const vRaw = polyXor(sr2, e);
  const vPerm = applyPermTrunc(vRaw, perm, p.nCode);
  const cw = codeEncode(msg, p);
  const v = polyXor(cw, vPerm);
  const vBytes = codeToBytes(v, p);

  const ct = new Uint8Array(p.ctBytes);
  ct.set(uBytes, 0);
  ct.set(vBytes, p.nBytes);
  ct.set(salt, p.nBytes + p.nCodeBytes);

  const ss = pihqcDeriveKeyOk(msg, uBytes, vBytes, salt, p);
  return { ct, ss };
}

export function pihqcEncaps(level, ek) {
  const p = getPiHqcParams(level);
  return pihqcEncapsDerand(level, ek, randomBytes(p.msgBytes + p.saltBytes));
}

export function pihqcDecaps(level, ct, dk) {
  const p = getPiHqcParams(level);
  if (ct.length !== p.ctBytes) throw new Error(`Invalid ct length for ${p.name}`);
  if (dk.length !== p.dkBytes) throw new Error(`Invalid dk length for ${p.name}`);

  const seedDk = dk.subarray(0, 32);
  const skRej = dk.subarray(32, 64);
  const ek = dk.subarray(64, 64 + p.ekBytes);
  const seedEk = ek.subarray(0, 32);

  const uBytes = ct.subarray(0, p.nBytes);
  const vBytes = ct.subarray(p.nBytes, p.nBytes + p.nCodeBytes);
  const salt = ct.subarray(p.nBytes + p.nCodeBytes, p.ctBytes);

  const h = pihqcExpandH(seedEk, p);
  const s = polyFromBytes(ek, 32, p);
  const { suppY } = pihqcExpandSk(seedDk, p);
  const u = polyFromBytes(uBytes, 0, p);
  const v = codeFromBytes(vBytes, 0, p);

  const perm = pihqcDerivePerm(uBytes, salt, ek, p);

  const uy = gf2xMulBySupport(u, suppY, p.n, p.nU32, p.lastU32Mask);
  const piUy = applyPermTrunc(uy, perm, p.nCode);
  const yDec = polyXor(v, piUy);
  const mPrime = codeDecode(yDec, p);

  // Fujisaki-Okamoto re-encryption (portable JS functional reference; constant-time C11 implementation in libpihqc.a)
  const { r1: r1p, suppR2: suppR2p, e: ep } = pihqcExpandNoise(mPrime, ek, salt, p);
  const hr2p = gf2xMulBySupport(h, suppR2p, p.n, p.nU32, p.lastU32Mask);
  const up = polyXor(r1p, hr2p);
  const upBytes = polyToBytes(up, p);

  const sr2p = gf2xMulBySupport(s, suppR2p, p.n, p.nU32, p.lastU32Mask);
  const vpRaw = polyXor(sr2p, ep);
  const vpPerm = applyPermTrunc(vpRaw, perm, p.nCode);
  const cwp = codeEncode(mPrime, p);
  const vp = polyXor(cwp, vpPerm);
  const vpBytes = codeToBytes(vp, p);

  const ok = ctMemEq(upBytes, uBytes) && ctMemEq(vpBytes, vBytes);
  const kOk = pihqcDeriveKeyOk(mPrime, uBytes, vBytes, salt, p);
  const kRej = pihqcDeriveKeyRej(skRej, uBytes, vBytes, salt, p);
  return ctSelectBytes(kOk, kRej, ok);
}

// ---------------------------------------------------------------------------
// 3. RFC 7748 X25519 (Branchless 16-Limb Float64Array Montgomery Ladder)
// ---------------------------------------------------------------------------

const X25519_BASEPOINT = new Uint8Array(32);
X25519_BASEPOINT[0] = 9;

function x25519Gf(init) {
  const r = new Float64Array(16);
  if (init) {
    for (let i = 0; i < init.length; i++) r[i] = init[i];
  }
  return r;
}

const X25519_121665 = x25519Gf([0xdb41, 1]);

function x25519Carry(o) {
  for (let i = 0; i < 16; i++) {
    o[i] += 65536;
    const c = Math.floor(o[i] / 65536);
    if (i < 15) {
      o[i + 1] += c - 1;
    } else {
      o[0] += 38 * (c - 1);
    }
    o[i] -= c * 65536;
  }
}

function x25519Cswap(p, q, swapBit) {
  // Pure branchless arithmetic swap for swapBit in {0, 1} (zero secret-dependent `if`)
  for (let i = 0; i < 16; i++) {
    const t = swapBit * (p[i] - q[i]);
    p[i] -= t;
    q[i] += t;
  }
}

function x25519Unpack(o, n) {
  for (let i = 0; i < 16; i++) {
    o[i] = n[2 * i] + (n[2 * i + 1] << 8);
  }
  o[15] &= 0x7fff;
}

function x25519Pack(o, n) {
  const m = x25519Gf();
  const t = x25519Gf();
  for (let i = 0; i < 16; i++) t[i] = n[i];
  x25519Carry(t);
  x25519Carry(t);
  x25519Carry(t);
  for (let j = 0; j < 2; j++) {
    m[0] = t[0] - 0xffed;
    for (let i = 1; i < 15; i++) {
      m[i] = t[i] - 0xffff - ((m[i - 1] >> 16) & 1);
      m[i - 1] &= 0xffff;
    }
    m[15] = t[15] - 0x7fff - ((m[14] >> 16) & 1);
    const borrow = (m[15] >> 16) & 1;
    m[14] &= 0xffff;
    x25519Cswap(t, m, 1 - borrow);
  }
  for (let i = 0; i < 16; i++) {
    o[2 * i] = t[i] & 0xff;
    o[2 * i + 1] = t[i] >> 8;
  }
}

function x25519Add(o, a, b) {
  for (let i = 0; i < 16; i++) o[i] = a[i] + b[i];
}

function x25519Sub(o, a, b) {
  for (let i = 0; i < 16; i++) o[i] = a[i] - b[i];
}

function x25519Mul(o, a, b) {
  const t = new Float64Array(31);
  for (let i = 0; i < 16; i++) {
    const ai = a[i];
    for (let j = 0; j < 16; j++) {
      t[i + j] += ai * b[j];
    }
  }
  for (let i = 0; i < 15; i++) {
    t[i] += 38 * t[i + 16];
  }
  for (let i = 0; i < 16; i++) o[i] = t[i];
  x25519Carry(o);
  x25519Carry(o);
}

function x25519Sqr(o, a) {
  x25519Mul(o, a, a);
}

function x25519Inv(o, z) {
  const c = x25519Gf();
  for (let i = 0; i < 16; i++) c[i] = z[i];
  // Fixed exponentiation chain for z^(2^255 - 21) mod (2^255 - 19)
  for (let bit = 253; bit >= 0; bit--) {
    x25519Sqr(c, c);
    if (bit !== 2 && bit !== 4) x25519Mul(c, c, z);
  }
  for (let i = 0; i < 16; i++) o[i] = c[i];
}

export function x25519ScalarMult(scalarBytes, uBytes) {
  if (scalarBytes.length !== 32 || uBytes.length !== 32) {
    throw new Error('X25519 inputs must be 32 bytes');
  }
  const z = new Uint8Array(32);
  z.set(scalarBytes);
  z[0] &= 248;
  z[31] = (z[31] & 127) | 64;

  const x = x25519Gf();
  x25519Unpack(x, uBytes);

  const a = x25519Gf([1]);
  const b = x25519Gf();
  for (let i = 0; i < 16; i++) b[i] = x[i];
  const c = x25519Gf();
  const d = x25519Gf([1]);
  const e = x25519Gf();
  const f = x25519Gf();
  let swap = 0;

  for (let i = 254; i >= 0; i--) {
    const r = (z[i >>> 3] >>> (i & 7)) & 1;
    swap ^= r;
    x25519Cswap(a, b, swap);
    x25519Cswap(c, d, swap);
    swap = r;

    x25519Add(e, a, c);
    x25519Sub(a, a, c);
    x25519Add(c, b, d);
    x25519Sub(b, b, d);
    x25519Sqr(d, e);
    x25519Sqr(f, a);
    x25519Mul(a, c, a);
    x25519Mul(c, b, e);
    x25519Add(e, a, c);
    x25519Sub(a, a, c);
    x25519Sqr(b, a);
    x25519Sub(c, d, f);
    x25519Mul(a, c, X25519_121665);
    x25519Add(a, a, d);
    x25519Mul(c, c, a);
    x25519Mul(a, d, f);
    x25519Mul(d, b, x);
    x25519Sqr(b, e);
  }
  x25519Cswap(a, b, swap);
  x25519Cswap(c, d, swap);

  x25519Inv(c, c);
  x25519Mul(a, a, c);
  const out = new Uint8Array(32);
  x25519Pack(out, a);
  z.fill(0);
  return out;
}

export function x25519KeyGen() {
  const sk = randomBytes(32);
  const pk = x25519ScalarMult(sk, X25519_BASEPOINT);
  return { pk, sk };
}

export function x25519PublicFromPrivate(sk) {
  return x25519ScalarMult(sk, X25519_BASEPOINT);
}

// ---------------------------------------------------------------------------
// 4. NIST FIPS 203 ML-KEM-1024 (Pure JS, Matching OpenSSL 4.1.0 Byte-for-Byte)
// ---------------------------------------------------------------------------

const MLKEM_Q = 3329;
const MLKEM_K = 4; // ML-KEM-1024
const MLKEM_DU = 11;
const MLKEM_DV = 5;

function bitRev7(x) {
  let r = 0;
  for (let i = 0; i < 7; i++) {
    r = (r << 1) | ((x >>> i) & 1);
  }
  return r;
}

function powModQ(base, exp) {
  let res = 1;
  let b = base % MLKEM_Q;
  let e = exp;
  while (e > 0) {
    if (e & 1) res = (res * b) % MLKEM_Q;
    b = (b * b) % MLKEM_Q;
    e >>>= 1;
  }
  return res;
}

const MLKEM_ZETAS = new Int32Array(128);
const MLKEM_GAMMAS = new Int32Array(128);
for (let i = 0; i < 128; i++) {
  const br = bitRev7(i);
  MLKEM_ZETAS[i] = powModQ(17, br);
  MLKEM_GAMMAS[i] = powModQ(17, 2 * br + 1);
}

function mlkemNtt(poly) {
  const f = new Int32Array(poly);
  let i = 1;
  for (let len = 128; len >= 2; len >>>= 1) {
    for (let start = 0; start < 256; start += 2 * len) {
      const zeta = MLKEM_ZETAS[i++];
      for (let j = start; j < start + len; j++) {
        const t = (zeta * f[j + len]) % MLKEM_Q;
        let d = f[j] - t;
        if (d < 0) d += MLKEM_Q;
        f[j + len] = d;
        let s = f[j] + t;
        if (s >= MLKEM_Q) s -= MLKEM_Q;
        f[j] = s;
      }
    }
  }
  return f;
}

function mlkemInvNtt(poly) {
  const f = new Int32Array(poly);
  let i = 127;
  for (let len = 2; len <= 128; len <<= 1) {
    for (let start = 0; start < 256; start += 2 * len) {
      const zeta = MLKEM_ZETAS[i--];
      for (let j = start; j < start + len; j++) {
        const t = f[j];
        let s = t + f[j + len];
        if (s >= MLKEM_Q) s -= MLKEM_Q;
        f[j] = s;
        let d = f[j + len] - t;
        if (d < 0) d += MLKEM_Q;
        f[j + len] = (zeta * d) % MLKEM_Q;
      }
    }
  }
  // Multiply by 128^-1 mod 3329 = 3303
  for (let j = 0; j < 256; j++) {
    f[j] = (f[j] * 3303) % MLKEM_Q;
  }
  return f;
}

function mlkemMulAddNtt(acc, a, b) {
  for (let i = 0; i < 128; i++) {
    const i2 = i << 1;
    const a0 = a[i2], a1 = a[i2 + 1];
    const b0 = b[i2], b1 = b[i2 + 1];
    const gamma = MLKEM_GAMMAS[i];
    const c0 = (a0 * b0 + ((a1 * b1) % MLKEM_Q) * gamma) % MLKEM_Q;
    const c1 = (a0 * b1 + a1 * b0) % MLKEM_Q;
    acc[i2] = (acc[i2] + c0) % MLKEM_Q;
    acc[i2 + 1] = (acc[i2 + 1] + c1) % MLKEM_Q;
  }
}

function mlkemPolyAdd(a, b) {
  const out = new Int32Array(256);
  for (let i = 0; i < 256; i++) {
    let s = a[i] + b[i];
    if (s >= MLKEM_Q) s -= MLKEM_Q;
    out[i] = s;
  }
  return out;
}

function mlkemPolySub(a, b) {
  const out = new Int32Array(256);
  for (let i = 0; i < 256; i++) {
    let d = a[i] - b[i];
    if (d < 0) d += MLKEM_Q;
    out[i] = d;
  }
  return out;
}

function mlkemSampleNtt(rho, byte1, byte2) {
  const xof = createShake128();
  xof.absorb(rho).absorbByte(byte1).absorbByte(byte2).finalize();
  const poly = new Int32Array(256);
  const buf = new Uint8Array(168);
  let pos = 168;
  let j = 0;
  while (j < 256) {
    if (pos + 3 > 168) {
      xof.squeezeInto(buf, 0, 168);
      pos = 0;
    }
    const b0 = buf[pos++];
    const b1 = buf[pos++];
    const b2 = buf[pos++];
    const d1 = b0 | ((b1 & 0x0f) << 8);
    const d2 = (b1 >>> 4) | (b2 << 4);
    if (d1 < MLKEM_Q) poly[j++] = d1;
    if (d2 < MLKEM_Q && j < 256) poly[j++] = d2;
  }
  return poly;
}

function mlkemSampleCbd2(seed, nonce) {
  const xof = createShake256();
  xof.absorb(seed).absorbByte(nonce).finalize();
  const bytes = xof.squeeze(128);
  const poly = new Int32Array(256);
  for (let i = 0; i < 128; i++) {
    const b = bytes[i];
    const x0 = (b & 1) + ((b >>> 1) & 1);
    const y0 = ((b >>> 2) & 1) + ((b >>> 3) & 1);
    let d0 = x0 - y0;
    if (d0 < 0) d0 += MLKEM_Q;
    poly[2 * i] = d0;

    const x1 = ((b >>> 4) & 1) + ((b >>> 5) & 1);
    const y1 = ((b >>> 6) & 1) + ((b >>> 7) & 1);
    let d1 = x1 - y1;
    if (d1 < 0) d1 += MLKEM_Q;
    poly[2 * i + 1] = d1;
  }
  return poly;
}

function mlkemCompressPoly(poly, d) {
  const out = new Int32Array(256);
  const mask = (1 << d) - 1;
  for (let i = 0; i < 256; i++) {
    out[i] = Math.floor(((poly[i] << d) + 1664) / MLKEM_Q) & mask;
  }
  return out;
}

function mlkemDecompressPoly(poly, d) {
  const out = new Int32Array(256);
  const half = 1 << (d - 1);
  for (let i = 0; i < 256; i++) {
    out[i] = ((poly[i] * MLKEM_Q) + half) >>> d;
  }
  return out;
}

function mlkemByteEncode(poly, d) {
  const out = new Uint8Array(32 * d);
  let bitPos = 0;
  for (let i = 0; i < 256; i++) {
    const v = poly[i];
    for (let b = 0; b < d; b++) {
      if ((v >>> b) & 1) {
        out[bitPos >>> 3] |= 1 << (bitPos & 7);
      }
      bitPos++;
    }
  }
  return out;
}

function mlkemByteDecode(bytes, off, d) {
  const out = new Int32Array(256);
  let bitPos = off * 8;
  for (let i = 0; i < 256; i++) {
    let v = 0;
    for (let b = 0; b < d; b++) {
      const bit = (bytes[bitPos >>> 3] >>> (bitPos & 7)) & 1;
      v |= bit << b;
      bitPos++;
    }
    out[i] = v;
  }
  return out;
}

function mlkemKPkeKeyGen(dSeed) {
  const gIn = new Uint8Array(33);
  gIn.set(dSeed, 0);
  gIn[32] = MLKEM_K; // FIPS 203 domain separation byte k=4
  const gOut = sha3_512(gIn);
  const rho = gOut.subarray(0, 32);
  const sigma = gOut.subarray(32, 64);

  const sHat = [];
  const eHat = [];
  let nonce = 0;
  for (let i = 0; i < MLKEM_K; i++) {
    sHat.push(mlkemNtt(mlkemSampleCbd2(sigma, nonce++)));
  }
  for (let i = 0; i < MLKEM_K; i++) {
    eHat.push(mlkemNtt(mlkemSampleCbd2(sigma, nonce++)));
  }

  const ekPke = new Uint8Array(384 * MLKEM_K + 32);
  const dkPke = new Uint8Array(384 * MLKEM_K);

  for (let i = 0; i < MLKEM_K; i++) {
    const tHatI = new Int32Array(256);
    for (let j = 0; j < MLKEM_K; j++) {
      const aIJ = mlkemSampleNtt(rho, j, i);
      mlkemMulAddNtt(tHatI, aIJ, sHat[j]);
    }
    const tFinal = mlkemPolyAdd(tHatI, eHat[i]);
    ekPke.set(mlkemByteEncode(tFinal, 12), i * 384);
    dkPke.set(mlkemByteEncode(sHat[i], 12), i * 384);
  }
  ekPke.set(rho, 384 * MLKEM_K);
  return { ekPke, dkPke };
}

// FIPS 203 Section 7.2: Encapsulation key type & modulus check (all 1,024 12-bit ints < q = 3329)
export function mlkem1024ValidateEk(ek) {
  if (!(ek instanceof Uint8Array) || ek.length !== 1568) {
    throw new Error('Invalid ML-KEM-1024 encapsulation key length (expected 1,568 bytes)');
  }
  const tHat = [];
  for (let i = 0; i < MLKEM_K; i++) {
    const coeffs = mlkemByteDecode(ek, i * 384, 12);
    for (let c = 0; c < 256; c++) {
      if (coeffs[c] >= MLKEM_Q) {
        throw new Error(
          `ML-KEM-1024 encapsulation key failed FIPS 203 Section 7.2 modulus check (poly ${i}, coeff ${c} = ${coeffs[c]} >= 3329)`
        );
      }
    }
    tHat.push(coeffs);
  }
  return tHat;
}

// FIPS 203 Section 7.3: Decapsulation key type, embedded ek modulus, and H(ek) hash check
export function mlkem1024ValidateDk(dk) {
  if (!(dk instanceof Uint8Array) || dk.length !== 3168) {
    throw new Error('Invalid ML-KEM-1024 decapsulation key length (expected 3,168 bytes)');
  }
  const ekPke = dk.subarray(1536, 3104);
  const hStored = dk.subarray(3104, 3136);
  const hComputed = sha3_256(ekPke);
  if (!ctMemEq(hComputed, hStored)) {
    throw new Error('ML-KEM-1024 decapsulation key failed FIPS 203 Section 7.3 hash check (H(ek) mismatch)');
  }
  mlkem1024ValidateEk(ekPke);
}

function mlkemKPkeEncrypt(ekPke, m, r, preDecodedTHat = null) {
  const tHat = preDecodedTHat || mlkem1024ValidateEk(ekPke);
  const rho = ekPke.subarray(384 * MLKEM_K, 384 * MLKEM_K + 32);

  let nonce = 0;
  const yHat = [];
  const e1 = [];
  for (let i = 0; i < MLKEM_K; i++) {
    yHat.push(mlkemNtt(mlkemSampleCbd2(r, nonce++)));
  }
  for (let i = 0; i < MLKEM_K; i++) {
    e1.push(mlkemSampleCbd2(r, nonce++));
  }
  const e2 = mlkemSampleCbd2(r, nonce++);

  const ct = new Uint8Array(32 * MLKEM_DU * MLKEM_K + 32 * MLKEM_DV);
  for (let i = 0; i < MLKEM_K; i++) {
    const acc = new Int32Array(256);
    for (let j = 0; j < MLKEM_K; j++) {
      // A_hat^T[i][j] = A_hat[j][i] = SampleNTT(XOF(rho, i, j))
      const aJI = mlkemSampleNtt(rho, i, j);
      mlkemMulAddNtt(acc, aJI, yHat[j]);
    }
    const uI = mlkemPolyAdd(mlkemInvNtt(acc), e1[i]);
    ct.set(mlkemByteEncode(mlkemCompressPoly(uI, MLKEM_DU), MLKEM_DU), i * 32 * MLKEM_DU);
  }

  const vAcc = new Int32Array(256);
  for (let i = 0; i < MLKEM_K; i++) {
    mlkemMulAddNtt(vAcc, tHat[i], yHat[i]);
  }
  const mu = mlkemDecompressPoly(mlkemByteDecode(m, 0, 1), 1);
  const v = mlkemPolyAdd(mlkemPolyAdd(mlkemInvNtt(vAcc), e2), mu);
  ct.set(mlkemByteEncode(mlkemCompressPoly(v, MLKEM_DV), MLKEM_DV), 32 * MLKEM_DU * MLKEM_K);
  return ct;
}

function mlkemKPkeDecrypt(dkPke, ct) {
  const sHat = [];
  const uHat = [];
  for (let i = 0; i < MLKEM_K; i++) {
    sHat.push(mlkemByteDecode(dkPke, i * 384, 12));
    const uI = mlkemDecompressPoly(mlkemByteDecode(ct, i * 32 * MLKEM_DU, MLKEM_DU), MLKEM_DU);
    uHat.push(mlkemNtt(uI));
  }
  const v = mlkemDecompressPoly(mlkemByteDecode(ct, 32 * MLKEM_DU * MLKEM_K, MLKEM_DV), MLKEM_DV);
  const acc = new Int32Array(256);
  for (let i = 0; i < MLKEM_K; i++) {
    mlkemMulAddNtt(acc, sHat[i], uHat[i]);
  }
  const w = mlkemPolySub(v, mlkemInvNtt(acc));
  return mlkemByteEncode(mlkemCompressPoly(w, 1), 1);
}

export function mlkem1024KeyGenInternal(dSeed, zSeed) {
  const { ekPke, dkPke } = mlkemKPkeKeyGen(dSeed);
  const hEk = sha3_256(ekPke);
  const dk = concatBytes(dkPke, ekPke, hEk, zSeed);
  return { pk: ekPke, sk: dk };
}

export function mlkem1024KeyGen() {
  return mlkem1024KeyGenInternal(randomBytes(32), randomBytes(32));
}

export function mlkem1024EncapsInternal(pk, m) {
  const tHat = mlkem1024ValidateEk(pk);
  const hEk = sha3_256(pk);
  const kr = sha3_512(concatBytes(m, hEk));
  const ss = kr.slice(0, 32);
  const r = kr.subarray(32, 64);
  const ct = mlkemKPkeEncrypt(pk, m, r, tHat);
  return { ct, ss };
}

export function mlkem1024Encaps(pk) {
  return mlkem1024EncapsInternal(pk, randomBytes(32));
}

export function mlkem1024Decaps(ct, sk) {
  if (ct.length !== 1568) throw new Error('Invalid ML-KEM-1024 ciphertext length');
  mlkem1024ValidateDk(sk);
  const dkPke = sk.subarray(0, 1536);
  const ekPke = sk.subarray(1536, 3104);
  const h = sk.subarray(3104, 3136);
  const z = sk.subarray(3136, 3168);

  const mPrime = mlkemKPkeDecrypt(dkPke, ct);
  const krPrime = sha3_512(concatBytes(mPrime, h));
  const kPrime = krPrime.subarray(0, 32);
  const rPrime = krPrime.subarray(32, 64);
  const kBar = shake256(concatBytes(z, ct), 32);
  const ctPrime = mlkemKPkeEncrypt(ekPke, mPrime, rPrime);
  const ok = ctMemEq(ct, ctPrime);
  return ctSelectBytes(kPrime, kBar, ok);
}

// ---------------------------------------------------------------------------
// 5. AES-256-GCM (WebCrypto crypto.subtle + Bit-Exact Pure-JS Fallback)
// ---------------------------------------------------------------------------

const AES_SBOX = new Uint8Array([
  0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
  0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
  0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
  0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
  0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
  0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
  0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
  0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
  0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
  0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
  0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
  0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
  0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
  0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
  0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
  0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
]);

const AES_RCON = new Uint8Array([0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40]);

function aes256ExpandKey(key32) {
  const w = new Uint32Array(60);
  for (let i = 0; i < 8; i++) {
    w[i] =
      ((key32[4 * i] << 24) |
        (key32[4 * i + 1] << 16) |
        (key32[4 * i + 2] << 8) |
        key32[4 * i + 3]) >>> 0;
  }
  for (let i = 8; i < 60; i++) {
    let temp = w[i - 1];
    if ((i & 7) === 0) {
      temp =
        ((AES_SBOX[(temp >>> 16) & 0xff] << 24) |
          (AES_SBOX[(temp >>> 8) & 0xff] << 16) |
          (AES_SBOX[temp & 0xff] << 8) |
          AES_SBOX[(temp >>> 24) & 0xff]) ^
        (AES_RCON[(i >>> 3) - 1] << 24);
    } else if ((i & 7) === 4) {
      temp =
        (AES_SBOX[(temp >>> 24) & 0xff] << 24) |
        (AES_SBOX[(temp >>> 16) & 0xff] << 16) |
        (AES_SBOX[(temp >>> 8) & 0xff] << 8) |
        AES_SBOX[temp & 0xff];
    }
    w[i] = (w[i - 8] ^ temp) >>> 0;
  }
  return w;
}

function aesXtime(x) {
  return ((x << 1) ^ ((x & 0x80) ? 0x1b : 0)) & 0xff;
}

function aes256EncryptBlock(rk, inp, out) {
  const s = new Uint8Array(16);
  for (let c = 0; c < 4; c++) {
    const kw = rk[c];
    s[4 * c] = inp[4 * c] ^ ((kw >>> 24) & 0xff);
    s[4 * c + 1] = inp[4 * c + 1] ^ ((kw >>> 16) & 0xff);
    s[4 * c + 2] = inp[4 * c + 2] ^ ((kw >>> 8) & 0xff);
    s[4 * c + 3] = inp[4 * c + 3] ^ (kw & 0xff);
  }

  for (let round = 1; round <= 14; round++) {
    // SubBytes + ShiftRows
    const t0 = AES_SBOX[s[0]],  t1 = AES_SBOX[s[5]],  t2 = AES_SBOX[s[10]], t3 = AES_SBOX[s[15]];
    const t4 = AES_SBOX[s[4]],  t5 = AES_SBOX[s[9]],  t6 = AES_SBOX[s[14]], t7 = AES_SBOX[s[3]];
    const t8 = AES_SBOX[s[8]],  t9 = AES_SBOX[s[13]], t10 = AES_SBOX[s[2]], t11 = AES_SBOX[s[7]];
    const t12 = AES_SBOX[s[12]], t13 = AES_SBOX[s[1]], t14 = AES_SBOX[s[6]], t15 = AES_SBOX[s[11]];

    const base = round * 4;
    if (round < 14) {
      const cols = [
        [t0, t1, t2, t3],
        [t4, t5, t6, t7],
        [t8, t9, t10, t11],
        [t12, t13, t14, t15]
      ];
      for (let c = 0; c < 4; c++) {
        const a0 = cols[c][0], a1 = cols[c][1], a2 = cols[c][2], a3 = cols[c][3];
        const tmp = a0 ^ a1 ^ a2 ^ a3;
        const kw = rk[base + c];
        s[4 * c]     = a0 ^ tmp ^ aesXtime(a0 ^ a1) ^ ((kw >>> 24) & 0xff);
        s[4 * c + 1] = a1 ^ tmp ^ aesXtime(a1 ^ a2) ^ ((kw >>> 16) & 0xff);
        s[4 * c + 2] = a2 ^ tmp ^ aesXtime(a2 ^ a3) ^ ((kw >>> 8) & 0xff);
        s[4 * c + 3] = a3 ^ tmp ^ aesXtime(a3 ^ a0) ^ (kw & 0xff);
      }
    } else {
      const fin = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15];
      for (let c = 0; c < 4; c++) {
        const kw = rk[base + c];
        out[4 * c]     = fin[4 * c] ^ ((kw >>> 24) & 0xff);
        out[4 * c + 1] = fin[4 * c + 1] ^ ((kw >>> 16) & 0xff);
        out[4 * c + 2] = fin[4 * c + 2] ^ ((kw >>> 8) & 0xff);
        out[4 * c + 3] = fin[4 * c + 3] ^ (kw & 0xff);
      }
    }
  }
}

function ghashMul(x, h) {
  let z0 = 0, z1 = 0, z2 = 0, z3 = 0;
  let v0 = ((h[0] << 24) | (h[1] << 16) | (h[2] << 8) | h[3]) >>> 0;
  let v1 = ((h[4] << 24) | (h[5] << 16) | (h[6] << 8) | h[7]) >>> 0;
  let v2 = ((h[8] << 24) | (h[9] << 16) | (h[10] << 8) | h[11]) >>> 0;
  let v3 = ((h[12] << 24) | (h[13] << 16) | (h[14] << 8) | h[15]) >>> 0;

  for (let i = 0; i < 16; i++) {
    const xb = x[i];
    for (let bit = 7; bit >= 0; bit--) {
      if ((xb >>> bit) & 1) {
        z0 = (z0 ^ v0) >>> 0;
        z1 = (z1 ^ v1) >>> 0;
        z2 = (z2 ^ v2) >>> 0;
        z3 = (z3 ^ v3) >>> 0;
      }
      const lsb = v3 & 1;
      v3 = ((v3 >>> 1) | (v2 << 31)) >>> 0;
      v2 = ((v2 >>> 1) | (v1 << 31)) >>> 0;
      v1 = ((v1 >>> 1) | (v0 << 31)) >>> 0;
      v0 = (v0 >>> 1) >>> 0;
      if (lsb) v0 = (v0 ^ 0xe1000000) >>> 0;
    }
  }

  x[0] = (z0 >>> 24) & 0xff; x[1] = (z0 >>> 16) & 0xff; x[2] = (z0 >>> 8) & 0xff; x[3] = z0 & 0xff;
  x[4] = (z1 >>> 24) & 0xff; x[5] = (z1 >>> 16) & 0xff; x[6] = (z1 >>> 8) & 0xff; x[7] = z1 & 0xff;
  x[8] = (z2 >>> 24) & 0xff; x[9] = (z2 >>> 16) & 0xff; x[10] = (z2 >>> 8) & 0xff; x[11] = z2 & 0xff;
  x[12] = (z3 >>> 24) & 0xff; x[13] = (z3 >>> 16) & 0xff; x[14] = (z3 >>> 8) & 0xff; x[15] = z3 & 0xff;
}

function ghashUpdate(state, h, data) {
  let off = 0;
  while (off < data.length) {
    const take = Math.min(16, data.length - off);
    for (let i = 0; i < take; i++) state[i] ^= data[off + i];
    ghashMul(state, h);
    off += take;
  }
}

function gcmPureJsCrypt(rk, h, iv12, aad, input, isEncrypt) {
  const j0 = new Uint8Array(16);
  j0.set(iv12, 0);
  j0[15] = 1;

  const s0 = new Uint8Array(16);
  aes256EncryptBlock(rk, j0, s0);

  const ctr = new Uint8Array(j0);
  const ks = new Uint8Array(16);
  const out = new Uint8Array(input.length);
  let counterVal = 1;

  for (let off = 0; off < input.length; off += 16) {
    counterVal = (counterVal + 1) >>> 0;
    ctr[12] = (counterVal >>> 24) & 0xff;
    ctr[13] = (counterVal >>> 16) & 0xff;
    ctr[14] = (counterVal >>> 8) & 0xff;
    ctr[15] = counterVal & 0xff;
    aes256EncryptBlock(rk, ctr, ks);
    const take = Math.min(16, input.length - off);
    for (let i = 0; i < take; i++) {
      out[off + i] = input[off + i] ^ ks[i];
    }
  }

  const ct = isEncrypt ? out : input;
  const ghashState = new Uint8Array(16);
  ghashUpdate(ghashState, h, aad);
  ghashUpdate(ghashState, h, ct);

  const lenBlock = new Uint8Array(16);
  const aadBits = BigInt(aad.length) * 8n;
  const ctBits = BigInt(ct.length) * 8n;
  for (let i = 0; i < 8; i++) {
    lenBlock[7 - i] = Number((aadBits >> BigInt(8 * i)) & 0xffn);
    lenBlock[15 - i] = Number((ctBits >> BigInt(8 * i)) & 0xffn);
  }
  for (let i = 0; i < 16; i++) ghashState[i] ^= lenBlock[i];
  ghashMul(ghashState, h);

  const tag = new Uint8Array(16);
  for (let i = 0; i < 16; i++) tag[i] = ghashState[i] ^ s0[i];

  return { out, tag };
}

export async function createAes256GcmContext(key32, forcePureJs = false) {
  const subtle = !forcePureJs && globalThis.crypto && globalThis.crypto.subtle;
  if (subtle) {
    const cryptoKey = await subtle.importKey(
      'raw',
      key32,
      { name: 'AES-GCM' },
      false,
      ['encrypt', 'decrypt']
    );
    return {
      backend: 'WebCrypto AES-256-GCM',
      isFallback: false,
      async encryptChunk(iv12, aad, pt) {
        const res = await subtle.encrypt(
          { name: 'AES-GCM', iv: iv12, additionalData: aad, tagLength: 128 },
          cryptoKey,
          pt
        );
        return new Uint8Array(res); // ct || tag
      },
      async decryptChunk(iv12, aad, ctWithTag) {
        const res = await subtle.decrypt(
          { name: 'AES-GCM', iv: iv12, additionalData: aad, tagLength: 128 },
          cryptoKey,
          ctWithTag
        );
        return new Uint8Array(res);
      }
    };
  }

  // Pure-JS fallback for non-secure contexts (e.g., restricted file://) lacking crypto.subtle
  const rk = aes256ExpandKey(key32);
  const h = new Uint8Array(16);
  aes256EncryptBlock(rk, new Uint8Array(16), h);
  return {
    backend: 'Pure-JS AES-256-GCM (non-constant-time offline fallback)',
    isFallback: true,
    async encryptChunk(iv12, aad, pt) {
      const { out, tag } = gcmPureJsCrypt(rk, h, iv12, aad, pt, true);
      const res = new Uint8Array(out.length + 16);
      res.set(out, 0);
      res.set(tag, out.length);
      return res;
    },
    async decryptChunk(iv12, aad, ctWithTag) {
      if (ctWithTag.length < 16) throw new Error('GCM ciphertext shorter than tag');
      const ct = ctWithTag.subarray(0, ctWithTag.length - 16);
      const tagIn = ctWithTag.subarray(ctWithTag.length - 16);
      const { out, tag } = gcmPureJsCrypt(rk, h, iv12, aad, ct, false);
      if (!ctMemEq(tag, tagIn)) {
        throw new Error('AES-256-GCM authentication tag verification failed');
      }
      return out;
    }
  };
}

// ---------------------------------------------------------------------------
// 6. Exact .pivault v1 Wire Format (100% Compatible with Native C11 pi-vault)
// ---------------------------------------------------------------------------

export const PIVAULT_CONSTANTS = Object.freeze({
  PUB_MAGIC: 'PIVPUB01',
  SEC_MAGIC: 'PIVSEC01',
  SEC_ENC_MAGIC: 'PIVSENC1',
  FILE_MAGIC: 'PIVAULT1',
  VERSION: 1,
  SUITE_TRIPLE_L5: 0x0105,
  CHUNK_SIZE: 65536,
  MAX_CHUNK_SIZE: 16 * 1024 * 1024,
  TAG_BYTES: 16,
  NONCE_BYTES: 12,
  FILE_SALT_BYTES: 16,
  X25519_PK_BYTES: 32,
  X25519_SK_BYTES: 32,
  X25519_CT_BYTES: 32,
  MLKEM1024_PK_BYTES: 1568,
  MLKEM1024_SK_BYTES: 3168,
  MLKEM1024_CT_BYTES: 1568,
  PIHQC256_EK_BYTES: 12391,
  PIHQC256_DK_BYTES: 12455,
  PIHQC256_CT_BYTES: 17975,
  RAW_PUB_BYTES: 13991,
  PUB_FILE_BYTES: 14007,
  SEC_BODY_BYTES: 17255,
  SEC_FILE_BYTES: 17271,
  SEC_ENC_HDR_BYTES: 40,
  SEC_ENC_SALT_BYTES: 16,
  SEC_ENC_IV_BYTES: 12,
  SEC_ENC_PBKDF2_ITERS: 600000,
  SEC_ENC_MIN_ITERS: 100000,
  SEC_ENC_MAX_ITERS: 10000000,
  SEC_ENC_FILE_BYTES: 17327,
  HDR_META_BYTES: 80,
  HDR_CT_BYTES: 19575,
  HDR_TOTAL_BYTES: 19655,
  MIN_CONTAINER_BYTES: 19676
});

const PIV_PUB_MAGIC_BYTES = asciiBytes(PIVAULT_CONSTANTS.PUB_MAGIC);
const PIV_SEC_MAGIC_BYTES = asciiBytes(PIVAULT_CONSTANTS.SEC_MAGIC);
const PIV_SEC_ENC_MAGIC_BYTES = asciiBytes(PIVAULT_CONSTANTS.SEC_ENC_MAGIC);
const PIV_FILE_MAGIC_BYTES = asciiBytes(PIVAULT_CONSTANTS.FILE_MAGIC);
const PIV_COMBINER_DOMAIN_BYTES = asciiBytes(
  'pi-vault-v1|X25519+ML-KEM-1024+pi-HQC-256|AES-256-GCM'
);
const PIV_SHARE_SEED_DOMAIN_BYTES = asciiBytes('brave-new-share-v1');

export function pivaultComputePkHash(pkX25519, pkMlkem, ekPihqc) {
  const h = createSha3_256();
  h.absorb(pkX25519).absorb(pkMlkem).absorb(ekPihqc).finalize();
  return h.squeeze(32);
}

function pivaultDeriveMasterKey(
  ssX25519, ssMlkem, ssPihqc,
  ctX25519, ctMlkem, ctPihqc,
  pkHash, fileSalt
) {
  const h = createSha3_512();
  h.absorb(PIV_COMBINER_DOMAIN_BYTES)
    .absorb(ssX25519)
    .absorb(ssMlkem)
    .absorb(ssPihqc)
    .absorb(ctX25519)
    .absorb(ctMlkem)
    .absorb(ctPihqc)
    .absorb(pkHash)
    .absorb(fileSalt)
    .finalize();
  return h.squeeze(64);
}

function pivaultBuildChunkNonceAndAad(noncePrefix, headerHash, chunkIdx, finalFlag, ptLen) {
  const nonce = new Uint8Array(12);
  nonce.set(noncePrefix, 0);
  writeU64LE(nonce, 4, chunkIdx);

  const aad = new Uint8Array(45);
  aad.set(headerHash, 0);
  writeU64LE(aad, 32, chunkIdx);
  aad[40] = finalFlag & 0xff;
  writeU32LE(aad, 41, ptLen);
  return { nonce, aad };
}

function assemblePivaultKeypair(x, m, h) {
  const C = PIVAULT_CONSTANTS;
  const pubFile = new Uint8Array(C.PUB_FILE_BYTES);
  pubFile.set(PIV_PUB_MAGIC_BYTES, 0);
  writeU16LE(pubFile, 8, C.VERSION);
  writeU16LE(pubFile, 10, C.SUITE_TRIPLE_L5);
  writeU32LE(pubFile, 12, C.RAW_PUB_BYTES);

  let off = 16;
  pubFile.set(x.pk, off); off += C.X25519_PK_BYTES;
  pubFile.set(m.pk, off); off += C.MLKEM1024_PK_BYTES;
  pubFile.set(h.ek, off);

  const secFile = new Uint8Array(C.SEC_FILE_BYTES);
  secFile.set(PIV_SEC_MAGIC_BYTES, 0);
  writeU16LE(secFile, 8, C.VERSION);
  writeU16LE(secFile, 10, C.SUITE_TRIPLE_L5);
  writeU32LE(secFile, 12, C.SEC_BODY_BYTES);

  off = 16;
  secFile.set(x.sk, off); off += C.X25519_SK_BYTES;
  secFile.set(x.pk, off); off += C.X25519_PK_BYTES;
  secFile.set(m.sk, off); off += C.MLKEM1024_SK_BYTES;
  secFile.set(m.pk, off); off += C.MLKEM1024_PK_BYTES;
  secFile.set(h.dk, off);

  const pkHash = pivaultComputePkHash(x.pk, m.pk, h.ek);

  // Zero temporary component secret buffers after packing into secFile
  x.sk.fill(0);
  m.sk.fill(0);
  h.dk.fill(0);

  return {
    pubFile,
    secFile,
    fingerprint: bytesToHex(pkHash),
    pkHash,
    sizes: {
      pubFile: pubFile.length,
      secFile: secFile.length,
      rawPub: C.RAW_PUB_BYTES,
      x25519Pk: C.X25519_PK_BYTES,
      mlkem1024Pk: C.MLKEM1024_PK_BYTES,
      pihqc256Ek: C.PIHQC256_EK_BYTES
    }
  };
}

export function pivaultKeyGen() {
  const x = x25519KeyGen();
  const m = mlkem1024KeyGen();
  const h = pihqcKeyGen(256);
  return assemblePivaultKeypair(x, m, h);
}

export function pivaultKeyGenFromSeed(seed32) {
  const seed = seed32 instanceof Uint8Array ? seed32 : new Uint8Array(seed32);
  if (seed.length !== 32) {
    throw new Error(`Invalid share seed length: expected 32 bytes, got ${seed.length}`);
  }
  const expanded = createShake256()
    .absorb(PIV_SHARE_SEED_DOMAIN_BYTES)
    .absorb(seed)
    .finalize()
    .squeeze(192);
  try {
    // 32 B clamped X25519 scalar + 64 B ML-KEM-1024 (d, z) + 96 B pi-HQC-256 (seedEk, seedDk, skRej)
    const xSk = new Uint8Array(expanded.subarray(0, 32));
    xSk[0] &= 248;
    xSk[31] &= 127;
    xSk[31] |= 64;
    const xPk = x25519ScalarMult(xSk, X25519_BASEPOINT);
    const m = mlkem1024KeyGenInternal(
      expanded.subarray(32, 64),
      expanded.subarray(64, 96)
    );
    const h = pihqcKeyGenDerand(256, expanded.subarray(96, 192));
    return assemblePivaultKeypair({ pk: xPk, sk: xSk }, m, h);
  } finally {
    expanded.fill(0);
  }
}

export function pivaultParsePub(pubBytes) {
  const C = PIVAULT_CONSTANTS;
  if (!(pubBytes instanceof Uint8Array)) pubBytes = new Uint8Array(pubBytes);
  if (pubBytes.length !== C.PUB_FILE_BYTES) {
    throw new Error(`Invalid .pub file size: expected ${C.PUB_FILE_BYTES} bytes, got ${pubBytes.length}`);
  }
  if (!ctMemEq(pubBytes.subarray(0, 8), PIV_PUB_MAGIC_BYTES)) {
    throw new Error('Invalid .pub magic header (expected PIVPUB01)');
  }
  const version = readU16LE(pubBytes, 8);
  const suiteId = readU16LE(pubBytes, 10);
  const rawLen = readU32LE(pubBytes, 12);
  if (version !== C.VERSION || suiteId !== C.SUITE_TRIPLE_L5 || rawLen !== C.RAW_PUB_BYTES) {
    throw new Error(`Unsupported .pub version/suite (v=${version}, suite=0x${suiteId.toString(16)})`);
  }
  const pkX25519 = pubBytes.subarray(16, 48);
  const pkMlkem = pubBytes.subarray(48, 1616);
  const ekPihqc = pubBytes.subarray(1616, 14007);
  // FIPS 203 Section 7.2 encapsulation key modulus validation
  mlkem1024ValidateEk(pkMlkem);
  const pkHash = pivaultComputePkHash(pkX25519, pkMlkem, ekPihqc);
  return { pkX25519, pkMlkem, ekPihqc, pkHash, fingerprint: bytesToHex(pkHash) };
}

export function pivaultParseSec(secBytes) {
  const C = PIVAULT_CONSTANTS;
  if (!(secBytes instanceof Uint8Array)) secBytes = new Uint8Array(secBytes);
  if (secBytes.length !== C.SEC_FILE_BYTES) {
    throw new Error(`Invalid .sec file size: expected ${C.SEC_FILE_BYTES} bytes, got ${secBytes.length}`);
  }
  if (!ctMemEq(secBytes.subarray(0, 8), PIV_SEC_MAGIC_BYTES)) {
    throw new Error('Invalid .sec magic header (expected PIVSEC01)');
  }
  const version = readU16LE(secBytes, 8);
  const suiteId = readU16LE(secBytes, 10);
  const bodyLen = readU32LE(secBytes, 12);
  if (version !== C.VERSION || suiteId !== C.SUITE_TRIPLE_L5 || bodyLen !== C.SEC_BODY_BYTES) {
    throw new Error(`Unsupported .sec version/suite (v=${version}, suite=0x${suiteId.toString(16)})`);
  }
  const skX25519 = secBytes.subarray(16, 48);
  const pkX25519 = secBytes.subarray(48, 80);
  const skMlkem = secBytes.subarray(80, 3248);
  const pkMlkem = secBytes.subarray(3248, 4816);
  const dkPihqc = secBytes.subarray(4816, 17271);
  const ekPihqc = dkPihqc.subarray(64, 64 + C.PIHQC256_EK_BYTES);
  // FIPS 203 Section 7.3 decapsulation key hash + embedded ek validation
  mlkem1024ValidateDk(skMlkem);
  if (!ctMemEq(skMlkem.subarray(1536, 3104), pkMlkem)) {
    throw new Error('Invalid .sec key: ML-KEM-1024 public key does not match embedded dk.ek');
  }
  const pkHash = pivaultComputePkHash(pkX25519, pkMlkem, ekPihqc);
  return { skX25519, pkX25519, skMlkem, pkMlkem, dkPihqc, ekPihqc, pkHash, fingerprint: bytesToHex(pkHash) };
}

export function pivaultInspect(containerBytes) {
  const C = PIVAULT_CONSTANTS;
  if (!(containerBytes instanceof Uint8Array)) containerBytes = new Uint8Array(containerBytes);
  if (containerBytes.length < C.HDR_TOTAL_BYTES) {
    throw new Error(`Container too short (${containerBytes.length} bytes; minimum header is ${C.HDR_TOTAL_BYTES} bytes)`);
  }
  const hdr = containerBytes.subarray(0, C.HDR_TOTAL_BYTES);
  if (!ctMemEq(hdr.subarray(0, 8), PIV_FILE_MAGIC_BYTES)) {
    throw new Error('Not a valid PIVAULT1 file (magic mismatch)');
  }
  const version = readU16LE(hdr, 8);
  const suiteId = readU16LE(hdr, 10);
  const chunkSize = readU32LE(hdr, 12);
  const pkHash = hdr.subarray(16, 48);
  const fileSalt = hdr.subarray(48, 64);
  const ctXLen = readU32LE(hdr, 64);
  const ctMLen = readU32LE(hdr, 68);
  const ctHLen = readU32LE(hdr, 72);
  const headerHash = sha3_256(hdr);

  // Walk chunk framing (without decrypting) to count chunks and plaintext size
  let off = C.HDR_TOTAL_BYTES;
  let chunks = 0;
  let estimatedPlaintextBytes = 0;
  let framingValid = true;
  let sawFinal = false;

  while (off < containerBytes.length) {
    if (off + 5 > containerBytes.length) {
      framingValid = false;
      break;
    }
    const ptLen = readU32LE(containerBytes, off);
    const finalFlag = containerBytes[off + 4];
    off += 5;
    if (ptLen > chunkSize || finalFlag > 1 || off + ptLen + C.TAG_BYTES > containerBytes.length) {
      framingValid = false;
      break;
    }
    off += ptLen + C.TAG_BYTES;
    estimatedPlaintextBytes += ptLen;
    chunks++;
    if (finalFlag === 1) {
      sawFinal = true;
      if (off !== containerBytes.length) framingValid = false;
      break;
    }
  }
  if (!sawFinal) framingValid = false;

  return {
    magic: C.FILE_MAGIC,
    version,
    suiteId,
    suiteHex: '0x' + suiteId.toString(16).padStart(4, '0'),
    chunkSize,
    totalFileBytes: containerBytes.length,
    headerBytes: C.HDR_TOTAL_BYTES,
    payloadBytes: containerBytes.length - C.HDR_TOTAL_BYTES,
    estimatedPlaintextBytes,
    chunks,
    framingValid,
    recipientFingerprint: bytesToHex(pkHash),
    headerSha3_256: bytesToHex(headerHash),
    fileSaltHex: bytesToHex(fileSalt),
    components: {
      x25519CtBytes: ctXLen,
      mlkem1024CtBytes: ctMLen,
      pihqc256CtBytes: ctHLen
    }
  };
}

export async function pivaultEncrypt(pubBytes, plaintextBytes, options = {}) {
  const C = PIVAULT_CONSTANTS;
  const { onProgress, forcePureJsGcm = false } = options;
  const pt = plaintextBytes instanceof Uint8Array ? plaintextBytes : new Uint8Array(plaintextBytes);
  const pub = pivaultParsePub(pubBytes);
  const fileSalt = randomBytes(C.FILE_SALT_BYTES);

  // 1. X25519 ephemeral-static ECDH
  const xEph = x25519KeyGen();
  const ctX25519 = xEph.pk;
  const ssX25519 = x25519ScalarMult(xEph.sk, pub.pkX25519);
  if (isAllZero(ssX25519)) {
    throw new Error('X25519 low-order public key rejected');
  }

  // 2. ML-KEM-1024 encapsulation
  const ml = mlkem1024Encaps(pub.pkMlkem);

  // 3. pi-HQC-256 encapsulation
  const hq = pihqcEncaps(256, pub.ekPihqc);

  // 4. Triple-Hybrid SHA3-512 combiner
  const master64 = pivaultDeriveMasterKey(
    ssX25519, ml.ss, hq.ss,
    ctX25519, ml.ct, hq.ct,
    pub.pkHash, fileSalt
  );
  const aeadKey = master64.subarray(0, 32);
  const noncePrefix = master64.subarray(32, 36);

  // 5. Build 19,655-byte header
  const hdr = new Uint8Array(C.HDR_TOTAL_BYTES);
  hdr.set(PIV_FILE_MAGIC_BYTES, 0);
  writeU16LE(hdr, 8, C.VERSION);
  writeU16LE(hdr, 10, C.SUITE_TRIPLE_L5);
  writeU32LE(hdr, 12, C.CHUNK_SIZE);
  hdr.set(pub.pkHash, 16);
  hdr.set(fileSalt, 48);
  writeU32LE(hdr, 64, C.X25519_CT_BYTES);
  writeU32LE(hdr, 68, C.MLKEM1024_CT_BYTES);
  writeU32LE(hdr, 72, C.PIHQC256_CT_BYTES);
  writeU32LE(hdr, 76, 0);

  let off = C.HDR_META_BYTES;
  hdr.set(ctX25519, off); off += C.X25519_CT_BYTES;
  hdr.set(ml.ct, off); off += C.MLKEM1024_CT_BYTES;
  hdr.set(hq.ct, off);

  const headerHash = sha3_256(hdr);
  const aead = await createAes256GcmContext(aeadKey, forcePureJsGcm);

  // 6. Stream chunks through AES-256-GCM
  const totalChunks = pt.length === 0 ? 1 : Math.ceil(pt.length / C.CHUNK_SIZE);
  const outTotal = C.HDR_TOTAL_BYTES + pt.length + totalChunks * (5 + C.TAG_BYTES);
  const out = new Uint8Array(outTotal);
  out.set(hdr, 0);

  let outOff = C.HDR_TOTAL_BYTES;
  for (let chunkIdx = 0; chunkIdx < totalChunks; chunkIdx++) {
    const start = chunkIdx * C.CHUNK_SIZE;
    const end = Math.min(pt.length, start + C.CHUNK_SIZE);
    const curLen = end - start;
    const finalFlag = chunkIdx === totalChunks - 1 ? 1 : 0;

    const { nonce, aad } = pivaultBuildChunkNonceAndAad(
      noncePrefix, headerHash, chunkIdx, finalFlag, curLen
    );
    const ctWithTag = await aead.encryptChunk(nonce, aad, pt.subarray(start, end));

    writeU32LE(out, outOff, curLen);
    out[outOff + 4] = finalFlag;
    outOff += 5;
    out.set(ctWithTag, outOff);
    outOff += ctWithTag.length;

    if (onProgress) onProgress((chunkIdx + 1) / totalChunks, chunkIdx + 1, totalChunks);
  }

  return {
    sealedBytes: out,
    chunks: totalChunks,
    headerBytes: C.HDR_TOTAL_BYTES,
    plaintextBytes: pt.length,
    headerSha3_256: bytesToHex(headerHash),
    recipientFingerprint: pub.fingerprint,
    aeadBackend: aead.backend,
    aeadIsFallback: Boolean(aead.isFallback)
  };
}

export async function pivaultDecrypt(secBytes, containerBytes, options = {}) {
  const C = PIVAULT_CONSTANTS;
  const { onProgress, forcePureJsGcm = false } = options;
  const ctFile = containerBytes instanceof Uint8Array ? containerBytes : new Uint8Array(containerBytes);
  const sec = pivaultParseSec(secBytes);

  if (ctFile.length < C.HDR_TOTAL_BYTES) {
    throw new Error('Truncated pi-vault container header');
  }
  const hdr = ctFile.subarray(0, C.HDR_TOTAL_BYTES);
  const version = readU16LE(hdr, 8);
  const suiteId = readU16LE(hdr, 10);
  const chunkSize = readU32LE(hdr, 12);
  const hdrPkHash = hdr.subarray(16, 48);
  const fileSalt = hdr.subarray(48, 64);
  const ctXLen = readU32LE(hdr, 64);
  const ctMLen = readU32LE(hdr, 68);
  const ctHLen = readU32LE(hdr, 72);

  if (
    !ctMemEq(hdr.subarray(0, 8), PIV_FILE_MAGIC_BYTES) ||
    version !== C.VERSION ||
    suiteId !== C.SUITE_TRIPLE_L5 ||
    chunkSize === 0 ||
    chunkSize > C.MAX_CHUNK_SIZE ||
    ctXLen !== C.X25519_CT_BYTES ||
    ctMLen !== C.MLKEM1024_CT_BYTES ||
    ctHLen !== C.PIHQC256_CT_BYTES
  ) {
    throw new Error('Invalid or unsupported pi-vault container header');
  }

  if (!ctMemEq(hdrPkHash, sec.pkHash)) {
    throw new Error('Recipient key fingerprint mismatch (wrong secret key or tampered header)');
  }

  const ctX25519 = hdr.subarray(80, 112);
  const ctMlkem = hdr.subarray(112, 1680);
  const ctPihqc = hdr.subarray(1680, 19655);
  const headerHash = sha3_256(hdr);

  // 1. X25519 decapsulation
  const ssX25519 = x25519ScalarMult(sec.skX25519, ctX25519);
  if (isAllZero(ssX25519)) {
    throw new Error('X25519 decapsulation rejected low-order ephemeral point');
  }

  // 2. ML-KEM-1024 decapsulation
  const ssMlkem = mlkem1024Decaps(ctMlkem, sec.skMlkem);

  // 3. pi-HQC-256 decapsulation
  const ssPihqc = pihqcDecaps(256, ctPihqc, sec.dkPihqc);

  // 4. Triple-Hybrid SHA3-512 combiner (binds recipient's own pkHash)
  const master64 = pivaultDeriveMasterKey(
    ssX25519, ssMlkem, ssPihqc,
    ctX25519, ctMlkem, ctPihqc,
    sec.pkHash, fileSalt
  );
  const aeadKey = master64.subarray(0, 32);
  const noncePrefix = master64.subarray(32, 36);
  const aead = await createAes256GcmContext(aeadKey, forcePureJsGcm);

  // 5. Authenticated streaming AES-256-GCM decryption
  let off = C.HDR_TOTAL_BYTES;
  let chunkIdx = 0;
  let sawFinal = false;
  const ptChunks = [];
  let totalPt = 0;

  while (true) {
    if (off + 5 > ctFile.length) {
      throw new Error('Authentication failed: truncated stream before final chunk');
    }
    const ptLen = readU32LE(ctFile, off);
    const finalFlag = ctFile[off + 4];
    off += 5;

    if (ptLen > chunkSize || finalFlag > 1) {
      throw new Error('Authentication failed: corrupted chunk framing');
    }
    if (off + ptLen + C.TAG_BYTES > ctFile.length) {
      throw new Error('Authentication failed: truncated chunk payload or GCM tag');
    }

    const ctWithTag = ctFile.subarray(off, off + ptLen + C.TAG_BYTES);
    off += ptLen + C.TAG_BYTES;

    const { nonce, aad } = pivaultBuildChunkNonceAndAad(
      noncePrefix, headerHash, chunkIdx, finalFlag, ptLen
    );

    let ptChunk;
    try {
      ptChunk = await aead.decryptChunk(nonce, aad, ctWithTag);
    } catch (_err) {
      throw new Error(
        `AEAD TAG VERIFICATION FAILED at chunk ${chunkIdx} (tampered header, ciphertext, or wrong key)`
      );
    }

    ptChunks.push(ptChunk);
    totalPt += ptChunk.length;
    chunkIdx++;

    if (onProgress) {
      onProgress(Math.min(1, off / ctFile.length), chunkIdx, sawFinal ? chunkIdx : null);
    }

    if (finalFlag === 1) {
      if (off !== ctFile.length) {
        throw new Error('Authentication failed: trailing unauthenticated data after final chunk');
      }
      sawFinal = true;
      break;
    }
  }

  if (!sawFinal) {
    throw new Error('Authentication failed: missing final chunk');
  }

  const plaintext = new Uint8Array(totalPt);
  let dst = 0;
  for (let i = 0; i < ptChunks.length; i++) {
    plaintext.set(ptChunks[i], dst);
    dst += ptChunks[i].length;
  }

  return {
    plaintext,
    chunks: chunkIdx,
    plaintextBytes: totalPt,
    headerSha3_256: bytesToHex(headerHash),
    recipientFingerprint: sec.fingerprint,
    aeadBackend: aead.backend,
    aeadIsFallback: Boolean(aead.isFallback)
  };
}

// ---------------------------------------------------------------------------
// 7. Zero-Dependency POSIX ustar (.tar) Archiver & Hardened Extractor
// ---------------------------------------------------------------------------

const TEXT_DECODER_STRICT = new TextDecoder('utf-8', { fatal: true, ignoreBOM: false });
const TAR_BLOCK_BYTES = 512;
const TAR_MAX_OCTAL_SIZE = 0o77777777777; // 8 GiB - 1
const TAR_DEFAULT_MAX_FILES = 1000;
const TAR_DEFAULT_MAX_TOTAL_BYTES = 512 * 1024 * 1024; // 512 MiB
const TAR_DEFAULT_MAX_FILE_BYTES = 256 * 1024 * 1024;  // 256 MiB

function truncateUtf8ToBytes(str, maxBytes) {
  if (TEXT_ENCODER.encode(str).length <= maxBytes) return str;
  let out = '';
  let used = 0;
  for (const ch of str) {
    const chBytes = TEXT_ENCODER.encode(ch).length;
    if (used + chBytes > maxBytes) break;
    out += ch;
    used += chBytes;
  }
  return out;
}

function fitFileNameWithExt(baseName, maxBytes, suffix = '') {
  const sufBytes = TEXT_ENCODER.encode(suffix).length;
  const budget = maxBytes - sufBytes;
  if (budget <= 0) return truncateUtf8ToBytes(suffix, maxBytes);

  const dotIdx = baseName.lastIndexOf('.');
  let stem = baseName;
  let ext = '';
  if (dotIdx > 0 && dotIdx < baseName.length - 1) {
    const candExt = baseName.slice(dotIdx);
    const extBytes = TEXT_ENCODER.encode(candExt).length;
    if (extBytes <= 20 && extBytes < budget - 1) {
      stem = baseName.slice(0, dotIdx);
      ext = candExt;
    }
  }
  const stemBudget = budget - TEXT_ENCODER.encode(ext).length;
  const trimmedStem = truncateUtf8ToBytes(stem, Math.max(1, stemBudget)) || 'file';
  return `${trimmedStem}${suffix}${ext}`;
}

function sanitizeTarPath(rawName) {
  const replaced = String(rawName || '')
    .replace(/\\/g, '/')
    .replace(/[\x00-\x1f\x7f]/g, '');
  const segs = replaced
    .split('/')
    .map((s) => s.trim())
    .filter((s) => s.length > 0 && s !== '.' && s !== '..');
  if (segs.length === 0) return 'file';
  if (/^[A-Za-z]:/.test(segs[0])) {
    segs[0] = segs[0].replace(/^[A-Za-z]:+/, '') || 'file';
  }
  return segs.join('/');
}

function splitUstarPath(cleanPath) {
  if (TEXT_ENCODER.encode(cleanPath).length <= 100) {
    return { prefix: '', name: cleanPath, fullPath: cleanPath };
  }

  // Try splitting at a '/' boundary so prefix <= 155 B and name <= 100 B
  for (let idx = cleanPath.lastIndexOf('/'); idx > 0; idx = cleanPath.lastIndexOf('/', idx - 1)) {
    const left = cleanPath.slice(0, idx);
    const right = cleanPath.slice(idx + 1);
    if (
      right.length > 0 &&
      TEXT_ENCODER.encode(left).length <= 155 &&
      TEXT_ENCODER.encode(right).length <= 100
    ) {
      return { prefix: left, name: right, fullPath: `${left}/${right}` };
    }
  }

  // Fallback: fit basename <= 100 B and trim directory prefix <= 155 B on segment boundaries
  const slashIdx = cleanPath.lastIndexOf('/');
  const rawDir = slashIdx >= 0 ? cleanPath.slice(0, slashIdx) : '';
  const rawBase = slashIdx >= 0 ? cleanPath.slice(slashIdx + 1) : cleanPath;
  const name = fitFileNameWithExt(rawBase || 'file', 100);
  if (!rawDir) {
    return { prefix: '', name, fullPath: name };
  }

  const dirSegs = rawDir.split('/').filter(Boolean);
  const kept = [];
  for (let i = dirSegs.length - 1; i >= 0; i--) {
    const candidate = [dirSegs[i], ...kept].join('/');
    if (TEXT_ENCODER.encode(candidate).length <= 155) {
      kept.unshift(dirSegs[i]);
    } else {
      break;
    }
  }
  const prefix = kept.join('/');
  return {
    prefix,
    name,
    fullPath: prefix ? `${prefix}/${name}` : name
  };
}

function writeAsciiField(buf, offset, maxLen, str) {
  const bytes = TEXT_ENCODER.encode(str);
  if (bytes.length > maxLen) {
    throw new Error(`POSIX ustar field overflow (${bytes.length} > ${maxLen} bytes)`);
  }
  buf.set(bytes, offset);
}

function writeOctalField(buf, offset, width, value) {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new Error(`Invalid negative or non-integer octal tar field: ${value}`);
  }
  const digits = width - 1;
  const oct = value.toString(8);
  if (oct.length > digits) {
    throw new Error(`Value ${value} overflows ${digits}-digit octal tar field`);
  }
  const padded = oct.padStart(digits, '0');
  for (let i = 0; i < digits; i++) {
    buf[offset + i] = padded.charCodeAt(i);
  }
  buf[offset + digits] = 0;
}

export function packTar(files, options = {}) {
  if (!Array.isArray(files) || files.length === 0) {
    throw new Error('packTar requires a non-empty array of { name, data } file entries');
  }
  const preserveOrder = Boolean(options.preserveOrder);
  const usedLower = new Set();
  const normalized = [];

  for (let i = 0; i < files.length; i++) {
    const entry = files[i];
    if (!entry || typeof entry !== 'object') {
      throw new Error(`Invalid tar file entry at index ${i}`);
    }
    const rawData = entry.data instanceof Uint8Array
      ? entry.data
      : entry.data instanceof ArrayBuffer
        ? new Uint8Array(entry.data)
        : ArrayBuffer.isView(entry.data)
          ? new Uint8Array(entry.data.buffer, entry.data.byteOffset, entry.data.byteLength)
          : null;
    if (!rawData) {
      throw new Error(`Tar entry '${entry.name ?? i}' is missing binary Uint8Array data`);
    }
    if (rawData.byteLength > TAR_MAX_OCTAL_SIZE) {
      throw new Error(`Tar entry '${entry.name ?? i}' exceeds POSIX ustar 8 GiB limit`);
    }

    const sanitized = sanitizeTarPath(entry.name || `file-${i + 1}`);
    let split = splitUstarPath(sanitized);

    if (usedLower.has(split.fullPath.toLowerCase())) {
      const baseName = split.name;
      let counter = 2;
      while (true) {
        const dedupName = fitFileNameWithExt(baseName, 100, `-${counter}`);
        const fullPath = split.prefix ? `${split.prefix}/${dedupName}` : dedupName;
        if (!usedLower.has(fullPath.toLowerCase())) {
          split = { prefix: split.prefix, name: dedupName, fullPath };
          break;
        }
        counter++;
      }
    }
    usedLower.add(split.fullPath.toLowerCase());

    const mtime =
      Number.isInteger(entry.mtime) && entry.mtime >= 0 && entry.mtime <= TAR_MAX_OCTAL_SIZE
        ? entry.mtime
        : 0;

    normalized.push({
      prefix: split.prefix,
      name: split.name,
      fullPath: split.fullPath,
      data: rawData,
      mtime
    });
  }

  if (!preserveOrder) {
    normalized.sort((a, b) => (a.fullPath < b.fullPath ? -1 : a.fullPath > b.fullPath ? 1 : 0));
  }

  let totalLen = 1024; // 2 x 512 B zero EOF trailer blocks
  for (let i = 0; i < normalized.length; i++) {
    const paddedData = Math.ceil(normalized[i].data.byteLength / TAR_BLOCK_BYTES) * TAR_BLOCK_BYTES;
    totalLen += TAR_BLOCK_BYTES + paddedData;
  }

  const out = new Uint8Array(totalLen);
  let off = 0;

  for (let i = 0; i < normalized.length; i++) {
    const item = normalized[i];
    const hdr = out.subarray(off, off + TAR_BLOCK_BYTES);

    writeAsciiField(hdr, 0, 100, item.name);
    writeOctalField(hdr, 100, 8, 0o644);
    writeOctalField(hdr, 108, 8, 0);
    writeOctalField(hdr, 116, 8, 0);
    writeOctalField(hdr, 124, 12, item.data.byteLength);
    writeOctalField(hdr, 136, 12, item.mtime);

    // Checksum field filled with ASCII spaces (0x20) during checksum computation
    for (let k = 148; k < 156; k++) hdr[k] = 0x20;

    hdr[156] = 0x30; // '0' regular file
    // POSIX ustar magic "ustar\0" + version "00"
    hdr[257] = 0x75; // u
    hdr[258] = 0x73; // s
    hdr[259] = 0x74; // t
    hdr[260] = 0x61; // a
    hdr[261] = 0x72; // r
    hdr[262] = 0x00;
    hdr[263] = 0x30; // 0
    hdr[264] = 0x30; // 0

    writeOctalField(hdr, 329, 8, 0); // devmajor
    writeOctalField(hdr, 337, 8, 0); // devminor
    if (item.prefix) {
      writeAsciiField(hdr, 345, 155, item.prefix);
    }

    let sum = 0;
    for (let k = 0; k < TAR_BLOCK_BYTES; k++) sum += hdr[k];
    const chkOct = sum.toString(8).padStart(6, '0');
    for (let k = 0; k < 6; k++) hdr[148 + k] = chkOct.charCodeAt(k);
    hdr[154] = 0x00;
    hdr[155] = 0x20;

    off += TAR_BLOCK_BYTES;
    if (item.data.byteLength > 0) {
      out.set(item.data, off);
      off += Math.ceil(item.data.byteLength / TAR_BLOCK_BYTES) * TAR_BLOCK_BYTES;
    }
  }

  return out;
}

function isZeroBlock(buf, off) {
  for (let i = 0; i < TAR_BLOCK_BYTES; i++) {
    if (buf[off + i] !== 0) return false;
  }
  return true;
}

function parseStrictOctal(buf, off, len, fieldName) {
  let start = 0;
  let end = len;
  while (start < end && buf[off + start] === 0x20) start++;
  while (end > start && (buf[off + end - 1] === 0x00 || buf[off + end - 1] === 0x20)) end--;
  if (start === end) {
    throw new Error(`Invalid tar ${fieldName}: empty octal field`);
  }
  let val = 0;
  for (let i = start; i < end; i++) {
    const b = buf[off + i];
    if (b < 0x30 || b > 0x37) {
      throw new Error(`Invalid tar ${fieldName}: non-octal byte 0x${b.toString(16)}`);
    }
    val = val * 8 + (b - 0x30);
    if (!Number.isSafeInteger(val)) {
      throw new Error(`Invalid tar ${fieldName}: integer overflow`);
    }
  }
  return val;
}

function parseStrictTarString(buf, off, len, fieldName) {
  let end = len;
  for (let i = 0; i < len; i++) {
    if (buf[off + i] === 0) {
      end = i;
      // Reject embedded NUL byte smuggling (non-zero bytes after first NUL)
      for (let j = i + 1; j < len; j++) {
        if (buf[off + j] !== 0) {
          throw new Error(`Invalid tar ${fieldName}: embedded NUL byte detected`);
        }
      }
      break;
    }
  }
  if (end === 0) return '';
  try {
    return TEXT_DECODER_STRICT.decode(buf.subarray(off, off + end));
  } catch {
    throw new Error(`Invalid tar ${fieldName}: malformed UTF-8 sequence`);
  }
}

export function unpackTar(tarBytes, options = {}) {
  const bytes = tarBytes instanceof Uint8Array
    ? tarBytes
    : tarBytes instanceof ArrayBuffer
      ? new Uint8Array(tarBytes)
      : null;
  if (!bytes || bytes.byteLength < 1024 || (bytes.byteLength % TAR_BLOCK_BYTES) !== 0) {
    throw new Error('Invalid POSIX tar archive: length must be at least 1024 bytes and a multiple of 512');
  }

  const maxFiles = options.maxFiles ?? TAR_DEFAULT_MAX_FILES;
  const maxTotalBytes = options.maxTotalBytes ?? TAR_DEFAULT_MAX_TOTAL_BYTES;
  const maxFileBytes = options.maxFileBytes ?? TAR_DEFAULT_MAX_FILE_BYTES;

  const files = [];
  const seenLower = new Set();
  let totalExtracted = 0;
  let sawEof = false;
  let off = 0;

  while (off < bytes.byteLength) {
    if (isZeroBlock(bytes, off)) {
      // Every remaining byte after EOF zero block must also be zero
      for (let k = off; k < bytes.byteLength; k++) {
        if (bytes[k] !== 0) {
          throw new Error('Invalid tar archive: non-zero trailing data after EOF block');
        }
      }
      sawEof = true;
      break;
    }

    const hdr = bytes.subarray(off, off + TAR_BLOCK_BYTES);

    // Strictly require POSIX ustar\0 magic + version "00"
    if (
      hdr[257] !== 0x75 || hdr[258] !== 0x73 || hdr[259] !== 0x74 ||
      hdr[260] !== 0x61 || hdr[261] !== 0x72 || hdr[262] !== 0x00 ||
      hdr[263] !== 0x30 || hdr[264] !== 0x30
    ) {
      throw new Error('Invalid tar header: missing POSIX ustar magic');
    }

    // Strictly verify unsigned header checksum
    const declaredSum = parseStrictOctal(hdr, 148, 8, 'checksum');
    let computedSum = 0;
    for (let k = 0; k < TAR_BLOCK_BYTES; k++) {
      computedSum += (k >= 148 && k < 156) ? 0x20 : hdr[k];
    }
    if (computedSum !== declaredSum) {
      throw new Error(`Invalid tar header checksum (expected ${computedSum}, got ${declaredSum})`);
    }

    // Strictly allow regular files ONLY ('0' or '\0'); reject symlinks, hardlinks, devices, FIFOs, dirs, PAX
    const typeflag = hdr[156];
    if (typeflag !== 0x30 && typeflag !== 0x00) {
      throw new Error(`Rejected non-regular tar entry (typeflag 0x${typeflag.toString(16)})`);
    }

    const size = parseStrictOctal(hdr, 124, 12, 'size');
    if (size < 0 || size > maxFileBytes) {
      throw new Error(`Tar entry exceeds single-file safety cap (${size} > ${maxFileBytes} bytes)`);
    }
    if (files.length + 1 > maxFiles) {
      throw new Error(`Tar archive exceeds maximum file count cap (${maxFiles} files)`);
    }
    if (totalExtracted + size > maxTotalBytes) {
      throw new Error(`Tar archive exceeds total unpacked size cap (${maxTotalBytes} bytes)`);
    }

    const paddedSize = Math.ceil(size / TAR_BLOCK_BYTES) * TAR_BLOCK_BYTES;
    if (off + TAR_BLOCK_BYTES + paddedSize > bytes.byteLength) {
      throw new Error('Truncated tar archive: entry payload extends past end of buffer');
    }

    const namePart = parseStrictTarString(hdr, 0, 100, 'name');
    const prefixPart = parseStrictTarString(hdr, 345, 155, 'prefix');
    if (!namePart) {
      throw new Error('Invalid tar entry: empty filename');
    }
    const fullPath = prefixPart ? `${prefixPart}/${namePart}` : namePart;

    // Strict path traversal, absolute path, backslash, control-char, and Windows drive rejection
    if (
      fullPath.startsWith('/') ||
      fullPath.startsWith('\\') ||
      fullPath.includes('\\') ||
      fullPath.includes('\0') ||
      /[\x00-\x1f\x7f]/.test(fullPath) ||
      /^[A-Za-z]:/.test(fullPath)
    ) {
      throw new Error(`Rejected unsafe tar path: '${fullPath}'`);
    }
    const segs = fullPath.split('/');
    for (let s = 0; s < segs.length; s++) {
      if (segs[s] === '' || segs[s] === '.' || segs[s] === '..') {
        throw new Error(`Rejected path traversal segment in tar entry: '${fullPath}'`);
      }
    }

    const lowerKey = fullPath.toLowerCase();
    if (seenLower.has(lowerKey)) {
      throw new Error(`Rejected duplicate tar entry path: '${fullPath}'`);
    }
    seenLower.add(lowerKey);

    const dataStart = off + TAR_BLOCK_BYTES;
    const data = bytes.slice(dataStart, dataStart + size);
    files.push({ name: fullPath, size, data });
    totalExtracted += size;
    off = dataStart + paddedSize;
  }

  if (!sawEof) {
    throw new Error('Invalid tar archive: missing EOF zero trailer block');
  }

  return files;
}

// ---------------------------------------------------------------------------
// 8. Archival Paper Key Formatter & Checksum-Verified Recovery Parser
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// 8. 1-Line PIVAULT-SEED-V1 Paper Key & Legacy 480-Row Recovery Parser
// ---------------------------------------------------------------------------

const CROCKFORD_B32_ALPHABET = '0123456789ABCDEFGHJKMNPQRSTVWXYZ';
const CROCKFORD_B32_MAP = (() => {
  const map = new Int8Array(128).fill(-1);
  for (let i = 0; i < CROCKFORD_B32_ALPHABET.length; i++) {
    map[CROCKFORD_B32_ALPHABET.charCodeAt(i)] = i;
  }
  // Crockford unambiguous transcription aliases
  map['O'.charCodeAt(0)] = 0;
  map['I'.charCodeAt(0)] = 1;
  map['L'.charCodeAt(0)] = 1;
  return map;
})();

function encodeCrockfordBase32(bytes) {
  let out = '';
  let acc = 0;
  let bits = 0;
  for (let i = 0; i < bytes.length; i++) {
    acc = (acc << 8) | bytes[i];
    bits += 8;
    while (bits >= 5) {
      bits -= 5;
      out += CROCKFORD_B32_ALPHABET[(acc >>> bits) & 31];
    }
  }
  if (bits > 0) {
    out += CROCKFORD_B32_ALPHABET[(acc << (5 - bits)) & 31];
  }
  return out;
}

function decodeCrockfordBase3232Bytes(rawPayload) {
  const clean = String(rawPayload || '').toUpperCase().replace(/[\s-]+/g, '');
  if (clean.length !== 52) {
    throw new Error(`Expected 52 Crockford Base32 characters (13 groups of 4), got ${clean.length}`);
  }
  const out = new Uint8Array(32);
  let acc = 0;
  let bits = 0;
  let outIdx = 0;
  for (let i = 0; i < clean.length; i++) {
    const code = clean.charCodeAt(i);
    const val = code < 128 ? CROCKFORD_B32_MAP[code] : -1;
    if (val < 0) {
      throw new Error(`Invalid Crockford Base32 character '${clean[i]}' at position ${i + 1}`);
    }
    acc = (acc << 5) | val;
    bits += 5;
    if (bits >= 8) {
      bits -= 8;
      if (outIdx < 32) {
        out[outIdx++] = (acc >>> bits) & 0xff;
      }
    }
  }
  // 52 * 5 = 260 bits = 256 bits + 4 zero padding bits; reject non-zero trailing bits
  const remMask = (1 << bits) - 1;
  if (outIdx !== 32 || (acc & remMask) !== 0) {
    out.fill(0);
    throw new Error('Invalid Crockford Base32 padding bits (check final group for a typo)');
  }
  return out;
}

export function formatSeedPaperKey(seed32, pubFingerprint = null) {
  const seed = seed32 instanceof Uint8Array ? seed32 : new Uint8Array(seed32);
  if (seed.length !== 32) {
    throw new Error(`Invalid seed length for paper key: expected 32 bytes, got ${seed.length}`);
  }
  const rawB32 = encodeCrockfordBase32(seed); // 52 chars = 13 x 4
  const groups = [];
  for (let i = 0; i < rawB32.length; i += 4) {
    groups.push(rawB32.slice(i, i + 4));
  }
  const grouped = groups.join('-');
  const seedSha3_256 = bytesToHex(sha3_256(seed));
  const checksum = seedSha3_256.slice(0, 4).toUpperCase();
  const line = `PIVAULT-SEED-V1  ${grouped}  [${checksum}]`;
  return {
    line,
    grouped,
    checksum,
    seedSha3_256,
    fingerprint: pubFingerprint || null
  };
}

export function parseSeedPaperKey(rawText) {
  if (typeof rawText !== 'string' || !rawText.trim()) {
    return {
      ok: false,
      mode: 'seed-v1',
      errors: ['Paste your 1-line PIVAULT-SEED-V1 paper key to restore both .pub and .sec keys.'],
      failingRows: [],
      rowsChecked: 0,
      checksumsVerified: 0
    };
  }

  const lines = rawText.replace(/\r\n?/g, '\n').split('\n');
  let seedLine = null;
  for (let i = 0; i < lines.length; i++) {
    const trimmed = lines[i].trim();
    if (/^PIVAULT-SEED-V1\b/i.test(trimmed)) {
      seedLine = trimmed;
      break;
    }
  }
  if (!seedLine) {
    return {
      ok: false,
      mode: 'seed-v1',
      errors: ['Missing PIVAULT-SEED-V1 prefix.'],
      failingRows: [],
      rowsChecked: 0,
      checksumsVerified: 0
    };
  }

  let body = seedLine.replace(/^PIVAULT-SEED-V1\s*/i, '').trim();
  let tag = null;
  const tagMatch = /\[\s*([0-9a-fA-F]{4})\s*\]\s*$/.exec(body);
  if (tagMatch) {
    tag = tagMatch[1].toUpperCase();
    body = body.slice(0, tagMatch.index).trim();
  } else if (/\[[^\]]*\]\s*$/.test(body)) {
    return {
      ok: false,
      mode: 'seed-v1',
      errors: ['Malformed [XXXX] checksum tag (expected 4 hexadecimal characters).'],
      failingRows: [1],
      rowsChecked: 1,
      checksumsVerified: 0
    };
  }

  let seed;
  try {
    seed = decodeCrockfordBase3232Bytes(body);
  } catch (err) {
    return {
      ok: false,
      mode: 'seed-v1',
      errors: [`Seed decode failed: ${err.message}`],
      failingRows: [1],
      rowsChecked: 1,
      checksumsVerified: 0
    };
  }

  const computedTag = bytesToHex(sha3_256(seed)).slice(0, 4).toUpperCase();
  if (tag !== null && tag !== computedTag) {
    seed.fill(0);
    return {
      ok: false,
      mode: 'seed-v1',
      errors: [`Seed checksum mismatch (expected [${computedTag}], got [${tag}]). Check the 13 four-character groups for a typo.`],
      failingRows: [1],
      rowsChecked: 1,
      checksumsVerified: 0
    };
  }

  const kp = pivaultKeyGenFromSeed(seed);
  const secSha3_256 = bytesToHex(sha3_256(kp.secFile));

  // Optional pasted Recipient SHA3-256 or Secret File SHA3-256 verification lines
  const fpMatch = /recipient(?:\s+key)?(?:\s+fingerprint)?\s+sha3[-_\s]*256\s*[:=]?\s*([0-9a-fA-F]{64})\b/i.exec(rawText);
  const secShaMatch = /secret\s+file\s+sha3[-_\s]*256\s*[:=]?\s*([0-9a-fA-F]{64})\b/i.exec(rawText);

  if (fpMatch && fpMatch[1].toLowerCase() !== kp.fingerprint) {
    seed.fill(0);
    kp.secFile.fill(0);
    return {
      ok: false,
      mode: 'seed-v1',
      errors: [
        `Recipient SHA3-256 mismatch (derived ${kp.fingerprint.slice(0, 16)}..., expected ${fpMatch[1].slice(0, 16).toLowerCase()}...).`
      ],
      failingRows: [1],
      rowsChecked: 1,
      checksumsVerified: tag !== null ? 1 : 0
    };
  }

  if (secShaMatch && secShaMatch[1].toLowerCase() !== secSha3_256) {
    seed.fill(0);
    kp.secFile.fill(0);
    return {
      ok: false,
      mode: 'seed-v1',
      errors: [
        `Secret File SHA3-256 mismatch (derived ${secSha3_256.slice(0, 16)}..., expected ${secShaMatch[1].slice(0, 16).toLowerCase()}...).`
      ],
      failingRows: [1],
      rowsChecked: 1,
      checksumsVerified: tag !== null ? 1 : 0
    };
  }

  return {
    ok: true,
    mode: 'seed-v1',
    seed,
    pubBytes: kp.pubFile,
    secBytes: kp.secFile,
    secSha3_256,
    fingerprint: kp.fingerprint,
    rowsChecked: 1,
    checksumsVerified: tag !== null ? 1 : 0,
    expectedFingerprintMatched: Boolean(fpMatch),
    expectedSha3Matched: Boolean(secShaMatch)
  };
}

function bytesToStdBase64(bytes) {
  let out = '';
  const step = 0x8000;
  for (let i = 0; i < bytes.length; i += step) {
    const chunk = bytes.subarray(i, Math.min(i + step, bytes.length));
    let bin = '';
    for (let j = 0; j < chunk.length; j++) bin += String.fromCharCode(chunk[j]);
    out += btoa(bin);
  }
  return out;
}

function stdBase64ToBytes(b64) {
  const clean = b64.replace(/\s+/g, '');
  if (clean.length === 0 || (clean.length % 4) !== 0 || !/^[A-Za-z0-9+/]+={0,2}$/.test(clean)) {
    throw new Error('Invalid Base64 encoding');
  }
  const bin = atob(clean);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function formatPaperKeyRows(secBytes) {
  const bytes = secBytes instanceof Uint8Array ? secBytes : new Uint8Array(secBytes);
  const parsed = pivaultParseSec(bytes);
  const secSha3_256 = bytesToHex(sha3_256(bytes));
  const b64 = bytesToStdBase64(bytes);
  const lineWidth = 48;
  const rows = [];

  for (let i = 0, rowIdx = 1; i < b64.length; i += lineWidth, rowIdx++) {
    const chunk = b64.slice(i, i + lineWidth);
    const rowHash = bytesToHex(sha3_256(asciiBytes(chunk))).slice(0, 4).toUpperCase();
    const num = String(rowIdx).padStart(3, '0');
    rows.push(`${num}  ${chunk}  [${rowHash}]`);
  }

  return {
    rows,
    text: rows.join('\n'),
    rowCount: rows.length,
    secSha3_256,
    fingerprint: parsed.fingerprint
  };
}

export function parsePaperKeyText(rawText) {
  if (typeof rawText !== 'string' || !rawText.trim()) {
    return {
      ok: false,
      mode: 'empty',
      errors: ['Paste your 1-line PIVAULT-SEED-V1 seed, legacy 480-row paper key, or raw Base64 to restore your .sec key.'],
      failingRows: [],
      rowsChecked: 0
    };
  }

  if (/^\s*PIVAULT-SEED-V1\b/im.test(rawText)) {
    return parseSeedPaperKey(rawText);
  }

  const rawLines = rawText.replace(/\r\n?/g, '\n').split('\n');
  let expectedSecSha3 = null;
  const parsedRows = [];
  const errors = [];
  const failingRowSet = new Set();

  // Optional Secret File SHA3-256 verification line anywhere in the pasted text
  const shaMatch = /(?:secret\s+file\s+)?sha3[-_\s]*256\s*[:=]?\s*([0-9a-fA-F]{64})\b/i.exec(rawText);
  if (shaMatch) {
    expectedSecSha3 = shaMatch[1].toLowerCase();
  }

  // Match numbered rows like: "001  UElWU0VD...  [A1B2]" or legacy "001  UElWU0VD..."
  const numberedRowRe = /^\s*(\d{1,4})\s+([^\s\[\]]+)(?:\s+\[([^\]]+)\])?\s*$/;

  for (let idx = 0; idx < rawLines.length; idx++) {
    const line = rawLines[idx].trim();
    if (!line) continue;
    const m = numberedRowRe.exec(line);
    if (m) {
      const rowNum = Number.parseInt(m[1], 10);
      const b64Chunk = m[2];
      const tag = m[3] ? m[3].toUpperCase() : null;
      parsedRows.push({ rowNum, b64Chunk, tag, lineNo: idx + 1 });
    }
  }

  let mode = 'numbered';
  let combinedB64 = '';
  let checksumsVerified = 0;

  if (parsedRows.length > 0) {
    // Verify row numbering, Base64 alphabet, and per-row or legacy 8-row block [XXXX] checksums
    const seenRowNums = new Set();
    let pendingGroup = [];

    for (let i = 0; i < parsedRows.length; i++) {
      const r = parsedRows[i];
      const rowLabel = String(r.rowNum).padStart(3, '0');
      if (seenRowNums.has(r.rowNum)) {
        errors.push(`Row ${rowLabel}: duplicate row number.`);
        failingRowSet.add(r.rowNum);
      } else {
        seenRowNums.add(r.rowNum);
      }

      if (i > 0 && r.rowNum !== parsedRows[i - 1].rowNum + 1) {
        const expectedNum = parsedRows[i - 1].rowNum + 1;
        errors.push(`Row sequence gap before row ${rowLabel} (expected row ${String(expectedNum).padStart(3, '0')}).`);
        failingRowSet.add(r.rowNum);
      }

      if (!/^[A-Za-z0-9+/=]+$/.test(r.b64Chunk)) {
        errors.push(`Row ${rowLabel}: contains invalid Base64 characters.`);
        failingRowSet.add(r.rowNum);
      }

      pendingGroup.push(r);

      if (r.tag !== null) {
        if (pendingGroup.length === 1) {
          const computed = bytesToHex(sha3_256(asciiBytes(r.b64Chunk))).slice(0, 4).toUpperCase();
          if (computed !== r.tag) {
            errors.push(`Row ${rowLabel}: checksum mismatch (expected [${computed}], got [${r.tag}]).`);
            failingRowSet.add(r.rowNum);
          } else {
            checksumsVerified++;
          }
        } else {
          // Legacy 8-row block checksum compatibility
          const blockStr = pendingGroup.map((x) => x.b64Chunk).join('');
          const computed = bytesToHex(sha3_256(asciiBytes(blockStr))).slice(0, 4).toUpperCase();
          if (computed !== r.tag) {
            const firstLabel = String(pendingGroup[0].rowNum).padStart(3, '0');
            errors.push(
              `Rows ${firstLabel}-${rowLabel}: 8-row block checksum mismatch (expected [${computed}], got [${r.tag}]).`
            );
            for (const x of pendingGroup) failingRowSet.add(x.rowNum);
          } else {
            checksumsVerified++;
          }
        }
        pendingGroup = [];
      }
    }

    if (parsedRows[0].rowNum !== 1) {
      errors.push(`Rows should begin at 001 (first pasted row is ${String(parsedRows[0].rowNum).padStart(3, '0')}).`);
      failingRowSet.add(parsedRows[0].rowNum);
    }

    if (errors.length > 0) {
      return {
        ok: false,
        mode,
        errors,
        failingRows: Array.from(failingRowSet).sort((a, b) => a - b),
        rowsChecked: parsedRows.length,
        checksumsVerified
      };
    }

    combinedB64 = parsedRows.map((r) => r.b64Chunk).join('');
  } else {
    // Raw Base64 fallback (ignoring any optional SHA3-256 verification line)
    mode = 'raw-base64';
    const filteredLines = rawLines.filter((l) => !/(?:secret\s+file\s+)?sha3[-_\s]*256/i.test(l));
    combinedB64 = filteredLines.join('').replace(/\s+/g, '');
  }

  let secBytes;
  try {
    secBytes = stdBase64ToBytes(combinedB64);
  } catch (err) {
    return {
      ok: false,
      mode,
      errors: [`Base64 decode failed: ${err.message}`],
      failingRows: [],
      rowsChecked: parsedRows.length,
      checksumsVerified
    };
  }

  if (secBytes.byteLength !== PIVAULT_CONSTANTS.SEC_FILE_BYTES) {
    const gotLen = secBytes.byteLength;
    secBytes.fill(0);
    return {
      ok: false,
      mode,
      errors: [
        `Incomplete or oversized key: decoded ${gotLen.toLocaleString()} B (expected exactly ${PIVAULT_CONSTANTS.SEC_FILE_BYTES.toLocaleString()} B across 480 rows).`
      ],
      failingRows: [],
      rowsChecked: parsedRows.length,
      checksumsVerified
    };
  }

  let parsed;
  try {
    parsed = pivaultParseSec(secBytes);
  } catch (err) {
    secBytes.fill(0);
    return {
      ok: false,
      mode,
      errors: [`Invalid .sec binary structure: ${err.message}`],
      failingRows: [],
      rowsChecked: parsedRows.length,
      checksumsVerified
    };
  }

  const secSha3_256 = bytesToHex(sha3_256(secBytes));
  if (expectedSecSha3 && secSha3_256 !== expectedSecSha3) {
    secBytes.fill(0);
    return {
      ok: false,
      mode,
      errors: [
        `Secret File SHA3-256 mismatch (computed ${secSha3_256.slice(0, 16)}..., expected ${expectedSecSha3.slice(0, 16)}...).`
      ],
      failingRows: [],
      rowsChecked: parsedRows.length,
      checksumsVerified
    };
  }

  return {
    ok: true,
    mode,
    secBytes,
    secSha3_256,
    fingerprint: parsed.fingerprint,
    rowsChecked: parsedRows.length,
    checksumsVerified,
    expectedSha3Matched: Boolean(expectedSecSha3)
  };
}

// ---------------------------------------------------------------------------
// 9. Optional Passphrase Wrapping for .sec Keys (PIVSENC1: PBKDF2-SHA256 + AES-256-GCM)
//    Format: "PIVSENC1" (8 B) || salt (16 B) || iv (12 B) || uint32BE iters (4 B) || AES-256-GCM(key, iv, sec, aad=header40)
// ---------------------------------------------------------------------------

const SHA256_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]);

function sha256PureJs(msg) {
  const len = msg.length;
  const totalLen = ((len + 9 + 63) >>> 6) << 6;
  const buf = new Uint8Array(totalLen);
  buf.set(msg, 0);
  buf[len] = 0x80;
  const bitLenHi = Math.floor((len * 8) / 4294967296);
  const bitLenLo = (len * 8) >>> 0;
  writeU32BE(buf, totalLen - 8, bitLenHi);
  writeU32BE(buf, totalLen - 4, bitLenLo);

  let h0 = 0x6a09e667, h1 = 0xbb67ae85, h2 = 0x3c6ef372, h3 = 0xa54ff53a;
  let h4 = 0x510e527f, h5 = 0x9b05688c, h6 = 0x1f83d9ab, h7 = 0x5be0cd19;
  const w = new Uint32Array(64);

  for (let off = 0; off < totalLen; off += 64) {
    for (let i = 0; i < 16; i++) {
      w[i] = readU32BE(buf, off + (i << 2));
    }
    for (let i = 16; i < 64; i++) {
      const s0 = ((w[i - 15] >>> 7) | (w[i - 15] << 25)) ^ ((w[i - 15] >>> 18) | (w[i - 15] << 14)) ^ (w[i - 15] >>> 3);
      const s1 = ((w[i - 2] >>> 17) | (w[i - 2] << 15)) ^ ((w[i - 2] >>> 19) | (w[i - 2] << 13)) ^ (w[i - 2] >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }
    let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
    for (let i = 0; i < 64; i++) {
      const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
      const ch = (e & f) ^ (~e & g);
      const temp1 = (h + S1 + ch + SHA256_K[i] + w[i]) >>> 0;
      const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
      const maj = (a & b) ^ (a & c) ^ (b & c);
      const temp2 = (S0 + maj) >>> 0;
      h = g; g = f; f = e; e = (d + temp1) >>> 0;
      d = c; c = b; b = a; a = (temp1 + temp2) >>> 0;
    }
    h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0; h3 = (h3 + d) >>> 0;
    h4 = (h4 + e) >>> 0; h5 = (h5 + f) >>> 0; h6 = (h6 + g) >>> 0; h7 = (h7 + h) >>> 0;
  }

  const out = new Uint8Array(32);
  writeU32BE(out, 0, h0); writeU32BE(out, 4, h1); writeU32BE(out, 8, h2); writeU32BE(out, 12, h3);
  writeU32BE(out, 16, h4); writeU32BE(out, 20, h5); writeU32BE(out, 24, h6); writeU32BE(out, 28, h7);
  return out;
}

function hmacSha256PureJs(keyBytes, msg) {
  const keyBlock = new Uint8Array(64);
  if (keyBytes.length > 64) {
    keyBlock.set(sha256PureJs(keyBytes), 0);
  } else {
    keyBlock.set(keyBytes, 0);
  }
  const inner = new Uint8Array(64 + msg.length);
  const outer = new Uint8Array(64 + 32);
  for (let i = 0; i < 64; i++) {
    inner[i] = keyBlock[i] ^ 0x36;
    outer[i] = keyBlock[i] ^ 0x5c;
  }
  inner.set(msg, 64);
  outer.set(sha256PureJs(inner), 64);
  const mac = sha256PureJs(outer);
  keyBlock.fill(0);
  inner.fill(0);
  outer.fill(0);
  return mac;
}

function pbkdf2Sha256PureJs(passBytes, salt, iterations) {
  const saltBlock = new Uint8Array(salt.length + 4);
  saltBlock.set(salt, 0);
  writeU32BE(saltBlock, salt.length, 1);
  let u = hmacSha256PureJs(passBytes, saltBlock);
  const t = new Uint8Array(u);
  for (let iter = 2; iter <= iterations; iter++) {
    u = hmacSha256PureJs(passBytes, u);
    for (let i = 0; i < 32; i++) t[i] ^= u[i];
  }
  saltBlock.fill(0);
  u.fill(0);
  return t;
}

async function derivePassphraseKey32(passphrase, salt, iterations, forcePureJs = false) {
  const passBytes = TEXT_ENCODER.encode(passphrase);
  const subtle = !forcePureJs && globalThis.crypto && globalThis.crypto.subtle;
  try {
    if (subtle) {
      const baseKey = await subtle.importKey(
        'raw',
        passBytes,
        { name: 'PBKDF2' },
        false,
        ['deriveBits']
      );
      const bits = await subtle.deriveBits(
        { name: 'PBKDF2', hash: 'SHA-256', salt, iterations },
        baseKey,
        256
      );
      return { key32: new Uint8Array(bits), isFallback: false };
    }
    return { key32: pbkdf2Sha256PureJs(passBytes, salt, iterations), isFallback: true };
  } finally {
    passBytes.fill(0);
  }
}

export function isPassphraseWrappedSec(bytes) {
  const C = PIVAULT_CONSTANTS;
  if (!(bytes instanceof Uint8Array)) {
    if (bytes instanceof ArrayBuffer) bytes = new Uint8Array(bytes);
    else return false;
  }
  return bytes.byteLength >= C.SEC_ENC_HDR_BYTES + C.TAG_BYTES &&
    ctMemEq(bytes.subarray(0, 8), PIV_SEC_ENC_MAGIC_BYTES);
}

export async function wrapSecWithPassphrase(secBytes, passphrase, options = {}) {
  const C = PIVAULT_CONSTANTS;
  const rawSec = secBytes instanceof Uint8Array ? secBytes : new Uint8Array(secBytes);
  const parsed = pivaultParseSec(rawSec);
  if (typeof passphrase !== 'string' || passphrase.length === 0) {
    throw new Error('Passphrase must be a non-empty string');
  }
  const iterations = options.iterations ?? C.SEC_ENC_PBKDF2_ITERS;
  if (
    !Number.isSafeInteger(iterations) ||
    iterations < C.SEC_ENC_MIN_ITERS ||
    iterations > C.SEC_ENC_MAX_ITERS
  ) {
    throw new Error(`Invalid PBKDF2 iteration count: ${iterations} (must be ${C.SEC_ENC_MIN_ITERS}..${C.SEC_ENC_MAX_ITERS})`);
  }
  const forcePureJs = Boolean(options.forcePureJs);

  const salt = randomBytes(C.SEC_ENC_SALT_BYTES);
  const iv = randomBytes(C.SEC_ENC_IV_BYTES);
  const header40 = new Uint8Array(C.SEC_ENC_HDR_BYTES);
  header40.set(PIV_SEC_ENC_MAGIC_BYTES, 0);
  header40.set(salt, 8);
  header40.set(iv, 24);
  writeU32BE(header40, 36, iterations);

  const { key32, isFallback: kdfFallback } = await derivePassphraseKey32(passphrase, salt, iterations, forcePureJs);
  try {
    const aead = await createAes256GcmContext(key32, forcePureJs);
    const ctWithTag = await aead.encryptChunk(iv, header40, rawSec);
    const wrappedBytes = concatBytes(header40, ctWithTag);
    return {
      wrappedBytes,
      iterations,
      fingerprint: parsed.fingerprint,
      backend: kdfFallback || aead.isFallback
        ? 'Pure-JS PBKDF2-SHA256 + AES-256-GCM (non-constant-time offline fallback)'
        : 'WebCrypto PBKDF2-SHA256 + AES-256-GCM',
      isFallback: Boolean(kdfFallback || aead.isFallback)
    };
  } finally {
    key32.fill(0);
  }
}

export async function unwrapSecWithPassphrase(wrappedBytes, passphrase, options = {}) {
  const C = PIVAULT_CONSTANTS;
  const raw = wrappedBytes instanceof Uint8Array ? wrappedBytes : new Uint8Array(wrappedBytes);
  if (!isPassphraseWrappedSec(raw)) {
    throw new Error('Not a valid passphrase-protected .sec key (expected PIVSENC1 header)');
  }
  if (typeof passphrase !== 'string' || passphrase.length === 0) {
    throw new Error('Enter the passphrase to unlock this encrypted .sec key');
  }

  const header40 = raw.subarray(0, C.SEC_ENC_HDR_BYTES);
  const salt = raw.subarray(8, 24);
  const iv = raw.subarray(24, 36);
  const iterations = readU32BE(raw, 36);
  if (iterations < C.SEC_ENC_MIN_ITERS || iterations > C.SEC_ENC_MAX_ITERS) {
    throw new Error(`Unsupported PBKDF2 iteration count in PIVSENC1 header (${iterations})`);
  }
  const ctWithTag = raw.subarray(C.SEC_ENC_HDR_BYTES);
  if (ctWithTag.byteLength !== C.SEC_FILE_BYTES + C.TAG_BYTES) {
    throw new Error('Invalid encrypted .sec payload length');
  }

  const forcePureJs = Boolean(options.forcePureJs);
  const { key32, isFallback: kdfFallback } = await derivePassphraseKey32(passphrase, salt, iterations, forcePureJs);
  let secBytes = null;
  try {
    const aead = await createAes256GcmContext(key32, forcePureJs);
    try {
      secBytes = await aead.decryptChunk(iv, header40, ctWithTag);
    } catch {
      throw new Error('Incorrect passphrase or corrupted encrypted .sec file');
    }
    const parsed = pivaultParseSec(secBytes);
    return {
      secBytes,
      parsed,
      fingerprint: parsed.fingerprint,
      iterations,
      backend: kdfFallback || aead.isFallback
        ? 'Pure-JS PBKDF2-SHA256 + AES-256-GCM (non-constant-time offline fallback)'
        : 'WebCrypto PBKDF2-SHA256 + AES-256-GCM',
      isFallback: Boolean(kdfFallback || aead.isFallback)
    };
  } catch (err) {
    if (secBytes) secBytes.fill(0);
    throw err;
  } finally {
    key32.fill(0);
  }
}
