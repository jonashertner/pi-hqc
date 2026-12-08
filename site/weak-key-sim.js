/**
 * brave.new Live Cryptographic Visualizers
 *
 * 1. WeakKeyCollapseVisualizer (ObsidianUI Spotlight Vertical Status Bars):
 *    Runs 100% REAL GF(2)[X]/(X^n - 1) cyclic convolution, REAL Lemire unbiased
 *    Fisher-Yates permutation pi, and REAL FWHT RM(1,7)^m ML block decoding live
 *    in the browser:
 *      - Raw Cyclic NIST HQC-128 (n=17669, n1=46, m=3, delta=15, w=66, wr=we=75)
 *      - pi-HQC-128 (n=26947, n1=28, m=5, delta=6, w=67, wr=67, we=134)
 *    Renders interactive Spotlight Vertical Status Bars with sibling dimming,
 *    bottom-anchored hover/focus lift, and live monochrome block tooltips.
 *
 * 2. LemireBiasVisualizer:
 *    Live exact-arithmetic + empirical histogram comparing Naive Modulo (% range)
 *    against Exact Unbiased Lemire Rejection Sampling (0.0 TV/KL divergence).
 */

import {
  PIHQC_PARAMS,
  createShake256,
  gf2xMulBySupport,
  rmDecodeBlock,
  samplePermUnbiased
} from './crypto-engine.js';

// Raw Official NIST HQC-128 parameters (NIST IR 8545)
const RAW_HQC128 = Object.freeze({
  name: 'Raw Cyclic NIST HQC-128',
  n: 17669,
  nU32: 553,               // ceil(17669 / 32)
  lastU32Mask: 0x0000001f, // (1 << (17669 & 31)) - 1 = (1 << 5) - 1
  n1: 46,
  delta: 15,
  m: 3,
  n2: 384,                 // 128 * 3
  nCode: 17664,
  w: 66,
  wr: 75,
  we: 75
});

const PI_HQC128 = PIHQC_PARAMS[128];

// Fast PRNG (xoshiro128**) seeded from crypto.getRandomValues for live visual trials
// (Note: pi permutation still uses real SHAKE256 + Lemire unbiased rejection sampling!)
function createFastRng() {
  const s = new Uint32Array(4);
  if (globalThis.crypto && globalThis.crypto.getRandomValues) {
    globalThis.crypto.getRandomValues(s);
  } else {
    s[0] = 0x243f6a88; s[1] = 0x85a308d3; s[2] = 0x13198a2e; s[3] = 0x03707344;
  }
  if ((s[0] | s[1] | s[2] | s[3]) === 0) s[0] = 1;

  function nextU32() {
    const t = Math.imul(s[1], 5);
    const result = Math.imul((t << 7) | (t >>> 25), 9) >>> 0;
    const u = (s[1] << 9) >>> 0;
    s[2] ^= s[0];
    s[3] ^= s[1];
    s[1] ^= s[2];
    s[0] ^= s[3];
    s[2] ^= u;
    s[3] = ((s[3] << 11) | (s[3] >>> 21)) >>> 0;
    return result;
  }

  function nextRange(range) {
    let x = nextU32();
    let l = Math.imul(x, range) >>> 0;
    if (l < range) {
      const thresh = (4294967296 - range) % range;
      while (l < thresh) {
        x = nextU32();
        l = Math.imul(x, range) >>> 0;
      }
    }
    return Math.floor((x * range) / 4294967296);
  }

  function sampleDistinctSupport(n, weight) {
    const used = new Uint8Array(n);
    const out = new Uint32Array(weight);
    let count = 0;
    while (count < weight) {
      const idx = nextRange(n);
      if (used[idx] === 0) {
        used[idx] = 1;
        out[count++] = idx;
      }
    }
    return out;
  }

  return { nextU32, nextRange, sampleDistinctSupport };
}

function buildKeySupport(keyType, n, w, rng) {
  const supp = new Uint32Array(w);
  if (keyType === 'burst') {
    for (let i = 0; i < w; i++) supp[i] = i;
  } else if (keyType === 'stride128') {
    for (let i = 0; i < w; i++) supp[i] = (128 * i) % n;
  } else {
    return rng.sampleDistinctSupport(n, w);
  }
  return supp;
}

function supportToPoly(supp, nU32) {
  const poly = new Uint32Array(nU32);
  for (let i = 0; i < supp.length; i++) {
    const idx = supp[i];
    poly[idx >>> 5] |= (1 << (idx & 31)) >>> 0;
  }
  return poly;
}

function popcount32(v) {
  v = v - ((v >>> 1) & 0x55555555);
  v = (v & 0x33333333) + ((v >>> 2) & 0x33333333);
  return (Math.imul((v + (v >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24);
}

function polyWeight(poly) {
  let wt = 0;
  for (let i = 0; i < poly.length; i++) wt += popcount32(poly[i]);
  return wt;
}

function applyPermTruncLocal(inPoly, perm, nCode) {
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

/**
 * Executes 1 genuine Raw Cyclic NIST HQC-128 decoding trial (all-zero codeword + e')
 * using real cyclic convolution + real 46x RM(1,7)^3 FWHT ML decoding.
 */
export function runRawHqc128Trial(keyType, rng) {
  const p = RAW_HQC128;
  const suppX = buildKeySupport(keyType, p.n, p.w, rng);
  const suppY = keyType === 'random' ? rng.sampleDistinctSupport(p.n, p.w) : suppX;
  const polyX = supportToPoly(suppX, p.nU32);
  const polyY = keyType === 'random' ? supportToPoly(suppY, p.nU32) : polyX;

  const suppR1 = rng.sampleDistinctSupport(p.n, p.wr);
  const suppR2 = rng.sampleDistinctSupport(p.n, p.wr);
  const suppE = rng.sampleDistinctSupport(p.n, p.we);

  // e' = x * r2 + y * r1 + e in F_2[X]/(X^17669 - 1)
  const xr2 = gf2xMulBySupport(polyX, suppR2, p.n, p.nU32, p.lastU32Mask);
  const yr1 = gf2xMulBySupport(polyY, suppR1, p.n, p.nU32, p.lastU32Mask);
  const ePoly = supportToPoly(suppE, p.nU32);

  const err = new Uint32Array(p.nU32);
  for (let i = 0; i < p.nU32; i++) {
    err[i] = (xr2[i] ^ yr1[i] ^ ePoly[i]) >>> 0;
  }

  const totalWt = polyWeight(err);
  const blockWeights = new Uint16Array(p.n1);
  const blockFailed = new Uint8Array(p.n1);
  let failedBlocks = 0;

  // Each RM(1,7)^3 block is 384 bits = 12 Uint32 words
  for (let b = 0; b < p.n1; b++) {
    const off = b * 12;
    let bwt = 0;
    for (let k = 0; k < 12; k++) bwt += popcount32(err[off + k]);
    blockWeights[b] = bwt;
    const decByte = rmDecodeBlock(err, off, p.m);
    if (decByte !== 0) {
      blockFailed[b] = 1;
      failedBlocks++;
    }
  }

  return {
    totalWt,
    n: p.n,
    n1: p.n1,
    n2: p.n2,
    delta: p.delta,
    blockWeights,
    blockFailed,
    failedBlocks,
    kemFailed: failedBlocks > p.delta
  };
}

/**
 * Executes 1 genuine pi-HQC-128 decoding trial (all-zero codeword + Trunc(pi(e')))
 * using real cyclic convolution, real SHAKE256 + Lemire Fisher-Yates pi,
 * and real 28x RM(1,7)^5 FWHT ML decoding.
 */
export function runPiHqc128Trial(keyType, rng, trialCounter) {
  const p = PI_HQC128;
  const suppX = buildKeySupport(keyType, p.n, p.w, rng);
  const suppY = keyType === 'random' ? rng.sampleDistinctSupport(p.n, p.w) : suppX;
  const polyX = supportToPoly(suppX, p.nU32);
  const polyY = keyType === 'random' ? supportToPoly(suppY, p.nU32) : polyX;

  const suppR1 = rng.sampleDistinctSupport(p.n, p.wr);
  const suppR2 = rng.sampleDistinctSupport(p.n, p.wr);
  const suppE = rng.sampleDistinctSupport(p.n, p.we);

  // e' = x * r2 + y * r1 + e in F_2[X]/(X^26947 - 1)
  const xr2 = gf2xMulBySupport(polyX, suppR2, p.n, p.nU32, p.lastU32Mask);
  const yr1 = gf2xMulBySupport(polyY, suppR1, p.n, p.nU32, p.lastU32Mask);
  const ePoly = supportToPoly(suppE, p.nU32);

  const err = new Uint32Array(p.nU32);
  for (let i = 0; i < p.nU32; i++) {
    err[i] = (xr2[i] ^ yr1[i] ^ ePoly[i]) >>> 0;
  }

  // Real SHAKE256 + exact Lemire 32-bit rejection-sampled Fisher-Yates permutation pi
  const seedBuf = new Uint8Array(16);
  const r0 = rng.nextU32(), r1 = rng.nextU32(), r2 = rng.nextU32();
  seedBuf[0] = r0 & 0xff; seedBuf[1] = (r0 >>> 8) & 0xff; seedBuf[2] = (r0 >>> 16) & 0xff; seedBuf[3] = (r0 >>> 24) & 0xff;
  seedBuf[4] = r1 & 0xff; seedBuf[5] = (r1 >>> 8) & 0xff; seedBuf[6] = (r1 >>> 16) & 0xff; seedBuf[7] = (r1 >>> 24) & 0xff;
  seedBuf[8] = r2 & 0xff; seedBuf[9] = (r2 >>> 8) & 0xff; seedBuf[10] = (r2 >>> 16) & 0xff; seedBuf[11] = (r2 >>> 24) & 0xff;
  seedBuf[12] = trialCounter & 0xff; seedBuf[13] = (trialCounter >>> 8) & 0xff;
  seedBuf[14] = (trialCounter >>> 16) & 0xff; seedBuf[15] = (trialCounter >>> 24) & 0xff;

  const xof = createShake256().absorb(seedBuf).finalize();
  const perm = samplePermUnbiased(xof, p.n, p.nCode);
  const permErr = applyPermTruncLocal(err, perm, p.nCode);

  const totalWt = polyWeight(err);
  const blockWeights = new Uint16Array(p.n1);
  const blockFailed = new Uint8Array(p.n1);
  let failedBlocks = 0;

  // Each RM(1,7)^5 block is 640 bits = 20 Uint32 words
  for (let b = 0; b < p.n1; b++) {
    const off = b * 20;
    let bwt = 0;
    for (let k = 0; k < 20; k++) bwt += popcount32(permErr[off + k]);
    blockWeights[b] = bwt;
    const decByte = rmDecodeBlock(permErr, off, p.mRm);
    if (decByte !== 0) {
      blockFailed[b] = 1;
      failedBlocks++;
    }
  }

  return {
    totalWt,
    n: p.n,
    wDet: p.wDet,
    n1: p.n1,
    n2: p.n2,
    delta: p.delta,
    blockWeights,
    blockFailed,
    failedBlocks,
    kemFailed: failedBlocks > p.delta
  };
}

// ---------------------------------------------------------------------------
// Visualizer 1: ObsidianUI Interactive Spotlight Vertical Status Bars
// ---------------------------------------------------------------------------

export class WeakKeyCollapseVisualizer {
  constructor(els, onStatsUpdate) {
    this.els = els;
    this.onStatsUpdate = onStatsUpdate || (() => {});
    this.rng = createFastRng();

    this.mode = 'side-by-side'; // 'side-by-side' | 'raw' | 'pihqc'
    this.keyType = 'burst';     // 'burst' | 'stride128' | 'random'
    this.reducedMotion =
      typeof window !== 'undefined' &&
      typeof window.matchMedia === 'function' &&
      window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    this.running = !this.reducedMotion;
    this.timerId = null;
    this.trialIntervalMs = 460;
    this.activeHover = null; // { kind: 'raw' | 'pihqc', index: number } | null
    this.pinnedBar = null;   // { kind: 'raw' | 'pihqc', index: number } | null
    this.pulseTimer = null;

    this.rawBarNodes = [];
    this.piBarNodes = [];

    this._buildBars('raw', RAW_HQC128.n1, this.els.rawBars, this.rawBarNodes);
    this._buildBars('pihqc', PI_HQC128.n1, this.els.piBars, this.piBarNodes);
    this._setStaticLimits();
    this._bindOutsideUnpin();

    this.resetStats();
    this.stepOnce();
  }

  _bindOutsideUnpin() {
    if (typeof document === 'undefined') return;
    document.addEventListener('click', (e) => {
      if (!this.pinnedBar) return;
      const inRaw = this.els.rawWell && this.els.rawWell.contains(e.target);
      const inPi = this.els.piWell && this.els.piWell.contains(e.target);
      if (!inRaw && !inPi) {
        this._clearPin();
      }
    });
  }

  _setStaticLimits() {
    // Raw scale max = 32 blocks (RS limit 15 => 46.875%), pi-HQC scale max = 12 (RS limit 6 => 50%)
    if (this.els.rawGaugeLimit) {
      this.els.rawGaugeLimit.style.setProperty('--limit-x', `${(RAW_HQC128.delta / 32) * 100}%`);
    }
    if (this.els.piGaugeLimit) {
      this.els.piGaugeLimit.style.setProperty('--limit-x', `${(PI_HQC128.delta / 12) * 100}%`);
    }
  }

  _buildBars(kind, count, container, store) {
    if (!container) return;
    container.innerHTML = '';
    const frag = document.createDocumentFragment();
    for (let i = 0; i < count; i++) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = kind === 'pihqc' ? 'status-bar is-safe-pi' : 'status-bar';
      btn.dataset.kind = kind;
      btn.dataset.idx = String(i);
      btn.setAttribute('aria-label', `${kind === 'raw' ? 'Standard HQC' : 'pi-HQC'} block ${i + 1}`);

      const dot = document.createElement('span');
      dot.className = 'status-bar-dot';
      dot.setAttribute('aria-hidden', 'true');

      const fill = document.createElement('span');
      fill.className = 'status-bar-fill';
      fill.setAttribute('aria-hidden', 'true');

      btn.appendChild(dot);
      btn.appendChild(fill);

      btn.addEventListener('pointerenter', (e) => {
        if (e.pointerType !== 'touch') this._activateBar(kind, i, false);
      });
      btn.addEventListener('focus', () => this._activateBar(kind, i, false));
      btn.addEventListener('click', (e) => {
        e.stopPropagation();
        if (this.pinnedBar && this.pinnedBar.kind === kind && this.pinnedBar.index === i) {
          this._clearPin();
        } else {
          this._pinBar(kind, i);
        }
      });
      btn.addEventListener('blur', () => {
        if (this.pinnedBar && this.pinnedBar.kind === kind && this.pinnedBar.index === i) return;
        if (this.activeHover && this.activeHover.kind === kind && this.activeHover.index === i) {
          this._clearSpotlight(kind);
        }
      });

      frag.appendChild(btn);
      store.push(btn);
    }
    container.appendChild(frag);

    container.addEventListener('pointerleave', () => {
      this._clearSpotlight(kind);
    });
  }

  _pinBar(kind, index) {
    this._clearPin(true);
    this.pinnedBar = { kind, index };
    this._activateBar(kind, index, true);
  }

  _clearPin(silent = false) {
    if (!this.pinnedBar) return;
    const prev = this.pinnedBar;
    this.pinnedBar = null;
    const nodes = prev.kind === 'raw' ? this.rawBarNodes : this.piBarNodes;
    if (nodes[prev.index]) {
      nodes[prev.index].classList.remove('is-pinned');
      nodes[prev.index].setAttribute('aria-pressed', 'false');
    }
    if (!silent) {
      this._clearSpotlight(prev.kind);
    }
  }

  _activateBar(kind, index, isPinnedAction = false) {
    const isRaw = kind === 'raw';
    const container = isRaw ? this.els.rawBars : this.els.piBars;
    const nodes = isRaw ? this.rawBarNodes : this.piBarNodes;
    if (!container || !nodes[index]) return;

    // Clear the other panel's spotlight if active (unless pinned on the other panel during non-pin hover)
    const otherKind = isRaw ? 'pihqc' : 'raw';
    if (this.activeHover && this.activeHover.kind === otherKind) {
      if (!this.pinnedBar || this.pinnedBar.kind !== otherKind || isPinnedAction) {
        this._clearSpotlight(otherKind);
      }
    }

    this.activeHover = { kind, index };
    container.classList.add('has-active');
    for (let i = 0; i < nodes.length; i++) {
      const match = i === index;
      const pinnedHere = Boolean(this.pinnedBar && this.pinnedBar.kind === kind && this.pinnedBar.index === i);
      nodes[i].classList.toggle('is-spotlight', match);
      nodes[i].classList.toggle('is-pinned', pinnedHere);
      nodes[i].setAttribute('aria-pressed', pinnedHere ? 'true' : 'false');
    }
    this._renderTooltip(kind, index);
  }

  _clearSpotlight(kind) {
    if (this.pinnedBar && this.pinnedBar.kind === kind) {
      // Restore the pinned bar smoothly when pointer leaves
      this._activateBar(kind, this.pinnedBar.index, false);
      return;
    }

    const isRaw = kind === 'raw';
    const container = isRaw ? this.els.rawBars : this.els.piBars;
    const nodes = isRaw ? this.rawBarNodes : this.piBarNodes;
    const tip = isRaw ? this.els.rawTip : this.els.piTip;

    if (container) container.classList.remove('has-active');
    for (let i = 0; i < nodes.length; i++) {
      nodes[i].classList.remove('is-spotlight', 'is-pinned');
      nodes[i].setAttribute('aria-pressed', 'false');
    }
    if (tip) {
      tip.classList.remove('is-visible');
      tip.setAttribute('aria-hidden', 'true');
    }
    if (this.activeHover && this.activeHover.kind === kind) {
      this.activeHover = null;
    }
  }

  _renderTooltip(kind, index) {
    const isRaw = kind === 'raw';
    const last = isRaw ? this.rawStats.last : this.piStats.last;
    const well = isRaw ? this.els.rawWell : this.els.piWell;
    const tip = isRaw ? this.els.rawTip : this.els.piTip;
    const nodes = isRaw ? this.rawBarNodes : this.piBarNodes;
    const bar = nodes[index];
    if (!last || !well || !tip || !bar) return;

    const wt = last.blockWeights[index];
    const n2 = last.n2;
    const failed = last.blockFailed[index] === 1;
    const numStr = String(index + 1).padStart(2, '0');
    const isPinned = Boolean(this.pinnedBar && this.pinnedBar.kind === kind && this.pinnedBar.index === index);

    tip.innerHTML =
      `<span>#${numStr}</span>` +
      `<span class="tip-sep">&middot;</span>` +
      `<span>${wt}/${n2} err</span>` +
      `<span class="tip-sep">&middot;</span>` +
      `<span class="${failed ? 'tip-state-fail' : 'tip-state-safe'}">${failed ? 'BREACHED' : 'SAFE'}</span>` +
      (isPinned ? `<span class="tip-pin">PIN</span>` : '');
    tip.setAttribute('aria-hidden', 'false');
    tip.classList.add('is-visible');

    // Clamp popover strictly inside BOTH the recessed well AND viewport down to 320px
    const wellRect = well.getBoundingClientRect();
    const barRect = bar.getBoundingClientRect();
    const tipW = tip.offsetWidth || 190;
    const rawCenter = (barRect.left - wellRect.left) + (barRect.width * 0.5);
    const pad = 6;
    let minX = (tipW * 0.5) + pad;
    let maxX = wellRect.width - (tipW * 0.5) - pad;
    if (typeof window !== 'undefined') {
      const vpMin = (4 - wellRect.left) + (tipW * 0.5);
      const vpMax = (window.innerWidth - 4 - wellRect.left) - (tipW * 0.5);
      minX = Math.max(minX, vpMin);
      maxX = Math.min(maxX, vpMax);
    }
    const clampedX = maxX < minX ? wellRect.width * 0.5 : Math.max(minX, Math.min(maxX, rawCenter));
    tip.style.setProperty('--tip-x', `${clampedX.toFixed(1)}px`);
  }

  resetStats() {
    this.trialCount = 0;
    this.rawStats = { trials: 0, failures: 0, totalFailedBlocks: 0, maxFailedBlocks: 0, last: null };
    this.piStats = { trials: 0, failures: 0, totalFailedBlocks: 0, maxFailedBlocks: 0, maxWt: 0, last: null };
  }

  setMode(mode) {
    this.mode = mode;
    if (this.els.grid) {
      this.els.grid.dataset.view = mode;
    }
    this._clearPin();
    this._clearSpotlight('raw');
    this._clearSpotlight('pihqc');
    this._emitStats();
  }

  setKeyType(keyType) {
    this.keyType = keyType;
    this.resetStats();
    this.stepOnce();
  }

  setRunning(running) {
    this.running = running;
    if (running && !this.timerId) this.start();
    this._emitStats();
  }

  stepOnce() {
    this.trialCount++;
    const rawRes = runRawHqc128Trial(this.keyType, this.rng);
    const piRes = runPiHqc128Trial(this.keyType, this.rng, this.trialCount);

    this.rawStats.trials++;
    if (rawRes.kemFailed) this.rawStats.failures++;
    this.rawStats.totalFailedBlocks += rawRes.failedBlocks;
    if (rawRes.failedBlocks > this.rawStats.maxFailedBlocks) {
      this.rawStats.maxFailedBlocks = rawRes.failedBlocks;
    }
    this.rawStats.last = rawRes;

    this.piStats.trials++;
    if (piRes.kemFailed) this.piStats.failures++;
    this.piStats.totalFailedBlocks += piRes.failedBlocks;
    if (piRes.failedBlocks > this.piStats.maxFailedBlocks) {
      this.piStats.maxFailedBlocks = piRes.failedBlocks;
    }
    if (piRes.totalWt > this.piStats.maxWt) this.piStats.maxWt = piRes.totalWt;
    this.piStats.last = piRes;

    this._renderAll();
    this._triggerBurstPulse();
    this._emitStats();
  }

  _triggerBurstPulse() {
    if (this.reducedMotion) return;
    const containers = [this.els.rawBars, this.els.piBars].filter(Boolean);
    containers.forEach((c) => {
      c.classList.remove('is-pulsing');
      void c.offsetWidth;
      c.classList.add('is-pulsing');
    });
    if (this.pulseTimer) clearTimeout(this.pulseTimer);
    this.pulseTimer = setTimeout(() => {
      containers.forEach((c) => c.classList.remove('is-pulsing'));
      this.pulseTimer = null;
    }, 360);
  }

  runBurst(count = 50) {
    for (let i = 0; i < count; i++) {
      this.trialCount++;
      const rawRes = runRawHqc128Trial(this.keyType, this.rng);
      const piRes = runPiHqc128Trial(this.keyType, this.rng, this.trialCount);

      this.rawStats.trials++;
      if (rawRes.kemFailed) this.rawStats.failures++;
      this.rawStats.totalFailedBlocks += rawRes.failedBlocks;
      if (rawRes.failedBlocks > this.rawStats.maxFailedBlocks) {
        this.rawStats.maxFailedBlocks = rawRes.failedBlocks;
      }
      this.rawStats.last = rawRes;

      this.piStats.trials++;
      if (piRes.kemFailed) this.piStats.failures++;
      this.piStats.totalFailedBlocks += piRes.failedBlocks;
      if (piRes.failedBlocks > this.piStats.maxFailedBlocks) {
        this.piStats.maxFailedBlocks = piRes.failedBlocks;
      }
      if (piRes.totalWt > this.piStats.maxWt) this.piStats.maxWt = piRes.totalWt;
      this.piStats.last = piRes;
    }
    this._renderAll();
    this._triggerBurstPulse();
    this._emitStats();
  }

  _triggerBurstPulse() {
    if (this.reducedMotion) return;
    const containers = [this.els.rawBars, this.els.piBars].filter(Boolean);
    containers.forEach((c) => {
      c.classList.remove('is-pulsing');
      void c.offsetWidth;
      c.classList.add('is-pulsing');
    });
    if (this.pulseTimer) clearTimeout(this.pulseTimer);
    this.pulseTimer = setTimeout(() => {
      containers.forEach((c) => c.classList.remove('is-pulsing'));
      this.pulseTimer = null;
    }, 360);
  }

  _renderPanel(kind) {
    const isRaw = kind === 'raw';
    const last = isRaw ? this.rawStats.last : this.piStats.last;
    if (!last) return;

    const nodes = isRaw ? this.rawBarNodes : this.piBarNodes;
    const plate = isRaw ? this.els.rawPlate : this.els.piPlate;
    const pill = isRaw ? this.els.rawPill : this.els.piPill;
    const gaugeFill = isRaw ? this.els.rawGaugeFill : this.els.piGaugeFill;
    const verdict = isRaw ? this.els.rawVerdict : this.els.piVerdict;

    for (let i = 0; i < last.n1; i++) {
      const btn = nodes[i];
      if (!btn) continue;
      const wt = last.blockWeights[i];
      const frac = Math.min(1, Math.max(0.05, wt / last.n2));
      const failed = last.blockFailed[i] === 1;
      btn.style.setProperty('--bar-h', `${(frac * 100).toFixed(1)}%`);
      btn.classList.toggle('is-failed', failed);
      if (!isRaw) {
        btn.classList.toggle('is-safe-pi', !failed);
      }
      btn.setAttribute(
        'aria-label',
        `${isRaw ? 'Standard HQC' : 'pi-HQC'} block ${i + 1}: ${wt} of ${last.n2} errors, ${failed ? 'breached' : 'safe'}`
      );
    }

    if (plate) {
      plate.classList.toggle('is-breached', isRaw && last.kemFailed);
    }

    if (pill) {
      pill.textContent = `${last.failedBlocks} / ${last.n1} breached`;
      pill.classList.toggle('is-fail', last.kemFailed);
      pill.classList.toggle('is-safe', !isRaw && !last.kemFailed);
    }

    if (gaugeFill) {
      const maxScale = isRaw ? 32 : 12;
      const pct = Math.min(100, (last.failedBlocks / maxScale) * 100);
      gaugeFill.style.setProperty('--gauge-w', `${pct.toFixed(1)}%`);
      gaugeFill.classList.toggle('is-fail', last.kemFailed);
      gaugeFill.classList.toggle('is-safe-pi', !isRaw && !last.kemFailed);
    }

    if (verdict) {
      verdict.textContent = last.kemFailed
        ? `FAILED · ${last.failedBlocks}/${last.n1} blocks broke (limit ${last.delta})`
        : `HELD · ${last.failedBlocks}/${last.n1} blocks broke (limit ${last.delta})`;
      verdict.classList.toggle('is-fail', last.kemFailed);
      verdict.classList.toggle('is-safe', !isRaw && !last.kemFailed);
    }
  }

  _renderAll() {
    this._renderPanel('raw');
    this._renderPanel('pihqc');
    if (this.activeHover) {
      this._renderTooltip(this.activeHover.kind, this.activeHover.index);
    }
  }

  draw() {
    // Theme switch hook (DOM bars adapt via CSS variables automatically)
    this._renderAll();
  }

  _emitStats() {
    if (this.els.grid && this.rawStats.trials > 0) {
      const rPct = ((100 * this.rawStats.failures) / this.rawStats.trials).toFixed(1);
      const pPct = ((100 * this.piStats.failures) / this.piStats.trials).toFixed(1);
      this.els.grid.setAttribute(
        'aria-label',
        `Live encryption comparison over ${this.rawStats.trials} trials: ` +
        `Standard HQC without shuffle failed ${rPct}% (${this.rawStats.failures}/${this.rawStats.trials}); ` +
        `pi-HQC with shuffle failed ${pPct}% (${this.piStats.failures}/${this.piStats.trials}).`
      );
    }
    this.onStatsUpdate({
      mode: this.mode,
      keyType: this.keyType,
      running: this.running,
      raw: this.rawStats,
      pi: this.piStats
    });
  }

  start() {
    if (this.timerId || this.reducedMotion) return;
    this.timerId = setInterval(() => {
      if (!this.running || this.activeHover || this.pinnedBar) return;
      if (typeof document !== 'undefined' && document.visibilityState === 'hidden') return;
      this.stepOnce();
    }, this.trialIntervalMs);
  }

  stop() {
    if (this.timerId) {
      clearInterval(this.timerId);
      this.timerId = null;
    }
  }
}

// ---------------------------------------------------------------------------
// Visualizer 2: Zero-Bias Lemire Fisher-Yates vs Naive Modulo Histogram
// ---------------------------------------------------------------------------

export class LemireBiasVisualizer {
  constructor(canvas) {
    this.canvas = canvas;
    this.ctx = canvas.getContext('2d');
    this.rng = createFastRng();
    this.wordBits = 6;
    this.range = 45;
    this.samples = 0;
    this.naiveCounts = new Uint32Array(this.range);
    this.lemireCounts = new Uint32Array(this.range);
    this.lemireRejections = 0;

    this._setupResize();
    this.addSamples(9000);
  }

  _setupResize() {
    this._resize = () => {
      const parent = this.canvas.parentElement;
      if (!parent) return;
      const rect = parent.getBoundingClientRect();
      if (rect.width < 10) return;
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      const w = Math.max(260, Math.floor(rect.width));
      const h = w < 640 ? 330 : 230;
      this.canvas.width = Math.floor(w * dpr);
      this.canvas.height = Math.floor(h * dpr);
      this.canvas.style.width = `${w}px`;
      this.canvas.style.height = `${h}px`;
      this.dpr = dpr;
      this.width = w;
      this.height = h;
      this.draw();
    };
    this._resize();
    window.addEventListener('resize', this._resize);
  }

  resizeNow() {
    if (this._resize) this._resize();
  }

  reset() {
    this.samples = 0;
    this.naiveCounts.fill(0);
    this.lemireCounts.fill(0);
    this.lemireRejections = 0;
    this.addSamples(9000);
  }

  addSamples(n) {
    const M = 1 << this.wordBits;
    const mask = M - 1;
    const range = this.range;
    const thresh = (M - range) % range;

    for (let i = 0; i < n; i++) {
      const x1 = this.rng.nextU32() & mask;
      this.naiveCounts[x1 % range]++;

      let x = this.rng.nextU32() & mask;
      let m = x * range;
      let l = m & mask;
      if (l < range) {
        while (l < thresh) {
          this.lemireRejections++;
          x = this.rng.nextU32() & mask;
          m = x * range;
          l = m & mask;
        }
      }
      this.lemireCounts[m >>> this.wordBits]++;
      this.samples++;
    }
    this.draw();
  }

  _getPalette() {
    const isNight =
      typeof document !== 'undefined' &&
      document.documentElement &&
      document.documentElement.dataset.theme === 'night';
    if (isNight) {
      return {
        ground: '#0b0b0c',
        panelBg: '#0b0b0c',
        wellBg: '#111113',
        border: 'rgba(255, 255, 255, 0.09)',
        rule: 'rgba(255, 255, 255, 0.09)',
        ink: '#f5f5f5',
        muted: '#a8a8ae',
        vermilion: '#ff7373',
        jade: '#4cd489',
        neutralBar: '#63636b'
      };
    }
    return {
      ground: '#ffffff',
      panelBg: '#ffffff',
      wellBg: '#fafafb',
      border: 'rgba(11, 11, 11, 0.08)',
      rule: 'rgba(11, 11, 11, 0.08)',
      ink: '#0b0b0b',
      muted: '#4e4e52',
      vermilion: '#9e1919',
      jade: '#0e5a35',
      neutralBar: '#52525b'
    };
  }

  draw() {
    const ctx = this.ctx;
    const W = this.width;
    const H = this.height;
    if (!W || !H) return;
    const pal = this._getPalette();
    ctx.save();
    ctx.scale(this.dpr, this.dpr);

    ctx.fillStyle = pal.ground;
    ctx.fillRect(0, 0, W, H);

    const gap = 14;
    const isNarrow = W < 640;
    const expected = this.samples / this.range;

    if (isNarrow) {
      const panelH = (H - gap) / 2;
      this._drawHistPanel(
        ctx, 0, 0, W, panelH,
        'Naive modulo (uint % range)',
        'Bins 0..18 hit 2x as often',
        this.naiveCounts, expected, pal, true
      );
      this._drawHistPanel(
        ctx, 0, panelH + gap, W, panelH,
        'Lemire rejection (pi-HQC)',
        'Exact 0.000000 bias',
        this.lemireCounts, expected, pal, false
      );
    } else {
      const halfW = (W - gap) / 2;
      this._drawHistPanel(
        ctx, 0, 0, halfW, H,
        'Naive modulo (uint % range)',
        'Bins 0..18 hit 2x as often',
        this.naiveCounts, expected, pal, true
      );
      this._drawHistPanel(
        ctx, halfW + gap, 0, halfW, H,
        'Lemire rejection (pi-HQC)',
        'Exact 0.000000 bias',
        this.lemireCounts, expected, pal, false
      );
    }

    if (this.canvas && this.samples > 0) {
      let tvNaive = 0;
      let tvLemire = 0;
      for (let i = 0; i < this.range; i++) {
        tvNaive += Math.abs(this.naiveCounts[i] / this.samples - 1 / this.range);
        tvLemire += Math.abs(this.lemireCounts[i] / this.samples - 1 / this.range);
      }
      this.canvas.setAttribute(
        'aria-label',
        `Distribution histogram over ${this.samples} samples: ` +
        `naive modulo measured total variation bias ${(0.5 * tvNaive).toFixed(4)}; ` +
        `Lemire rejection sampling measured bias ${(0.5 * tvLemire).toFixed(4)} (exact theory 0.0000).`
      );
    }
    ctx.restore();
  }

  _drawHistPanel(ctx, x, y, w, h, title, subtitle, counts, expected, pal, isNaive) {
    const monoFont = '"IBM Plex Mono", ui-monospace, SFMono-Regular, Menlo, monospace';
    const sansFont = 'InterTight, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif';

    ctx.save();
    ctx.fillStyle = pal.panelBg;
    ctx.fillRect(x, y, w, h);
    ctx.strokeStyle = pal.border;
    ctx.lineWidth = 1;
    ctx.strokeRect(x + 0.5, y + 0.5, w - 1, h - 1);

    const ix = x + 14;
    const iw = w - 28;

    ctx.font = `500 12px ${sansFont}`;
    ctx.fillStyle = pal.ink;
    ctx.fillText(title, ix, y + 22);

    ctx.font = `500 10px ${monoFont}`;
    ctx.fillStyle = pal.muted;
    ctx.fillText(subtitle, ix, y + 37);

    const chartY = y + 48;
    const chartH = Math.max(44, h - 78);
    ctx.fillStyle = pal.wellBg;
    ctx.fillRect(ix, chartY, iw, chartH);
    ctx.strokeStyle = pal.rule;
    ctx.strokeRect(ix + 0.5, chartY + 0.5, iw - 1, chartH - 1);

    let tv = 0;
    let maxVal = expected * 1.75;
    for (let i = 0; i < counts.length; i++) {
      if (counts[i] > maxVal) maxVal = counts[i];
      tv += Math.abs(counts[i] / this.samples - 1 / this.range);
    }
    tv *= 0.5;

    const targetY = Math.round(chartY + chartH - (expected / maxVal) * (chartH - 10)) + 0.5;
    ctx.strokeStyle = pal.ink;
    ctx.globalAlpha = 0.35;
    ctx.setLineDash([3, 3]);
    ctx.beginPath();
    ctx.moveTo(ix, targetY);
    ctx.lineTo(ix + iw, targetY);
    ctx.stroke();
    ctx.setLineDash([]);
    ctx.globalAlpha = 1;

    const bw = Math.max(2, (iw - 12) / counts.length);
    for (let i = 0; i < counts.length; i++) {
      const bh = (counts[i] / maxVal) * (chartH - 10);
      const bx = ix + 6 + i * bw;
      const by = chartY + chartH - bh - 1;
      ctx.fillStyle = isNaive ? (i < 19 ? pal.vermilion : pal.neutralBar) : pal.jade;
      ctx.fillRect(bx, by, Math.max(1.5, bw - 1.5), bh);
    }

    ctx.font = `500 10px ${monoFont}`;
    ctx.fillStyle = isNaive ? pal.vermilion : pal.jade;
    ctx.fillText(
      `TV: ${tv.toFixed(4)}  ·  Theory: ${isNaive ? '0.1292' : '0.0000'}`,
      ix,
      y + h - 11
    );
    ctx.restore();
  }
}
