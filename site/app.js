/**
 * brave.new Application Controller
 *
 * Local-first triple-hybrid post-quantum file protection:
 *   - Default Lock / Unlock runs strictly in local browser RAM (0 bytes transmitted)
 *   - Standalone Keys section: deterministic 32-byte seed -> 1-line PIVAULT-SEED-V1 paper key + optional PIVSENC1 passphrase-wrapped .sec
 *   - Live WeakKeyCollapseVisualizer & LemireBiasVisualizer
 *   - Technical Reference drawers: Storage & Threat Model, Header Inspector & Tamper Test, Lean 4 Proof, Benchmarks, Offline Edition
 *   - Optional same-origin /s/:id#k=... encrypted links & opt-in brave.new+ token storage (completely stripped from brave-new-offline.html)
 */

import {
  asciiBytes,
  bytesToHex,
  randomBytes,
  sha3_256,
  pivaultKeyGenFromSeed,
  pivaultParsePub,
  pivaultParseSec,
  pivaultInspect,
  pivaultEncrypt,
  pivaultDecrypt,
  packTar,
  unpackTar,
  formatSeedPaperKey,
  formatPaperKeyRows,
  parsePaperKeyText,
  isPassphraseWrappedSec,
  wrapSecWithPassphrase,
  unwrapSecWithPassphrase
} from './crypto-engine.js';

import {
  WeakKeyCollapseVisualizer,
  LemireBiasVisualizer
} from './weak-key-sim.js';

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

function $(id) {
  return document.getElementById(id);
}

function formatBytes(n) {
  if (n < 1024) return `${n.toLocaleString()} B`;
  if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KiB`;
  return `${(n / (1024 * 1024)).toFixed(2)} MiB`;
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function triggerDownload(bytes, filename) {
  const blob = new Blob([bytes], { type: 'application/octet-stream' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  document.body.removeChild(a);
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

function setNotice(el, kind, html) {
  el.classList.remove('hidden', 'notice-ok', 'notice-err');
  if (kind === 'ok') el.classList.add('notice-ok');
  if (kind === 'err') el.classList.add('notice-err');
  el.setAttribute('role', kind === 'err' ? 'alert' : 'status');
  el.setAttribute('aria-live', kind === 'err' ? 'assertive' : 'polite');
  el.innerHTML = html;
}

function announce(text) {
  const live = $('sr-live');
  if (!live) return;
  live.textContent = '';
  requestAnimationFrame(() => {
    live.textContent = text;
  });
}

function readFileBytes(file) {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onload = () => resolve(new Uint8Array(reader.result));
    reader.onerror = () => reject(new Error('Could not read file from your device'));
    reader.readAsArrayBuffer(file);
  });
}

function bindDropzone(dropEl, inputEl, onFile) {
  inputEl.addEventListener('change', async () => {
    if (inputEl.files && inputEl.files[0]) {
      await onFile(inputEl.files[0]);
      inputEl.value = '';
    }
  });

  ['dragenter', 'dragover'].forEach((ev) => {
    dropEl.addEventListener(ev, (e) => {
      e.preventDefault();
      e.stopPropagation();
      dropEl.classList.add('is-dragover');
    });
  });

  ['dragleave', 'drop'].forEach((ev) => {
    dropEl.addEventListener(ev, (e) => {
      e.preventDefault();
      e.stopPropagation();
      dropEl.classList.remove('is-dragover');
    });
  });

  dropEl.addEventListener('drop', async (e) => {
    const file = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    if (file) await onFile(file);
  });
}

function isPrintableUtf8(bytes) {
  const sample = bytes.subarray(0, Math.min(bytes.length, 2048));
  if (sample.length === 0) return false;
  for (let i = 0; i < sample.length; i++) {
    const b = sample[i];
    if (b < 9 || (b > 13 && b < 32)) return false;
  }
  return true;
}

function bytesToBase64(bytes) {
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

async function copyTextWithFeedback(text, btnEl, idleLabel) {
  if (!text || !btnEl) return;
  let copied = false;
  try {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      await navigator.clipboard.writeText(text);
      copied = true;
    }
  } catch {
    copied = false;
  }
  if (!copied) {
    try {
      const ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.className = 'sr-only';
      document.body.appendChild(ta);
      ta.select();
      copied = document.execCommand('copy');
      document.body.removeChild(ta);
    } catch {
      copied = false;
    }
  }
  const orig = idleLabel || btnEl.dataset.idleLabel || btnEl.textContent;
  btnEl.dataset.idleLabel = orig;
  btnEl.classList.add('is-copied');
  btnEl.textContent = '\u2713 Copied';
  announce(`${orig} copied to clipboard.`);
  if (btnEl._copyTimer) clearTimeout(btnEl._copyTimer);
  btnEl._copyTimer = setTimeout(() => {
    btnEl.classList.remove('is-copied');
    btnEl.textContent = orig;
    btnEl._copyTimer = null;
  }, 1800);
}

function prefersReducedMotion() {
  return (
    typeof window !== 'undefined' &&
    typeof window.matchMedia === 'function' &&
    window.matchMedia('(prefers-reduced-motion: reduce)').matches
  );
}

function scrollSmoothTo(el) {
  if (!el) return;
  el.scrollIntoView({ behavior: prefersReducedMotion() ? 'auto' : 'smooth', block: 'start' });
}

function openReferenceDrawer(drawerId, scrollTargetId) {
  const drawer = $(drawerId);
  if (!drawer) return;
  drawer.open = true;
  const target = scrollTargetId ? $(scrollTargetId) : drawer;
  requestAnimationFrame(() => scrollSmoothTo(target || drawer));
}

let keygenHighlightTimer = null;

function openKeygenLab() {
  const section = $('keys');
  const card = $('keygen-spotlight-card');
  const btn = $('btn-lab-keygen');
  if (!section && !card) return;

  requestAnimationFrame(() => {
    scrollSmoothTo(section || card);
    if (card) {
      card.classList.remove('is-highlighted');
      void card.offsetWidth;
      card.classList.add('is-highlighted');
      if (keygenHighlightTimer) clearTimeout(keygenHighlightTimer);
      keygenHighlightTimer = setTimeout(() => {
        card.classList.remove('is-highlighted');
        keygenHighlightTimer = null;
      }, 1250);
    }
    if (btn && typeof btn.focus === 'function') {
      try {
        btn.focus({ preventScroll: true });
      } catch {
        // Ignore browsers that do not support focus({ preventScroll })
      }
    }
  });
  announce('Scrolled to Keys. Ready to generate a triple-hybrid .pub and .sec keypair.');
}

function generateSeededKeypair() {
  const seed = randomBytes(32);
  const kp = pivaultKeyGenFromSeed(seed);
  kp.seed = seed;
  return kp;
}

function scrubKeypair(kp) {
  if (!kp) return;
  if (kp.seed instanceof Uint8Array) kp.seed.fill(0);
  if (kp.secFile instanceof Uint8Array) kp.secFile.fill(0);
}

function printPaperKey(kp, context = {}) {
  const sheet = $('print-key-sheet');
  if (!sheet || !kp || !kp.secFile) return;

  const ts = new Date().toISOString();
  const fname = context.filename || 'brave-new.sec';
  const headerHash = context.headerSha3 || 'Standalone keypair (not bound to one file)';
  const secSha3 = bytesToHex(sha3_256(kp.secFile));

  if (kp.seed instanceof Uint8Array && kp.seed.length === 32) {
    const seedPaper = formatSeedPaperKey(kp.seed, kp.fingerprint);
    sheet.innerHTML =
      `<div class="print-sheet">` +
        `<div class="print-head">` +
          `<span class="print-brand">brave.new</span>` +
          `<span class="print-tag">1-Page Vault Seed Card (PIVAULT-SEED-V1)</span>` +
        `</div>` +
        `<div class="print-meta-grid">` +
          `<div><div class="print-meta-label">Created (UTC)</div><div class="print-meta-val">${escapeHtml(ts)}</div></div>` +
          `<div><div class="print-meta-label">Target / Key File</div><div class="print-meta-val">${escapeHtml(fname)} (14,007 B .pub / 17,271 B .sec)</div></div>` +
          `<div><div class="print-meta-label">Recipient .pub SHA3-256</div><div class="print-meta-val">${escapeHtml(kp.fingerprint)}</div></div>` +
          `<div><div class="print-meta-label">Secret .sec SHA3-256</div><div class="print-meta-val">${escapeHtml(secSha3)}</div></div>` +
          `<div><div class="print-meta-label">Vault Header SHA3-256</div><div class="print-meta-val">${escapeHtml(headerHash)}</div></div>` +
          `<div><div class="print-meta-label">Cryptographic Suite</div><div class="print-meta-val">X25519 (32 B) + FIPS 203 ML-KEM-1024 (3,168 B) + pi-HQC-256 (12,455 B)</div></div>` +
        `</div>` +
        `<div class="print-seed-box">` +
          `<div class="print-seed-label">1-Line Recovery Seed (Crockford Base32 &middot; 256-Bit Seed + [SHA3-256 Checksum])</div>` +
          `<div class="print-seed-line">${escapeHtml(seedPaper.line)}</div>` +
        `</div>` +
        `<p class="print-note"><strong>Offline Recovery Instructions:</strong> Store this single card offline in a physical safe. ` +
        `To regenerate the exact byte-identical <code>14,007 B</code> <code>.pub</code> and <code>17,271 B</code> <code>.sec</code> files offline, ` +
        `type or paste the single <code>PIVAULT-SEED-V1</code> line above into <strong>Keys &rarr; Restore .sec Key from Paper Backup</strong> ` +
        `on <code>brave.new</code> or air-gapped <code>brave-new-offline.html</code>. Case-insensitive Crockford Base32 treats <code>O</code> as <code>0</code> and <code>I/L</code> as <code>1</code>, ` +
        `and verifies the <code>[${escapeHtml(seedPaper.checksum)}]</code> checksum locally before deriving keys.</p>` +
        `<div class="print-foot">` +
          `<span>Lean 4.36.0 Inner-Block DFR Certified: piHqc256_certified (&lt; 2^-256.58, 0 custom axioms)</span>` +
          `<span>brave.new v1.0.2 &middot; Brave New Foundation (in formation)</span>` +
        `</div>` +
      `</div>`;

    announce('Prepared 1-page Vault Seed Card for printing.');
    if (typeof window !== 'undefined' && typeof window.print === 'function') {
      window.print();
    }
    return;
  }

  // Legacy fallback for raw .sec keys without an attached 32-byte seed
  const formatted = formatPaperKeyRows(kp.secFile);
  sheet.innerHTML =
    `<div class="print-sheet">` +
      `<div class="print-head">` +
        `<span class="print-brand">brave.new</span>` +
        `<span class="print-tag">Legacy 480-Row Paper Recovery Key</span>` +
      `</div>` +
      `<div class="print-meta-grid">` +
        `<div><div class="print-meta-label">Created (UTC)</div><div class="print-meta-val">${escapeHtml(ts)}</div></div>` +
        `<div><div class="print-meta-label">Target / Key File</div><div class="print-meta-val">${escapeHtml(fname)} (17,271 B .sec)</div></div>` +
        `<div><div class="print-meta-label">Recipient Fingerprint (SHA3-256)</div><div class="print-meta-val">${escapeHtml(formatted.fingerprint)}</div></div>` +
        `<div><div class="print-meta-label">Secret File SHA3-256</div><div class="print-meta-val">${escapeHtml(formatted.secSha3_256)}</div></div>` +
        `<div><div class="print-meta-label">Vault Header SHA3-256</div><div class="print-meta-val">${escapeHtml(headerHash)}</div></div>` +
        `<div><div class="print-meta-label">Cryptographic Suite</div><div class="print-meta-val">X25519 (32 B) + ML-KEM-1024 (3,168 B) + pi-HQC-256 (12,455 B)</div></div>` +
      `</div>` +
      `<p class="print-note"><strong>Archival Recovery Instructions:</strong> Store this sheet offline in a physical safe. ` +
      `To restore the exact 17,271-byte <code>.sec</code> file offline, paste the numbered rows into ` +
      `<strong>Keys &rarr; Restore .sec Key from Paper Backup</strong> on <code>brave.new</code> (or <code>brave-new-offline.html</code>).</p>` +
      `<pre class="print-key-body">${escapeHtml(formatted.text)}</pre>` +
      `<div class="print-foot">` +
        `<span>Lean 4.36.0 Inner-Block DFR Certified: piHqc256_certified (&lt; 2^-256.58, 0 custom axioms)</span>` +
        `<span>brave.new v1.0.2 &middot; Brave New Foundation (in formation)</span>` +
      `</div>` +
    `</div>`;

  announce('Prepared archival paper recovery key sheet for printing.');
  if (typeof window !== 'undefined' && typeof window.print === 'function') {
    window.print();
  }
}

// ---------------------------------------------------------------------------
// 5-Pillar Lean 4.36.0 Proof Data
// ---------------------------------------------------------------------------

const LEAN_PILLARS = [
  {
    title: 'Pillar 1: Deterministic Cyclic Ring Cancellation & Triangle Weight Bound',
    file: 'PiHqc/TriangleWeight.lean (212 lines)',
    desc:
      'Proves exact algebraic cancellation in F_2[X]/(X^n - 1) and the deterministic triangle inequality ' +
      'wt(x*r_2 + y*r_1 + e) <= 2*w*w_r + w_e = W_det for EVERY key (x, y) and EVERY noise triple (r_1, r_2, e).',
    code:
`theorem piHqc_decaps_error_cancel {n : ℕ} [NeZero n]
    (h x y r1 r2 e : PolyRing n) :
    (cyclicConv (x + cyclicConv h y) r2 + e) -
      cyclicConv (r1 + cyclicConv h r2) y =
      piHqcRingError x y r1 r2 e

theorem piHqc_error_weight_le {n w wr we : ℕ} [NeZero n]
    (x y r1 r2 e : PolyRing n)
    (hx : polyWeight x ≤ w) (hy : polyWeight y ≤ w)
    (hr1 : polyWeight r1 ≤ wr) (hr2 : polyWeight r2 ≤ wr)
    (he : polyWeight e ≤ we) :
    polyWeight (piHqcRingError x y r1 r2 e) ≤ 2 * w * wr + we`
  },
  {
    title: 'Pillar 2: Exact Orbit-Stabilizer Uniform Permutation Law',
    file: 'PiHqc/UniformPermLaw.lean (460 lines)',
    desc:
      'Proves that for ANY fixed error vector v in {0,1}^n of weight W, pushing v through a uniform ' +
      'permutation pi in S_n yields the EXACT uniform distribution over the Hamming weight-W slice.',
    code:
`theorem permProb_pushforward_eq_weightSliceProb {n : ℕ}
    (v : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    permProb (fun pi : Equiv.Perm (Fin n) => P (v ∘ pi)) =
      weightSliceProb (boolWeight v) P

theorem permProb_pushforward_eq_card_ratio {n : ℕ}
    (v : Fin n → Bool)
    (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    ((Finset.univ.filter (fun pi => P (v ∘ pi))).card : ℚ) / (n.factorial : ℚ) =
      ((Finset.univ.filter (fun u => boolWeight u = boolWeight v ∧ P u)).card : ℚ) /
        (n.choose (boolWeight v) : ℚ)`
  },
  {
    title: 'Pillar 3: Negative Upper Orthant Dependence (Exact Constant C = 1)',
    file: 'PiHqc/LymChebyshevNA.lean (654 lines)',
    desc:
      'Combines Local-LYM shadow monotonicity with 1D Chebyshev sum anti-monotonicity to prove joint failure ' +
      'of any k disjoint blocks is bounded by the exact product of their marginal probabilities (C = 1).',
    code:
`theorem nuod_finset_disjoint_monotone {n k : ℕ} {W : ℕ} (hW : W ≤ n)
    (B : Fin k → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (f : (j : Fin k) → (B j → Bool) → Bool)
    (hf : ∀ j, IsMonotoneBool (f j)) :
    weightSliceProb W
        (fun u : Fin n → Bool => ∀ j : Fin k, f j (restrictBool u (B j)) = true) ≤
      ∏ j : Fin k,
        weightSliceProb W
          (fun u : Fin n → Bool => f j (restrictBool u (B j)) = true)`
  },
  {
    title: 'Pillar 4: Linear Code ML Monotonicity & Odd-m Parseval Elimination',
    file: 'PiHqc/LinearCodeMonotone.lean (925 lines)',
    desc:
      'Formalizes the exact RM(1,7)^m ML decoder, proves ML failure is monotone, proves Boolean-hypercube ' +
      'Parseval identity, and eliminates the all-ones codeword for odd m (m = 5).',
    code:
`theorem linearCodeMLFail_isMonotone {β : Type*} [Fintype β]
    (C : Finset (β → Bool)) :
    IsMonotoneBool (linearCodeMLFail C)

theorem parseval_rm7 (Z : RM7Domain → ℤ) :
    ∑ u : RM7Domain, (whtRM7 Z u) ^ 2 = 128 * ∑ x : RM7Domain, (Z x) ^ 2

theorem rmCodeMLFail_iff_weight64_odd_m {m : ℕ} (hm : Odd m)
    (e : (Fin m × RM7Domain) → Bool) :
    linearCodeMLFail (rmCodeBool m) e = true ↔
      ∃ msg ∈ rmWeight64Msgs, 32 * m ≤ boolOverlap e (rmCodewordBool m msg)`
  },
  {
    title: 'Pillar 5: End-to-End Kernel Certificates, Pratt/Lucas Primality & GF(2) Irreducibility',
    file: 'Cert{128,192,256}.lean + HypergeomCert.lean + MasterTheorem.lean + PrattPrimality.lean (1,820 lines)',
    desc:
      'Certifies all three canonical parameter sets in Lean 4 pure kernel (zero native_decide): ring primality, ' +
      'primitive root ord_n(2) = n - 1, cyclotomic irreducibility over GF(2), and DFR < 2^-129, 2^-192, 2^-256.',
    code:
`theorem piHqc128_certified :
    Nat.Prime 26947 ∧
    orderOf (2 : ZMod 26947) = 26946 ∧
    Irreducible (Polynomial.cyclotomic 26947 (ZMod 2)) ∧
    (∀ eB x y r1 r2 e, ... → permProb (outerDecodeFail ...) < 1 / 2^129) ∧
    (∀ eB x y r1 r2 e tieRank cw, ... → permProb (outerMLDecodeFail ...) < 1 / 2^129)

-- Analogous bundled certificates verified with zero sorry / zero custom axioms:
--   piHqc192_certified : n = 59083, ord(2) = 59082, DFR < 1 / 2^192
--   piHqc256_certified : n = 98869, ord(2) = 98868, DFR < 1 / 2^256`
  }
];

// ---------------------------------------------------------------------------
// Ephemeral In-RAM State
// ---------------------------------------------------------------------------

const state = {
  recipientPubBytes: null,
  recipientPubFp: null,
  lastOrigName: null,
  lastPlaintextBytes: null,
  lastSealedBytes: null,
  lastSealedName: null,
  lastHeaderSha3: null,
  lastAutoKeypair: null,
  activeShareLink: null,
  pendingReceiveShare: null,

  unlockVaultBytes: null,
  unlockVaultName: null,
  unlockSecBytes: null,
  unlockSecLabel: null,
  unlockSecOwned: false,
  unlockSecZeroAfterDecaps: false,
  pendingEncryptedSecBytes: null,
  pendingEncryptedSecName: null,
  unlockRestoredBytes: null,
  unlockRestoredName: null,
  unlockBundleFiles: null,

  labKeypair: null,
  labSeedPaperLine: '',
  restoredPaperPubBytes: null,
  restoredPaperSecBytes: null,
  restoredPaperSecFp: null,
  labVaultBytes: null,
  labVaultName: null,
  labSecBytes: null,

  proToken: '',
  proAccount: null,
  proTtlSeconds: 86400,
  proMaxReads: 1,
  proCheckedStorage: false,

  weakKeyViz: null,
  lemireViz: null
};

// ---------------------------------------------------------------------------
// Bare Day / Night Optical Toggle (Strict Pure Gallery White Day Default)
// ---------------------------------------------------------------------------

function initThemeToggle() {
  const toggle = $('theme-toggle');
  if (!toggle) return;

  function applyTheme(mode) {
    if (mode === 'night') {
      document.documentElement.dataset.theme = 'night';
      toggle.dataset.theme = 'night';
    } else {
      delete document.documentElement.dataset.theme;
      toggle.dataset.theme = 'day';
    }
    if (state.weakKeyViz) state.weakKeyViz.draw();
    if (state.lemireViz) state.lemireViz.draw();
  }

  applyTheme('day');

  toggle.addEventListener('click', () => {
    applyTheme(toggle.dataset.theme === 'night' ? 'day' : 'night');
  });
}

// ---------------------------------------------------------------------------
// Screen 1: Magical Auto-Seal & Auto-Unlock Single Aperture
// ---------------------------------------------------------------------------

function switchHeroMode(mode) {
  const seg = $('hero-seg-switch');
  if (seg) seg.dataset.active = mode;
  document.querySelectorAll('[data-hero-mode]').forEach((btn) => {
    const active = btn.dataset.heroMode === mode;
    btn.classList.toggle('is-active', active);
    btn.setAttribute('aria-selected', active ? 'true' : 'false');
  });
  $('panel-lock').classList.toggle('hidden', mode !== 'lock');
  $('panel-unlock').classList.toggle('hidden', mode !== 'unlock');
}

function updateSessionShortcuts() {
  const hasAuto = Boolean(state.lastAutoKeypair);
  $('btn-use-session-key').classList.toggle('hidden', !hasAuto);
  const hasBoth = Boolean(state.lastSealedBytes && state.lastAutoKeypair);
  $('btn-lab-load-session').classList.toggle('hidden', !hasBoth);
}

function setUnlockSec(bytes, label, owned = false) {
  if (state.unlockSecOwned && state.unlockSecBytes && state.unlockSecBytes !== bytes) {
    state.unlockSecBytes.fill(0);
  }
  state.unlockSecBytes = bytes;
  state.unlockSecLabel = label;
  state.unlockSecOwned = owned;
}

function hasUstarMagic(bytes) {
  return (
    bytes instanceof Uint8Array &&
    bytes.byteLength >= 1024 &&
    (bytes.byteLength % 512) === 0 &&
    bytes[257] === 0x75 && bytes[258] === 0x73 && bytes[259] === 0x74 &&
    bytes[260] === 0x61 && bytes[261] === 0x72 && bytes[262] === 0x00 &&
    bytes[263] === 0x30 && bytes[264] === 0x30
  );
}

function renderUnlockBundle(plaintextBytes, origName, isSyntheticShareName = false) {
  const panel = $('unlock-bundle-panel');
  const titleEl = $('unlock-bundle-title');
  const listEl = $('unlock-bundle-list');
  const saveBtn = $('btn-save-original');
  state.unlockBundleFiles = null;
  if (panel) panel.classList.add('hidden');
  if (listEl) listEl.innerHTML = '';
  if (saveBtn) saveBtn.textContent = 'Save original file';

  const looksTar =
    (typeof origName === 'string' && origName.toLowerCase().endsWith('.tar')) ||
    (isSyntheticShareName && hasUstarMagic(plaintextBytes));
  if (!looksTar) return false;

  let unpacked = null;
  try {
    unpacked = unpackTar(plaintextBytes);
  } catch {
    return false;
  }
  if (!Array.isArray(unpacked) || unpacked.length === 0) return false;

  state.unlockBundleFiles = unpacked;
  if (isSyntheticShareName && typeof state.unlockRestoredName === 'string') {
    state.unlockRestoredName = state.unlockRestoredName.replace(/\.(?:bin|txt)$/i, '.tar');
  }
  if (saveBtn) saveBtn.textContent = 'Save .tar archive';
  if (titleEl) titleEl.textContent = `Included files (${unpacked.length})`;
  if (listEl) {
    listEl.innerHTML = unpacked
      .map(
        (entry, idx) =>
          `<li class="bundle-row">` +
            `<span class="bundle-file-meta">` +
              `<span class="bundle-file-name" title="${escapeHtml(entry.name)}">${escapeHtml(entry.name)}</span>` +
              `<span class="bundle-file-size">${escapeHtml(formatBytes(entry.size))}</span>` +
            `</span>` +
            `<button type="button" class="copy-pill" data-bundle-dl="${idx}">Download</button>` +
          `</li>`
      )
      .join('');
    listEl.querySelectorAll('[data-bundle-dl]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const idx = Number(btn.dataset.bundleDl);
        const item = state.unlockBundleFiles && state.unlockBundleFiles[idx];
        if (!item) return;
        const baseName = item.name.split('/').pop() || 'file';
        triggerDownload(item.data, baseName);
      });
    });
  }
  if (panel) panel.classList.remove('hidden');
  return true;
}

function applyRecipientPubKey(bytes, label) {
  const parsed = pivaultParsePub(bytes);
  state.recipientPubBytes = new Uint8Array(bytes);
  state.recipientPubFp = parsed.fingerprint;
  const box = $('recipient-box');
  if (box) box.classList.remove('hidden');
  const toggleBtn = $('btn-toggle-recipient');
  if (toggleBtn) toggleBtn.textContent = 'Hide recipient key';
  const ap = $('recipient-aperture');
  if (ap) ap.classList.add('is-loaded');
  const titleEl = $('recipient-title');
  if (titleEl) titleEl.textContent = label;
  const subEl = $('recipient-sub');
  if (subEl) subEl.textContent = `Ready (${parsed.fingerprint.slice(0, 14)}...)`;
  const clearBtn = $('btn-clear-recipient');
  if (clearBtn) clearBtn.classList.remove('hidden');
  const errEl = $('lock-error');
  if (errEl) errEl.classList.add('hidden');
  return parsed;
}

async function performAutoSeal(bytes, filename, meta = {}) {
  const prog = $('lock-progress');
  const errEl = $('lock-error');
  const dropStage = $('lock-drop-stage');
  const resStage = $('lock-result');

  errEl.classList.add('hidden');
  prog.classList.remove('hidden');
  prog.value = 15;

  try {
    const t0 = performance.now();
    let pubBytes = state.recipientPubBytes;
    let usedRecipient = true;
    let autoKp = null;

    if (!pubBytes) {
      autoKp = generateSeededKeypair();
      pubBytes = autoKp.pubFile;
      usedRecipient = false;
    }

    const sealed = await pivaultEncrypt(pubBytes, bytes, {
      onProgress: (frac) => { prog.value = Math.round(frac * 100); }
    });
    const dt = performance.now() - t0;

    state.lastOrigName = filename;
    state.lastPlaintextBytes = usedRecipient ? null : bytes;
    state.lastSealedBytes = sealed.sealedBytes;
    state.lastSealedName = `${filename}.pivault`;
    const manifest = pivaultInspect(sealed.sealedBytes);
    state.lastHeaderSha3 = manifest.headerSha3_256;
    if (autoKp) {
      scrubKeypair(state.lastAutoKeypair);
      state.lastAutoKeypair = autoKp;
    }
    resetShareLinkPanel();
    updateShareLinkButtonVisibility(!usedRecipient);

    $('lock-result-headline').textContent = `Locked in ${dt.toFixed(1)} ms`;
    const sizeBadge = $('lock-result-size');
    if (sizeBadge) sizeBadge.textContent = formatBytes(sealed.sealedBytes.length);
    const bundleNote = meta.bundleFileCount
      ? ` · ${meta.bundleFileCount} files bundled as POSIX .tar (${formatBytes(meta.bundleRawBytes || bytes.byteLength)})`
      : '';
    const fallbackNote = sealed.aeadIsFallback
      ? ' · Pure-JS AES-256-GCM fallback (non-constant-time; crypto.subtle unavailable)'
      : '';
    $('lock-result-meta').textContent = `${state.lastSealedName}${bundleNote} · 3 locks active${fallbackNote}`;
    const hashEl = $('lock-header-hash');
    if (hashEl) {
      hashEl.textContent = `${manifest.headerSha3_256.slice(0, 14)}...`;
      hashEl.title = manifest.headerSha3_256;
    }

    const saveKeyBtn = $('btn-save-key');
    const lockPassRow = $('lock-passphrase-row');
    const lockPassInput = $('lock-sec-passphrase');
    const actionsGrid = $('lock-actions-grid');
    const reminder = $('lock-key-reminder');
    const testUnlock = $('btn-unlock-to-test');
    const printBtn = $('btn-print-paper-key');

    if (lockPassInput) lockPassInput.value = '';
    if (saveKeyBtn) saveKeyBtn.textContent = 'Save key';

    if (usedRecipient) {
      saveKeyBtn.classList.add('hidden');
      if (lockPassRow) lockPassRow.classList.add('hidden');
      actionsGrid.classList.add('sealed-actions-single');
      testUnlock.classList.add('hidden');
      if (printBtn) printBtn.classList.add('hidden');
      reminder.innerHTML =
        `Sealed to recipient <code>${escapeHtml(state.recipientPubFp.slice(0, 14))}...</code>. ` +
        `Safe to send this <code>.pivault</code> file over any channel; only their <code>.sec</code> key can open it.`;
    } else {
      saveKeyBtn.classList.remove('hidden');
      if (lockPassRow) lockPassRow.classList.remove('hidden');
      actionsGrid.classList.remove('sealed-actions-single');
      testUnlock.classList.remove('hidden');
      if (printBtn) printBtn.classList.remove('hidden');
      reminder.innerHTML =
        'Best practice: send the locked <code>.pivault</code> file anywhere (email, cloud), and send the ' +
        '<code>.sec</code> key (or passphrase-wrapped <code>.sec.enc</code>) on a separate encrypted channel (Signal, iMessage, or AirDrop). Better still: ' +
        'ask the recipient for their <code>.pub</code> key first so no secret key ever travels.';
    }

    prog.classList.add('hidden');
    dropStage.classList.add('hidden');
    resStage.classList.remove('hidden');
    // Trigger crisp spring-staggered 3-lock optical engagement
    resStage.classList.remove('is-engaging');
    void resStage.offsetWidth;
    resStage.classList.add('is-engaging');
    updateSessionShortcuts();
    announce(`File ${filename} locked locally in ${dt.toFixed(1)} milliseconds with three independent locks.`);
  } catch (err) {
    prog.classList.add('hidden');
    setNotice(errEl, 'err', `Could not lock file: ${escapeHtml(err.message)}`);
  }
}

async function performAutoUnlock() {
  if (!state.unlockVaultBytes || !state.unlockSecBytes) return;
  const prog = $('unlock-progress');
  const errEl = $('unlock-error');
  const dropStage = $('unlock-drop-stage');
  const resStage = $('unlock-result');
  const preview = $('unlock-preview');

  errEl.classList.add('hidden');
  prog.classList.remove('hidden');
  prog.value = 18;

  try {
    const t0 = performance.now();
    const dec = await pivaultDecrypt(state.unlockSecBytes, state.unlockVaultBytes, {
      onProgress: (frac) => { prog.value = Math.round(frac * 100); }
    });
    const dt = performance.now() - t0;

    state.unlockRestoredBytes = dec.plaintext;
    const origName = (state.unlockVaultName || 'unlocked.bin').replace(/\.pivault$/i, '') || 'unlocked.bin';
    state.unlockRestoredName = origName;

    $('unlock-result-headline').textContent = `Verified in ${dt.toFixed(1)} ms`;
    const uSize = $('unlock-result-size');
    if (uSize) uSize.textContent = formatBytes(dec.plaintextBytes);

    const isTarBundle = renderUnlockBundle(dec.plaintext, origName, false);
    const bundleMeta = isTarBundle && state.unlockBundleFiles
      ? ` · ${state.unlockBundleFiles.length} files unpacked`
      : '';
    const fallbackNote = dec.aeadIsFallback
      ? ' · Pure-JS AES-256-GCM fallback (non-constant-time)'
      : '';
    $('unlock-result-meta').textContent = `${origName}${bundleMeta} · AEAD tag authentic${fallbackNote}`;

    if (!isTarBundle && isPrintableUtf8(dec.plaintext)) {
      const sample = dec.plaintext.subarray(0, Math.min(dec.plaintext.length, 1400));
      preview.textContent = new TextDecoder('utf-8', { fatal: false }).decode(sample);
      preview.classList.remove('hidden');
    } else {
      preview.classList.add('hidden');
    }

    prog.classList.add('hidden');
    dropStage.classList.add('hidden');
    resStage.classList.remove('hidden');
    resStage.classList.remove('is-engaging');
    void resStage.offsetWidth;
    resStage.classList.add('is-engaging');
    announce(`File ${origName} verified and unlocked in ${dt.toFixed(1)} milliseconds.`);
  } catch (err) {
    prog.classList.add('hidden');
    setNotice(errEl, 'err', `Unlock failed: ${escapeHtml(err.message)}`);
  } finally {
    // Scrub passphrase-unwrapped .sec key from local RAM immediately after decapsulation
    if (state.unlockSecZeroAfterDecaps) {
      setUnlockSec(null, null, false);
      state.unlockSecZeroAfterDecaps = false;
    }
  }
}

function updateUnlockApertureUI() {
  const ap = $('unlock-aperture');
  const titleEl = $('unlock-aperture-title');
  const subEl = $('unlock-aperture-sub');
  const clearBtn = $('btn-unlock-clear');
  const hasVault = Boolean(state.unlockVaultBytes);
  const hasSec = Boolean(state.unlockSecBytes);
  const hasEncSec = Boolean(state.pendingEncryptedSecBytes);

  if (clearBtn) clearBtn.classList.toggle('hidden', !(hasVault || hasSec || hasEncSec));
  if (hasVault && hasSec) {
    ap.classList.add('is-loaded');
    titleEl.textContent = state.unlockVaultName || 'Locked file ready';
    subEl.textContent = 'Key and file loaded, authenticating...';
  } else if (hasEncSec && hasVault) {
    ap.classList.add('is-loaded');
    titleEl.textContent = `${state.unlockVaultName} + ${state.pendingEncryptedSecName}`;
    subEl.textContent = 'Enter the passphrase below to unwrap your .sec key and unlock';
  } else if (hasEncSec) {
    ap.classList.add('is-loaded');
    titleEl.textContent = state.pendingEncryptedSecName || 'Encrypted .sec key loaded';
    subEl.textContent = 'Enter the passphrase below to unwrap your .sec key in local RAM';
  } else if (hasVault) {
    ap.classList.add('is-loaded');
    titleEl.textContent = `${state.unlockVaultName} (${formatBytes(state.unlockVaultBytes.length)})`;
    subEl.textContent = 'File loaded. Now drop or choose your .sec (or .sec.enc) key';
  } else if (hasSec) {
    ap.classList.add('is-loaded');
    titleEl.textContent = state.unlockSecLabel || 'Unlock key loaded';
    subEl.textContent = 'Key loaded. Now drop or choose your .pivault file';
  } else {
    ap.classList.remove('is-loaded');
    titleEl.textContent = 'Drop file and key to unlock';
    subEl.textContent = 'drop .pivault and .sec (or passphrase-wrapped .sec.enc) together or one at a time';
  }
}

function resetUnlockStage() {
  state.unlockVaultBytes = null;
  state.unlockVaultName = null;
  setUnlockSec(null, null, false);
  state.unlockSecZeroAfterDecaps = false;
  state.pendingEncryptedSecBytes = null;
  state.pendingEncryptedSecName = null;
  const passBox = $('unlock-passphrase-box');
  if (passBox) passBox.classList.add('hidden');
  const passInput = $('unlock-sec-passphrase');
  if (passInput) passInput.value = '';
  state.unlockRestoredBytes = null;
  state.unlockRestoredName = null;
  state.unlockBundleFiles = null;
  const bundlePanel = $('unlock-bundle-panel');
  if (bundlePanel) bundlePanel.classList.add('hidden');
  const bundleList = $('unlock-bundle-list');
  if (bundleList) bundleList.innerHTML = '';
  const saveOrig = $('btn-save-original');
  if (saveOrig) saveOrig.textContent = 'Save original file';
  updateUnlockApertureUI();
  const recCard = $('share-receive-card');
  if (recCard) recCard.classList.add('hidden');
  $('unlock-error').classList.add('hidden');
  $('unlock-result').classList.add('hidden');
  $('unlock-result').classList.remove('is-engaging');
  $('unlock-drop-stage').classList.remove('hidden');
}

function initAperture() {
  document.querySelectorAll('[data-hero-mode]').forEach((btn) => {
    btn.addEventListener('click', () => switchHeroMode(btn.dataset.heroMode));
  });

  // Drop or select 1 or more files -> single file seals directly, 2+ files bundle into POSIX .tar in local RAM!
  async function handleLockFiles(fileList) {
    const files = Array.from(fileList || []);
    if (!files.length) return;
    if (files.length === 1) {
      const bytes = await readFileBytes(files[0]);
      await performAutoSeal(bytes, files[0].name);
      return;
    }
    const entries = [];
    let totalRawBytes = 0;
    for (let i = 0; i < files.length; i++) {
      const f = files[i];
      const data = await readFileBytes(f);
      totalRawBytes += data.byteLength;
      entries.push({ name: f.name, data });
    }
    const tarBytes = packTar(entries);
    const bundleName = `brave-new-bundle-${files.length}-files.tar`;
    await performAutoSeal(tarBytes, bundleName, {
      bundleFileCount: files.length,
      bundleRawBytes: totalRawBytes
    });
  }

  const lockDropEl = $('lock-aperture');
  const lockInputEl = $('lock-file-input');
  lockInputEl.addEventListener('change', async () => {
    if (lockInputEl.files && lockInputEl.files.length) {
      await handleLockFiles(lockInputEl.files);
      lockInputEl.value = '';
    }
  });
  ['dragenter', 'dragover'].forEach((ev) => {
    lockDropEl.addEventListener(ev, (e) => {
      e.preventDefault();
      e.stopPropagation();
      lockDropEl.classList.add('is-dragover');
    });
  });
  ['dragleave', 'drop'].forEach((ev) => {
    lockDropEl.addEventListener(ev, (e) => {
      e.preventDefault();
      e.stopPropagation();
      lockDropEl.classList.remove('is-dragover');
    });
  });
  lockDropEl.addEventListener('drop', async (e) => {
    const files = e.dataTransfer && e.dataTransfer.files;
    if (files && files.length) await handleLockFiles(files);
  });

  function setNoteMode(active) {
    const aperture = $('lock-aperture');
    const noteStage = $('note-stage');
    const whisperRow = $('lock-whisper-row');
    if (!aperture || !noteStage || !whisperRow) return;
    aperture.classList.toggle('hidden', active);
    whisperRow.classList.toggle('hidden', active);
    noteStage.classList.toggle('hidden', !active);
    if (active) {
      const ta = $('note-input');
      if (ta) requestAnimationFrame(() => ta.focus());
    }
  }

  async function sealNoteText() {
    const ta = $('note-input');
    const errEl = $('lock-error');
    if (!ta) return;
    const text = ta.value;
    if (!text.trim()) {
      setNotice(errEl, 'err', 'Type a short message before locking.');
      ta.focus();
      return;
    }
    const bytes = new TextEncoder().encode(text);
    setNoteMode(false);
    ta.value = '';
    await performAutoSeal(bytes, 'private-note.txt');
  }

  // Expose helper for Command Palette
  state.openNoteMode = () => {
    switchHeroMode('lock');
    $('lock-result').classList.add('hidden');
    $('lock-error').classList.add('hidden');
    $('lock-drop-stage').classList.remove('hidden');
    setNoteMode(true);
    scrollSmoothTo($('top'));
  };

  $('btn-type-note').addEventListener('click', () => setNoteMode(true));
  $('btn-cancel-note').addEventListener('click', () => {
    $('lock-error').classList.add('hidden');
    setNoteMode(false);
  });
  $('btn-lock-note').addEventListener('click', sealNoteText);
  $('note-input').addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault();
      sealNoteText();
    } else if (e.key === 'Escape') {
      e.preventDefault();
      setNoteMode(false);
    }
  });

  // Try a sample -> auto-seal immediately!
  $('btn-try-sample').addEventListener('click', async () => {
    const sample =
      'brave.new sample note\n' +
      'Created locally : ' + new Date().toISOString() + '\n' +
      'Locks           : X25519 + ML-KEM-1024 + pi-HQC-256 + AES-256-GCM\n\n' +
      'Every byte was encrypted inside your browser without a network request.\n';
    await performAutoSeal(asciiBytes(sample), 'sample-note.txt');
  });

  // 1-Click Copy Header SHA3-256 ID -> jade checkmark pill
  $('btn-copy-header-id').addEventListener('click', () => {
    if (state.lastHeaderSha3) {
      copyTextWithFeedback(state.lastHeaderSha3, $('btn-copy-header-id'), 'Copy ID');
    }
  });

  // 1-Click Print Archival Paper Recovery Key
  $('btn-print-paper-key').addEventListener('click', () => {
    if (state.lastAutoKeypair) {
      printPaperKey(state.lastAutoKeypair, {
        filename: state.lastSealedName || 'locked.pivault',
        headerSha3: state.lastHeaderSha3
      });
    }
  });

  // Optional recipient .pub key toggle
  $('btn-toggle-recipient').addEventListener('click', () => {
    const box = $('recipient-box');
    const show = box.classList.contains('hidden');
    box.classList.toggle('hidden', !show);
    $('btn-toggle-recipient').textContent = show ? 'Hide recipient key' : 'Use recipient key';
  });

  bindDropzone($('recipient-aperture'), $('recipient-file-input'), async (file) => {
    try {
      const bytes = await readFileBytes(file);
      applyRecipientPubKey(bytes, file.name);
    } catch (err) {
      setNotice($('lock-error'), 'err', `Invalid recipient key: ${escapeHtml(err.message)}`);
    }
  });

  $('btn-clear-recipient').addEventListener('click', () => {
    state.recipientPubBytes = null;
    state.recipientPubFp = null;
    $('recipient-aperture').classList.remove('is-loaded');
    $('recipient-title').textContent = 'Drop recipient .pub key';
    $('recipient-sub').textContent = 'Optional (14,007 B public key)';
    $('btn-clear-recipient').classList.add('hidden');
  });

  // Passphrase visibility toggles across Lock, Unlock, and Keys
  document.querySelectorAll('[data-pass-toggle]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const target = $(btn.dataset.passToggle);
      if (!target) return;
      const showing = target.type === 'text';
      target.type = showing ? 'password' : 'text';
      btn.textContent = showing ? 'Show' : 'Hide';
      btn.setAttribute('aria-pressed', showing ? 'false' : 'true');
    });
  });

  // Locked result actions
  $('btn-save-locked').addEventListener('click', () => {
    if (state.lastSealedBytes) triggerDownload(state.lastSealedBytes, state.lastSealedName || 'locked.pivault');
  });

  const lockPassInput = $('lock-sec-passphrase');
  const saveKeyBtn = $('btn-save-key');
  if (lockPassInput && saveKeyBtn) {
    lockPassInput.addEventListener('input', () => {
      saveKeyBtn.textContent = lockPassInput.value.length > 0 ? 'Save encrypted key' : 'Save key';
    });
  }

  saveKeyBtn.addEventListener('click', async () => {
    if (!state.lastAutoKeypair) return;
    const stem = (state.lastOrigName || 'brave-new').replace(/\.[^.]+$/, '');
    const pass = lockPassInput ? lockPassInput.value : '';
    if (!pass) {
      triggerDownload(state.lastAutoKeypair.secFile, `${stem}-key.sec`);
      return;
    }
    const prevText = saveKeyBtn.textContent;
    saveKeyBtn.disabled = true;
    saveKeyBtn.textContent = 'Wrapping key...';
    try {
      const wrapped = await wrapSecWithPassphrase(state.lastAutoKeypair.secFile, pass);
      triggerDownload(wrapped.wrappedBytes, `${stem}-key.sec.enc`);
      if (lockPassInput) lockPassInput.value = '';
      announce('Saved passphrase-protected .sec.enc key locally.');
    } catch (err) {
      setNotice($('lock-error'), 'err', `Could not wrap key: ${escapeHtml(err.message)}`);
    } finally {
      saveKeyBtn.disabled = false;
      saveKeyBtn.textContent = lockPassInput && lockPassInput.value.length > 0 ? prevText : 'Save key';
    }
  });

  $('btn-unlock-to-test').addEventListener('click', async () => {
    if (!state.lastSealedBytes || !state.lastAutoKeypair) return;
    resetUnlockStage();
    state.unlockVaultBytes = state.lastSealedBytes;
    state.unlockVaultName = state.lastSealedName;
    setUnlockSec(state.lastAutoKeypair.secFile, `Session key (${state.lastAutoKeypair.fingerprint.slice(0, 10)}...)`, false);
    switchHeroMode('unlock');
    await performAutoUnlock();
  });

  $('btn-lock-another').addEventListener('click', () => {
    state.lastPlaintextBytes = null;
    if (lockPassInput) lockPassInput.value = '';
    if (saveKeyBtn) saveKeyBtn.textContent = 'Save key';
    resetShareLinkPanel();
    $('lock-result').classList.add('hidden');
    $('lock-result').classList.remove('is-engaging');
    $('lock-error').classList.add('hidden');
    $('lock-drop-stage').classList.remove('hidden');
    setNoteMode(false);
  });

  // Unified Unlock aperture (accepts .pivault + .sec or passphrase-wrapped PIVSENC1 .sec.enc)
  async function ingestUnlockFiles(fileList) {
    const files = Array.from(fileList || []);
    if (!files.length) return;
    $('unlock-error').classList.add('hidden');
    for (const file of files) {
      const bytes = await readFileBytes(file);
      if (isPassphraseWrappedSec(bytes)) {
        state.pendingEncryptedSecBytes = bytes;
        state.pendingEncryptedSecName = file.name;
        setUnlockSec(null, null, false);
        state.unlockSecZeroAfterDecaps = false;
        const passBox = $('unlock-passphrase-box');
        const passTitle = $('unlock-pass-title');
        const passInput = $('unlock-sec-passphrase');
        if (passTitle) passTitle.textContent = `Passphrase-protected key: ${file.name} (PIVSENC1)`;
        if (passBox) passBox.classList.remove('hidden');
        if (passInput) {
          passInput.value = '';
          requestAnimationFrame(() => passInput.focus());
        }
        announce(`Passphrase-protected key ${file.name} detected. Enter passphrase to unwrap in local RAM.`);
        continue;
      }

      let isSec = false;
      try {
        const parsed = pivaultParseSec(bytes);
        state.pendingEncryptedSecBytes = null;
        state.pendingEncryptedSecName = null;
        state.unlockSecZeroAfterDecaps = false;
        const passBox = $('unlock-passphrase-box');
        if (passBox) passBox.classList.add('hidden');
        setUnlockSec(bytes, `${file.name} (${parsed.fingerprint.slice(0, 10)}...)`, true);
        isSec = true;
      } catch (_) {
        isSec = false;
      }
      if (!isSec) {
        if (/\.(?:sec|enc)$/i.test(file.name)) {
          setNotice($('unlock-error'), 'err', `Invalid key file: ${escapeHtml(file.name)}`);
          return;
        }
        state.unlockVaultBytes = bytes;
        state.unlockVaultName = file.name;
      }
    }
    updateUnlockApertureUI();
    await performAutoUnlock();
  }

  async function submitUnlockPassphrase() {
    const passInput = $('unlock-sec-passphrase');
    const submitBtn = $('btn-unlock-pass-submit');
    const passBox = $('unlock-passphrase-box');
    const errEl = $('unlock-error');
    if (!state.pendingEncryptedSecBytes || !passInput) return;

    const pass = passInput.value;
    if (!pass) {
      setNotice(errEl, 'err', 'Enter the passphrase to unwrap this encrypted .sec key.');
      passInput.focus();
      return;
    }

    errEl.classList.add('hidden');
    if (submitBtn) {
      submitBtn.disabled = true;
      submitBtn.textContent = 'Unwrapping...';
    }
    try {
      const res = await unwrapSecWithPassphrase(state.pendingEncryptedSecBytes, pass);
      const label = `${state.pendingEncryptedSecName || 'key.sec.enc'} (${res.fingerprint.slice(0, 10)}... unwrapped)`;
      state.pendingEncryptedSecBytes = null;
      state.pendingEncryptedSecName = null;
      state.unlockSecZeroAfterDecaps = true;
      setUnlockSec(res.secBytes, label, true);
      if (passBox) passBox.classList.add('hidden');
      updateUnlockApertureUI();
      if (state.unlockVaultBytes) {
        await performAutoUnlock();
      } else {
        announce('Encrypted secret key unwrapped in local RAM. Drop your .pivault file to open.');
      }
    } catch (err) {
      setNotice(errEl, 'err', escapeHtml(err.message));
      passInput.focus();
    } finally {
      passInput.value = '';
      if (submitBtn) {
        submitBtn.disabled = false;
        submitBtn.textContent = 'Unwrap';
      }
    }
  }

  const unlockPassSubmit = $('btn-unlock-pass-submit');
  const unlockPassCancel = $('btn-unlock-pass-cancel');
  const unlockPassInput = $('unlock-sec-passphrase');
  if (unlockPassSubmit) unlockPassSubmit.addEventListener('click', submitUnlockPassphrase);
  if (unlockPassInput) {
    unlockPassInput.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') {
        e.preventDefault();
        submitUnlockPassphrase();
      }
    });
  }
  if (unlockPassCancel) {
    unlockPassCancel.addEventListener('click', () => {
      state.pendingEncryptedSecBytes = null;
      state.pendingEncryptedSecName = null;
      if (unlockPassInput) unlockPassInput.value = '';
      const passBox = $('unlock-passphrase-box');
      if (passBox) passBox.classList.add('hidden');
      $('unlock-error').classList.add('hidden');
      updateUnlockApertureUI();
    });
  }

  const unlockAp = $('unlock-aperture');
  const unlockMulti = $('unlock-multi-input');
  ['dragenter', 'dragover'].forEach((ev) => {
    unlockAp.addEventListener(ev, (e) => {
      e.preventDefault();
      unlockAp.classList.add('is-dragover');
    });
  });
  ['dragleave', 'drop'].forEach((ev) => {
    unlockAp.addEventListener(ev, (e) => {
      e.preventDefault();
      unlockAp.classList.remove('is-dragover');
    });
  });
  unlockAp.addEventListener('drop', async (e) => {
    const files = e.dataTransfer && e.dataTransfer.files;
    if (files && files.length) await ingestUnlockFiles(files);
  });
  unlockMulti.addEventListener('change', async () => {
    if (unlockMulti.files && unlockMulti.files.length) {
      await ingestUnlockFiles(unlockMulti.files);
      unlockMulti.value = '';
    }
  });

  $('btn-pick-vault').addEventListener('click', () => $('unlock-vault-input').click());
  $('btn-pick-key').addEventListener('click', () => $('unlock-key-input').click());

  $('unlock-vault-input').addEventListener('change', async () => {
    const inp = $('unlock-vault-input');
    if (inp.files && inp.files[0]) {
      await ingestUnlockFiles([inp.files[0]]);
      inp.value = '';
    }
  });

  $('unlock-key-input').addEventListener('change', async () => {
    const inp = $('unlock-key-input');
    if (inp.files && inp.files[0]) {
      await ingestUnlockFiles([inp.files[0]]);
      inp.value = '';
    }
  });

  $('btn-use-session-key').addEventListener('click', async () => {
    if (!state.lastAutoKeypair) return;
    setUnlockSec(
      state.lastAutoKeypair.secFile,
      `Session key (${state.lastAutoKeypair.fingerprint.slice(0, 10)}...)`,
      false
    );
    updateUnlockApertureUI();
    await performAutoUnlock();
  });

  $('btn-unlock-clear').addEventListener('click', () => {
    resetUnlockStage();
  });

  $('btn-save-original').addEventListener('click', () => {
    if (state.unlockRestoredBytes) {
      triggerDownload(state.unlockRestoredBytes, state.unlockRestoredName || 'restored.bin');
    }
  });

  const dlAllBtn = $('btn-download-all-files');
  if (dlAllBtn) {
    dlAllBtn.addEventListener('click', () => {
      const files = state.unlockBundleFiles;
      if (!Array.isArray(files) || files.length === 0) return;
      files.forEach((entry, i) => {
        const baseName = entry.name.split('/').pop() || `file-${i + 1}`;
        setTimeout(() => triggerDownload(entry.data, baseName), i * 150);
      });
      announce(`Downloading all ${files.length} files from archive.`);
    });
  }

  $('btn-unlock-another').addEventListener('click', () => {
    resetUnlockStage();
  });
}

// ---------------------------------------------------------------------------
// Screen 3: Visual Proof ("One shuffle. Zero weak keys.")
// ---------------------------------------------------------------------------

function initVisualizers() {
  const grid = $('spotlight-grid');
  if (!grid) return;

  function updateScores(info) {
    const rawRate = info.raw.trials > 0 ? (100 * info.raw.failures) / info.raw.trials : 0;
    const piRate = info.pi.trials > 0 ? (100 * info.pi.failures) / info.pi.trials : 0;
    $('score-raw-rate').textContent = `${rawRate.toFixed(1)}%`;
    $('score-raw-count').textContent = `${info.raw.failures} / ${info.raw.trials}`;
    $('score-pi-rate').textContent = `${piRate.toFixed(1)}%`;
    $('score-pi-count').textContent = `${info.pi.failures} / ${info.pi.trials}`;
  }

  const viz = new WeakKeyCollapseVisualizer(
    {
      grid,
      rawPlate: $('plate-raw'),
      rawWell: $('well-raw'),
      rawBars: $('bars-raw'),
      rawTip: $('tip-raw'),
      rawPill: $('pill-raw'),
      rawGaugeFill: $('gauge-raw-fill'),
      rawGaugeLimit: $('gauge-raw-limit'),
      rawVerdict: $('verdict-raw'),
      piPlate: $('plate-pihqc'),
      piWell: $('well-pihqc'),
      piBars: $('bars-pihqc'),
      piTip: $('tip-pihqc'),
      piPill: $('pill-pihqc'),
      piGaugeFill: $('gauge-pi-fill'),
      piGaugeLimit: $('gauge-pi-limit'),
      piVerdict: $('verdict-pihqc')
    },
    updateScores
  );
  state.weakKeyViz = viz;
  viz.start();

  const toggleBtn = $('btn-sim-toggle');
  if (viz.reducedMotion && toggleBtn) {
    toggleBtn.textContent = 'Resume';
  }

  document.querySelectorAll('[data-sim-mode]').forEach((btn) => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-sim-mode]').forEach((b) => b.classList.remove('is-active'));
      btn.classList.add('is-active');
      viz.setMode(btn.dataset.simMode);
    });
  });

  $('btn-sim-burst').addEventListener('click', () => {
    viz.runBurst(50);
    const rPct = ((100 * viz.rawStats.failures) / viz.rawStats.trials).toFixed(1);
    const pPct = ((100 * viz.piStats.failures) / viz.piStats.trials).toFixed(1);
    announce(`Ran 50 tests. Without shuffle: ${rPct}% failed. With pi-HQC: ${pPct}% failed.`);
  });

  document.querySelectorAll('[data-sim-key]').forEach((btn) => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('[data-sim-key]').forEach((b) => b.classList.remove('is-active'));
      btn.classList.add('is-active');
      viz.setKeyType(btn.dataset.simKey);
    });
  });

  toggleBtn.addEventListener('click', () => {
    viz.reducedMotion = false;
    const next = !viz.running;
    viz.setRunning(next);
    toggleBtn.textContent = next ? 'Pause' : 'Resume';
  });

  $('btn-sim-step').addEventListener('click', () => {
    viz.setRunning(false);
    toggleBtn.textContent = 'Resume';
    viz.stepOnce();
  });

  $('btn-sim-reset').addEventListener('click', () => {
    viz.resetStats();
    viz.stepOnce();
  });

  const mathDetails = $('sim-math-details');
  mathDetails.addEventListener('toggle', () => {
    if (mathDetails.open) {
      if (!state.lemireViz) {
        state.lemireViz = new LemireBiasVisualizer($('lemire-canvas'));
      } else {
        state.lemireViz.resizeNow();
      }
    }
  });

  $('btn-lemire-more').addEventListener('click', () => {
    if (state.lemireViz) state.lemireViz.addSamples(10000);
  });
}

// ---------------------------------------------------------------------------
// Screen 4: Technical Reference Drawers
// ---------------------------------------------------------------------------

function renderLabManifest(m) {
  const wrap = $('lab-manifest');
  const grid = $('lab-manifest-grid');
  wrap.classList.remove('hidden');

  const items = [
    ['Container & Suite', `${m.magic} (v${m.version}, suite ${m.suiteHex})`, false],
    ['Framing & Chunks', `${m.framingValid ? 'Valid' : 'Corrupted'} &middot; <span class="nowrap-token">${m.chunks} chunk(s)</span> @ <span class="nowrap-token">${m.chunkSize.toLocaleString()} B</span>`, false],
    ['Total / Plaintext', `<span class="nowrap-token">${formatBytes(m.totalFileBytes)}</span> &rarr; ~<span class="nowrap-token">${formatBytes(m.estimatedPlaintextBytes)}</span>`, false],
    [
      'KEM Ciphertexts',
      `<span class="nowrap-token">X25519 (${m.components.x25519CtBytes.toLocaleString()} B)</span> + ` +
      `<span class="nowrap-token">ML-KEM-1024 (${m.components.mlkem1024CtBytes.toLocaleString()} B)</span> + ` +
      `<span class="nowrap-token">pi-HQC-256 (${m.components.pihqc256CtBytes.toLocaleString()} B)</span>`,
      false
    ],
    ['Recipient PK Hash', m.recipientFingerprint, true],
    ['Header SHA3-256', m.headerSha3_256, true],
    ['128-bit File Salt', m.fileSaltHex, true],
    ['DFR Guarantee', `<span class="nowrap-token">pi-HQC-256</span> Lean-4-Certified Worst-Case <span class="nowrap-token">&lt; 2^-256.58</span> <span class="nowrap-token">(Zero Weak Keys)</span>`, false]
  ];

  grid.innerHTML = items
    .map(
      ([k, v, isHex]) =>
        `<div class="kv-box"><div class="kv-label">${k}</div><div class="kv-val${isHex ? ' hex-hash' : ''}">${v}</div></div>`
    )
    .join('');
}

function updateLabTamperBtn() {
  $('btn-lab-tamper').classList.toggle('hidden', !(state.labVaultBytes && state.labSecBytes));
}

function loadLabVault(bytes, filename) {
  state.labVaultBytes = bytes;
  state.labVaultName = filename;
  $('lab-inspect-drop').classList.add('is-loaded');
  $('lab-inspect-title').textContent = filename;
  $('lab-tamper-status').classList.add('hidden');
  try {
    const manifest = pivaultInspect(bytes);
    $('lab-inspect-sub').textContent = `PIVAULT1 v${manifest.version} · ${manifest.chunks} chunk(s)`;
    renderLabManifest(manifest);
  } catch (err) {
    $('lab-manifest').classList.add('hidden');
    setNotice($('lab-tamper-status'), 'err', `Inspect error: ${escapeHtml(err.message)}`);
  }
  updateLabTamperBtn();
}

function loadLabSec(bytes, label) {
  if (isPassphraseWrappedSec(bytes)) {
    throw new Error('Passphrase-protected .sec key (PIVSENC1). Use the Unlock tab above to unwrap it, or drop a raw 17,271 B .sec key here.');
  }
  const parsed = pivaultParseSec(bytes);
  state.labSecBytes = bytes;
  $('lab-sec-drop').classList.add('is-loaded');
  $('lab-sec-title').textContent = label;
  $('lab-sec-sub').textContent = `Ready (${parsed.fingerprint.slice(0, 14)}...)`;
  updateLabTamperBtn();
}

// ---------------------------------------------------------------------------
// Standalone Keys Section (#keys): Keypair Generator & Paper Key Restore
// ---------------------------------------------------------------------------

function scrubRestoredPaperKey() {
  if (state.restoredPaperSecBytes) {
    state.restoredPaperSecBytes.fill(0);
    state.restoredPaperSecBytes = null;
  }
  state.restoredPaperPubBytes = null;
  state.restoredPaperSecFp = null;
}

function initKeysSection() {
  const kgBtn = $('btn-lab-keygen');
  const dlPubBtn = $('btn-lab-dl-pub');
  const dlSecBtn = $('btn-lab-dl-sec');
  const printKeyBtn = $('btn-lab-print-key');
  const usePubBtn = $('btn-lab-use-pub');
  const copySeedBtn = $('btn-lab-copy-seed');
  const keysPassInput = $('keys-sec-passphrase');

  if (keysPassInput && dlSecBtn) {
    keysPassInput.addEventListener('input', () => {
      dlSecBtn.textContent = keysPassInput.value.length > 0 ? 'Save encrypted .sec.enc' : 'Save brave-new.sec';
    });
  }

  if (kgBtn) {
    kgBtn.addEventListener('click', () => {
      scrubKeypair(state.labKeypair);
      const t0 = performance.now();
      const kp = generateSeededKeypair();
      const dt = performance.now() - t0;
      const seedPaper = formatSeedPaperKey(kp.seed, kp.fingerprint);
      state.labKeypair = kp;
      state.labSeedPaperLine = seedPaper.line;

      $('lab-keygen-output').classList.remove('hidden');
      if (dlPubBtn) dlPubBtn.classList.remove('hidden');
      if (dlSecBtn) {
        dlSecBtn.classList.remove('hidden');
        dlSecBtn.textContent = keysPassInput && keysPassInput.value.length > 0 ? 'Save encrypted .sec.enc' : 'Save brave-new.sec';
      }
      if (printKeyBtn) printKeyBtn.classList.remove('hidden');
      if (usePubBtn) usePubBtn.classList.remove('hidden');
      const seedLineEl = $('lab-seed-line');
      if (seedLineEl) seedLineEl.textContent = seedPaper.line;
      $('lab-fingerprint').textContent = kp.fingerprint;
      setNotice(
        $('lab-kg-status'),
        'ok',
        `Derived from fresh 32-byte seed in ${dt.toFixed(2)} ms locally. <code>brave-new.pub</code> (<span class="nowrap-token">14,007 B</span>) and ` +
        `<code>brave-new.sec</code> (<span class="nowrap-token">17,271 B</span>) match C11 <code>pi-vault</code> byte-for-byte.`
      );
      announce('Generated triple-hybrid public and secret keypair from 32-byte seed locally in RAM.');
    });
  }

  if (copySeedBtn) {
    copySeedBtn.addEventListener('click', () => {
      if (state.labSeedPaperLine) {
        copyTextWithFeedback(state.labSeedPaperLine, copySeedBtn, 'Copy seed');
      }
    });
  }

  if (dlPubBtn) {
    dlPubBtn.addEventListener('click', () => {
      if (state.labKeypair) triggerDownload(state.labKeypair.pubFile, 'brave-new.pub');
    });
  }

  if (dlSecBtn) {
    dlSecBtn.addEventListener('click', async () => {
      if (!state.labKeypair) return;
      const pass = keysPassInput ? keysPassInput.value : '';
      if (!pass) {
        triggerDownload(state.labKeypair.secFile, 'brave-new.sec');
        return;
      }
      dlSecBtn.disabled = true;
      dlSecBtn.textContent = 'Wrapping .sec...';
      try {
        const wrapped = await wrapSecWithPassphrase(state.labKeypair.secFile, pass);
        triggerDownload(wrapped.wrappedBytes, 'brave-new.sec.enc');
        if (keysPassInput) keysPassInput.value = '';
        const fbNote = wrapped.isFallback ? ' (non-constant-time pure-JS fallback)' : '';
        setNotice(
          $('lab-kg-status'),
          'ok',
          `Saved passphrase-protected <code>brave-new.sec.enc</code> (<code>17,327 B</code>, <code>PIVSENC1</code>, ` +
          `PBKDF2-HMAC-SHA256 <code>600,000</code> iters + AES-256-GCM${escapeHtml(fbNote)}).`
        );
        announce('Saved passphrase-protected secret key brave-new.sec.enc.');
      } catch (err) {
        setNotice($('lab-kg-status'), 'err', `Could not wrap .sec key: ${escapeHtml(err.message)}`);
      } finally {
        dlSecBtn.disabled = false;
        dlSecBtn.textContent = keysPassInput && keysPassInput.value.length > 0 ? 'Save encrypted .sec.enc' : 'Save brave-new.sec';
      }
    });
  }

  if (printKeyBtn) {
    printKeyBtn.addEventListener('click', () => {
      if (state.labKeypair) {
        printPaperKey(state.labKeypair, { filename: 'brave-new.sec' });
      }
    });
  }

  if (usePubBtn) {
    usePubBtn.addEventListener('click', () => {
      if (!state.labKeypair) return;
      applyRecipientPubKey(state.labKeypair.pubFile, 'brave-new.pub (from Keys)');
      switchHeroMode('lock');
      $('lock-result').classList.add('hidden');
      $('lock-result').classList.remove('is-engaging');
      $('lock-drop-stage').classList.remove('hidden');
      scrollSmoothTo($('top'));
      announce('Loaded generated .pub public key as recipient in Lock mode.');
    });
  }

  // Paper Key Restore (1-line PIVAULT-SEED-V1 + legacy 480-row + raw Base64)
  const paperInput = $('paper-restore-input');
  const paperVerifyBtn = $('btn-paper-restore');
  const paperClearBtn = $('btn-paper-clear');
  const paperCounter = $('paper-restore-counter');
  const paperStatus = $('paper-restore-status');
  const paperResult = $('paper-restore-result');
  const paperSecSha3El = $('paper-restore-sec-sha3');
  const paperPkFpEl = $('paper-restore-pk-fp');
  const paperDlBtn = $('btn-paper-dl-sec');
  const paperDlPubBtn = $('btn-paper-dl-pub');
  const paperLoadBtn = $('btn-paper-load-unlock');
  const paperUsePubBtn = $('btn-paper-use-pub');

  let liveValidateTimer = null;

  function runPaperKeyRestore(isExplicitClick) {
    if (!paperInput) return;
    scrubRestoredPaperKey();
    if (paperResult) paperResult.classList.add('hidden');
    if (paperDlPubBtn) paperDlPubBtn.classList.add('hidden');
    if (paperUsePubBtn) paperUsePubBtn.classList.add('hidden');

    const raw = paperInput.value;
    if (!raw.trim()) {
      if (paperCounter) paperCounter.textContent = '';
      if (isExplicitClick && paperStatus) {
        setNotice(paperStatus, 'err', 'Paste your 1-line PIVAULT-SEED-V1 seed, legacy 480-row paper key, or raw Base64 first.');
      } else if (paperStatus) {
        paperStatus.classList.add('hidden');
      }
      return;
    }

    const res = parsePaperKeyText(raw);

    if (paperCounter) {
      if (res.mode === 'seed-v1') {
        paperCounter.textContent = res.ok ? '1-line PIVAULT-SEED-V1 · checksum OK' : '1-line PIVAULT-SEED-V1';
      } else if (res.mode === 'numbered') {
        const chkText = res.checksumsVerified > 0 ? ` · ${res.checksumsVerified} checksum(s) OK` : '';
        paperCounter.textContent = `${res.rowsChecked} / 480 rows${chkText}`;
      } else {
        paperCounter.textContent = 'Raw Base64 input';
      }
    }

    if (!res.ok) {
      const failSummary = res.mode === 'numbered' && res.failingRows && res.failingRows.length > 0
        ? `<strong>Check row${res.failingRows.length > 1 ? 's' : ''} ${res.failingRows.map((n) => String(n).padStart(3, '0')).join(', ')}:</strong> `
        : '';
      const maxShown = 6;
      const shown = res.errors.slice(0, maxShown).map((e) => escapeHtml(e)).join('<br>');
      const extra = res.errors.length > maxShown
        ? `<br><em>...and ${res.errors.length - maxShown} more issue(s).</em>`
        : '';
      setNotice(paperStatus, 'err', `${failSummary}${shown}${extra}`);
      if (isExplicitClick) {
        announce('Paper key verification failed.');
      }
      return;
    }

    if (res.seed instanceof Uint8Array) res.seed.fill(0);
    state.restoredPaperSecBytes = res.secBytes;
    state.restoredPaperPubBytes = res.pubBytes || null;
    state.restoredPaperSecFp = res.fingerprint;
    if (paperSecSha3El) paperSecSha3El.textContent = res.secSha3_256;
    if (paperPkFpEl) paperPkFpEl.textContent = res.fingerprint;
    if (paperDlPubBtn) paperDlPubBtn.classList.toggle('hidden', !state.restoredPaperPubBytes);
    if (paperUsePubBtn) paperUsePubBtn.classList.toggle('hidden', !state.restoredPaperPubBytes);
    if (paperResult) paperResult.classList.remove('hidden');

    if (res.mode === 'seed-v1') {
      const extraChecks = [];
      if (res.checksumsVerified > 0) extraChecks.push('[XXXX] checksum verified');
      if (res.expectedFingerprintMatched) extraChecks.push('Recipient SHA3-256 matched');
      if (res.expectedSha3Matched) extraChecks.push('Secret SHA3-256 matched');
      const note = extraChecks.length > 0 ? ` ${extraChecks.join(' · ')}.` : '';
      setNotice(
        paperStatus,
        'ok',
        `<strong>Restored exact 14,007 B .pub and 17,271 B .sec keypair locally from 1-line PIVAULT-SEED-V1.</strong>${escapeHtml(note)}`
      );
      announce('1-line seed verified and exact public and secret keypair restored locally.');
    } else {
      const modeSummary = res.mode === 'numbered'
        ? `All ${res.rowsChecked} rows and ${res.checksumsVerified} SHA3-256 checksum(s) verified`
        : 'Raw Base64 decoded and PIVSEC01 structure verified';
      const shaNote = res.expectedSha3Matched ? ' · Pasted SHA3-256 matched' : '';
      setNotice(
        paperStatus,
        'ok',
        `<strong>Restored exact 17,271 B .sec key locally.</strong> ${escapeHtml(modeSummary)}${escapeHtml(shaNote)}.`
      );
      announce('Paper backup verified and exact 17,271-byte secret key restored locally.');
    }
  }

  if (paperInput) {
    paperInput.addEventListener('input', () => {
      scrubRestoredPaperKey();
      if (paperResult) paperResult.classList.add('hidden');
      if (liveValidateTimer) clearTimeout(liveValidateTimer);
      liveValidateTimer = setTimeout(() => {
        liveValidateTimer = null;
        runPaperKeyRestore(false);
      }, 150);
    });
  }

  if (paperVerifyBtn) {
    paperVerifyBtn.addEventListener('click', () => {
      if (liveValidateTimer) {
        clearTimeout(liveValidateTimer);
        liveValidateTimer = null;
      }
      runPaperKeyRestore(true);
    });
  }

  if (paperClearBtn) {
    paperClearBtn.addEventListener('click', () => {
      if (liveValidateTimer) {
        clearTimeout(liveValidateTimer);
        liveValidateTimer = null;
      }
      scrubRestoredPaperKey();
      if (paperInput) paperInput.value = '';
      if (paperCounter) paperCounter.textContent = '';
      if (paperStatus) paperStatus.classList.add('hidden');
      if (paperResult) paperResult.classList.add('hidden');
      announce('Cleared Paper Key input and scrubbed restored secret key from RAM.');
    });
  }

  if (paperDlBtn) {
    paperDlBtn.addEventListener('click', () => {
      if (state.restoredPaperSecBytes) {
        triggerDownload(state.restoredPaperSecBytes, 'brave-new-restored.sec');
      }
    });
  }

  if (paperDlPubBtn) {
    paperDlPubBtn.addEventListener('click', () => {
      if (state.restoredPaperPubBytes) {
        triggerDownload(state.restoredPaperPubBytes, 'brave-new-restored.pub');
      }
    });
  }

  if (paperUsePubBtn) {
    paperUsePubBtn.addEventListener('click', () => {
      if (!state.restoredPaperPubBytes) return;
      applyRecipientPubKey(state.restoredPaperPubBytes, 'brave-new-restored.pub (from seed)');
      switchHeroMode('lock');
      $('lock-result').classList.add('hidden');
      $('lock-result').classList.remove('is-engaging');
      $('lock-drop-stage').classList.remove('hidden');
      scrollSmoothTo($('top'));
      announce('Loaded restored .pub public key as recipient in Lock mode.');
    });
  }

  if (paperLoadBtn) {
    paperLoadBtn.addEventListener('click', async () => {
      if (!state.restoredPaperSecBytes || !state.restoredPaperSecFp) return;
      const handoffCopy = new Uint8Array(state.restoredPaperSecBytes);
      const fpShort = state.restoredPaperSecFp.slice(0, 10);
      scrubRestoredPaperKey();
      if (paperInput) paperInput.value = '';
      if (paperCounter) paperCounter.textContent = '';
      if (paperResult) paperResult.classList.add('hidden');
      if (paperStatus) {
        setNotice(
          paperStatus,
          'ok',
          `Loaded restored key (<code>${escapeHtml(fpShort)}...</code>) into Unlock and scrubbed restore buffer.`
        );
      }

      const prevVaultBytes = state.unlockVaultBytes;
      const prevVaultName = state.unlockVaultName;
      resetUnlockStage();
      state.unlockVaultBytes = prevVaultBytes;
      state.unlockVaultName = prevVaultName;
      setUnlockSec(handoffCopy, `Restored paper key (${fpShort}...)`, true);
      switchHeroMode('unlock');
      updateUnlockApertureUI();
      scrollSmoothTo($('top'));
      if (state.unlockVaultBytes) {
        await performAutoUnlock();
      } else {
        announce('Restored secret key loaded into Unlock. Drop your .pivault file to open.');
      }
    });
  }
}

function initReferenceDrawers() {
  $('btn-copy-cli').addEventListener('click', () => {
    const cli = $('cli-interop-code');
    if (cli) copyTextWithFeedback(cli.textContent.trim(), $('btn-copy-cli'), 'Copy CLI');
  });

  $('btn-copy-pillar').addEventListener('click', () => {
    const code = $('pillar-code');
    if (code) copyTextWithFeedback(code.textContent.trim(), $('btn-copy-pillar'), 'Copy theorem');
  });

  $('btn-copy-lake').addEventListener('click', () => {
    copyTextWithFeedback('lake build', $('btn-copy-lake'), 'Copy command');
  });

  bindDropzone($('lab-inspect-drop'), $('lab-inspect-input'), async (file) => {
    loadLabVault(await readFileBytes(file), file.name);
  });

  bindDropzone($('lab-sec-drop'), $('lab-sec-input'), async (file) => {
    try {
      loadLabSec(await readFileBytes(file), file.name);
    } catch (err) {
      setNotice($('lab-tamper-status'), 'err', `Invalid .sec key: ${escapeHtml(err.message)}`);
    }
  });

  $('btn-lab-load-session').addEventListener('click', () => {
    if (!state.lastSealedBytes || !state.lastAutoKeypair) return;
    loadLabVault(state.lastSealedBytes, state.lastSealedName || 'locked.pivault');
    loadLabSec(state.lastAutoKeypair.secFile, 'Session key');
  });

  $('btn-lab-tamper').addEventListener('click', async () => {
    if (!state.labVaultBytes || !state.labSecBytes) return;
    const mutated = new Uint8Array(state.labVaultBytes);
    mutated[5000] ^= 0x01;
    try {
      await pivaultDecrypt(state.labSecBytes, mutated);
      setNotice($('lab-tamper-status'), 'err', 'Unexpected error: tampered file was not rejected!');
    } catch (err) {
      setNotice(
        $('lab-tamper-status'),
        'ok',
        `<strong>Tamper test passed:</strong> Flipped 1 bit in <code>pi-HQC-256</code> ciphertext (byte 5,000). ` +
        `AEAD aborted immediately:<br><code>${escapeHtml(err.message)}</code>`
      );
    }
  });

  // Lean 4 5-Pillar Explorer
  function selectPillar(idx) {
    const p = LEAN_PILLARS[idx];
    if (!p) return;
    document.querySelectorAll('[data-pillar]').forEach((btn) => {
      btn.classList.toggle('is-active', Number(btn.dataset.pillar) === idx);
    });
    $('pillar-title').textContent = p.title;
    $('pillar-file').textContent = p.file;
    $('pillar-desc').textContent = p.desc;
    $('pillar-code').textContent = p.code;
  }

  document.querySelectorAll('[data-pillar]').forEach((btn) => {
    btn.addEventListener('click', () => selectPillar(Number(btn.dataset.pillar)));
  });
  selectPillar(0);

  // Benchmark tables
  document.querySelectorAll('[data-bench-tab]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const target = btn.dataset.benchTab;
      document.querySelectorAll('[data-bench-tab]').forEach((b) => {
        b.classList.toggle('is-active', b.dataset.benchTab === target);
      });
      ['isd', 'speed', 'sizes'].forEach((name) => {
        const panel = $(`bench-panel-${name}`);
        if (panel) panel.classList.toggle('hidden', name !== target);
      });
    });
  });

  // Offline bundle detection
  if (globalThis.__BRAVE_NEW_OFFLINE__ === true) {
    const desc = $('offline-banner-desc');
    const action = $('offline-banner-action');
    const footLink = $('footer-offline-link');
    if (desc) {
      desc.innerHTML =
        'You are running the <strong>self-contained air-gapped offline edition</strong> of <code>brave.new</code>. ' +
        'All cryptography and proofs live inside this single HTML file.';
    }
    if (action) {
      action.innerHTML = '<span class="offline-pill"><span class="jade-dot" aria-hidden="true"></span><span>Offline bundle active</span></span>';
    }
    if (footLink) {
      footLink.textContent = 'Running offline app';
      footLink.removeAttribute('href');
      footLink.removeAttribute('download');
    }
    const agentLine = $('agent-links-line');
    if (agentLine) agentLine.classList.add('hidden');
    const navPlus = $('nav-plus-link');
    if (navPlus) navPlus.classList.add('hidden');
  }
}

// ---------------------------------------------------------------------------
// 1. Cursor-Tracked Monochrome Specular Bezel Sheen (Fine Hover Pointers Only)
// ---------------------------------------------------------------------------

function initBezelSheen() {
  if (typeof window === 'undefined' || typeof window.matchMedia !== 'function') return;
  if (prefersReducedMotion()) return;
  const fineHover = window.matchMedia('(hover: hover) and (pointer: fine)');
  if (!fineHover.matches) return;

  document.querySelectorAll('.bezel-tray').forEach((tray) => {
    let rafId = null;
    let lastX = 0;
    let lastY = 0;

    tray.addEventListener('pointermove', (e) => {
      if (e.pointerType !== 'mouse' && e.pointerType !== 'pen') return;
      const rect = tray.getBoundingClientRect();
      lastX = e.clientX - rect.left;
      lastY = e.clientY - rect.top;
      if (!rafId) {
        rafId = requestAnimationFrame(() => {
          tray.style.setProperty('--mx', `${lastX.toFixed(1)}px`);
          tray.style.setProperty('--my', `${lastY.toFixed(1)}px`);
          tray.classList.add('has-sheen');
          rafId = null;
        });
      }
    });

    tray.addEventListener('pointerleave', () => {
      if (rafId) {
        cancelAnimationFrame(rafId);
        rafId = null;
      }
      tray.classList.remove('has-sheen');
    });
  });
}

// ---------------------------------------------------------------------------
// 2. Morphing Home-Indicator Capsules on the 01 / 02 / 03 Triptych
// ---------------------------------------------------------------------------

function initTriptychCapsules() {
  document.querySelectorAll('[data-tri-drawer]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const drawerId = btn.dataset.triDrawer;
      const scrollTarget = drawerId === 'drawer-mission' ? 'offline-banner' : drawerId;
      openReferenceDrawer(drawerId, scrollTarget);
    });
  });

  document.querySelectorAll('[data-open-keygen]').forEach((btn) => {
    btn.addEventListener('click', () => {
      openKeygenLab();
    });
  });

  const proofNav = $('nav-proof-link');
  if (proofNav) {
    proofNav.addEventListener('click', (e) => {
      const proofSec = $('proof');
      if (proofSec) {
        e.preventDefault();
        scrollSmoothTo(proofSec);
      }
    });
  }
}

// ---------------------------------------------------------------------------
// 3. Floating Command Palette (Cmd+K / Ctrl+K / Slash)
// ---------------------------------------------------------------------------

function initCommandPalette() {
  const overlay = $('cmd-overlay');
  const input = $('cmd-input');
  const listEl = $('cmd-list');
  const triggerBtn = $('btn-cmd-palette');
  if (!overlay || !input || !listEl) return;

  const ICONS = {
    key: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><circle cx="6.2" cy="11.5" r="3.2"/><path d="M8.6 9.1 15 2.8M12.5 5.3l2 2M14.2 3.6l1.8 1.8"/></svg>',
    lock: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><rect x="3.5" y="8" width="11" height="7.5" rx="2"/><path d="M6 8V5.8a3 3 0 0 1 6 0V8"/></svg>',
    note: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="2.5" width="12" height="13" rx="2"/><path d="M6 6.5h6M6 9.5h6M6 12.5h3.5"/></svg>',
    sample: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M9 2.5v13M2.5 9h13"/><circle cx="9" cy="9" r="6.2"/></svg>',
    unlock: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><rect x="3.5" y="8" width="11" height="7.5" rx="2"/><path d="M6 8V5.8a3 3 0 0 1 5.6-1.4"/></svg>',
    bars: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M4 14V9M9 14V4M14 14V7"/></svg>',
    tamper: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M9 2.5 15 5.2v4.3c0 3.3-2.5 5.5-6 6.5-3.5-1-6-3.2-6-6.5V5.2L9 2.5Z"/><path d="M9 6.5v3.2M9 12.2h.01"/></svg>',
    proof: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><rect x="2.75" y="2.75" width="12.5" height="12.5" rx="3"/><path d="M6.25 9.25 8.15 11.15 12 7"/></svg>',
    arch: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M9 2.25 15.25 5.5 9 8.75 2.75 5.5 9 2.25Z"/><path d="M2.75 9 9 12.25 15.25 9"/><path d="M2.75 12.5 9 15.75 15.25 12.5"/></svg>',
    plus: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><circle cx="9" cy="9" r="6.25"/><path d="M9 6v6M6 9h6"/></svg>',
    download: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round"><path d="M9 3v8.5M5.8 8.5 9 11.8l3.2-3.3M3.5 14.5h11"/></svg>',
    theme: '<svg viewBox="0 0 18 18" fill="none" stroke="currentColor" stroke-width="1.5"><circle cx="9" cy="9" r="6"/><path d="M9 3a6 6 0 0 1 0 12Z" fill="currentColor" stroke="none"/></svg>'
  };

  const COMMANDS = [
    {
      id: 'generate-keypair',
      title: 'Generate .pub / .sec keypair',
      sub: 'Jump to Keys & create a triple-hybrid recipient keypair locally',
      kbd: 'Keys',
      icon: ICONS.key,
      keywords: 'generate keypair keygen pub sec keys recipient key lab',
      run: () => openKeygenLab()
    },
    {
      id: 'restore-paper-key',
      title: 'Restore .sec from paper backup',
      sub: 'Verify 1-line PIVAULT-SEED-V1 seed (or legacy 480-row backup) & reconstruct keys offline',
      kbd: 'Restore',
      icon: ICONS.key,
      keywords: 'restore paper key seed backup recovery checksum sec pub base32 base64',
      run: () => {
        const sec = $('keys');
        const ta = $('paper-restore-input');
        scrollSmoothTo(sec || ta);
        if (ta) requestAnimationFrame(() => ta.focus({ preventScroll: true }));
      }
    },
    {
      id: 'lock-file',
      title: 'Lock a file',
      sub: 'Choose any local file to seal with 3 locks',
      kbd: 'Lock',
      icon: ICONS.lock,
      keywords: 'encrypt seal file pivault x25519 mlkem pihqc',
      run: () => {
        switchHeroMode('lock');
        $('lock-result').classList.add('hidden');
        $('lock-drop-stage').classList.remove('hidden');
        const noteStage = $('note-stage');
        if (noteStage && !noteStage.classList.contains('hidden')) $('btn-cancel-note').click();
        scrollSmoothTo($('top'));
        const inp = $('lock-file-input');
        if (inp) inp.click();
      }
    },
    {
      id: 'unlock-file',
      title: 'Unlock a file',
      sub: 'Switch to Unlock mode (.pivault + .sec)',
      kbd: 'Unlock',
      icon: ICONS.unlock,
      keywords: 'decrypt open restore pivault sec key',
      run: () => {
        switchHeroMode('unlock');
        scrollSmoothTo($('top'));
      }
    },
    {
      id: 'storage-arch',
      title: 'Storage & architecture',
      sub: 'Inspect RAM-only default, R2 WEUR, Durable Object burn, wire specs & safe sharing',
      kbd: 'Arch',
      icon: ICONS.arch,
      keywords: 'storage r2 weur durable object burn threat model architecture privacy share network ram',
      run: () => openReferenceDrawer('drawer-storage')
    },
    {
      id: 'run-50',
      title: 'Live weak-key proof',
      sub: 'Jump to simulator & run 50 live cyclic HQC vs pi-HQC trials',
      kbd: 'Proof',
      icon: ICONS.bars,
      keywords: 'weak key simulator burst shuffle bars proof 98 live',
      run: () => {
        scrollSmoothTo($('proof'));
        $('btn-sim-burst').click();
      }
    },
    {
      id: 'open-plus',
      title: 'Open brave.new+',
      sub: '100 MiB encrypted links, accountless SHA-256 billing, Teams & Enterprise',
      kbd: 'Plus',
      icon: ICONS.plus,
      keywords: 'plus upgrade billing stripe pricing teams enterprise vault links',
      run: () => {
        if (globalThis.__BRAVE_NEW_OFFLINE__ === true) {
          openReferenceDrawer('drawer-mission');
          return;
        }
        window.location.assign('/plus');
      }
    },
    {
      id: 'type-note',
      title: 'Type & lock a private note',
      sub: 'Seal a quick text message into .pivault in 2 seconds',
      kbd: 'Note',
      icon: ICONS.note,
      keywords: 'text message write note private memo',
      run: () => {
        if (state.openNoteMode) state.openNoteMode();
      }
    },
    {
      id: 'try-sample',
      title: 'Try sample document',
      sub: 'Auto-seal a live demo note locally in ~10 ms',
      kbd: 'Demo',
      icon: ICONS.sample,
      keywords: 'demo test example auto seal',
      run: () => {
        switchHeroMode('lock');
        scrollSmoothTo($('top'));
        $('btn-try-sample').click();
      }
    },
    {
      id: 'tamper-test',
      title: 'Test 1-bit tamper rejection',
      sub: 'Open Key Lab & verify immediate AEAD tamper abort',
      kbd: 'Lab',
      icon: ICONS.tamper,
      keywords: 'tamper flip bit aead gcm inspect header keygen',
      run: () => {
        openReferenceDrawer('drawer-lab');
        if (state.lastSealedBytes && state.lastAutoKeypair) {
          $('btn-lab-load-session').click();
          setTimeout(() => $('btn-lab-tamper').click(), 120);
        }
      }
    },
    {
      id: 'lean-proof',
      title: 'Open Lean 4 proof explorer',
      sub: 'Inspect 4,071-line 5-pillar theorems & zero custom axioms',
      kbd: 'Lean 4',
      icon: ICONS.proof,
      keywords: 'formal verification theorem lean axioms dfr paper g',
      run: () => openReferenceDrawer('drawer-lean')
    },
    {
      id: 'download-offline',
      title: 'Download offline app',
      sub: 'Save self-contained air-gapped brave-new-offline.html',
      kbd: 'Offline',
      icon: ICONS.download,
      keywords: 'airgap single file html download offline',
      run: () => {
        if (globalThis.__BRAVE_NEW_OFFLINE__ === true) {
          openReferenceDrawer('drawer-mission', 'offline-banner');
          return;
        }
        const dl = $('footer-offline-link');
        if (dl && dl.getAttribute('href')) dl.click();
        else openReferenceDrawer('drawer-mission', 'offline-banner');
      }
    },
    {
      id: 'toggle-theme',
      title: 'Switch Day / Night theme',
      sub: 'Toggle pure gallery white & obsidian dark appearance',
      kbd: 'Theme',
      icon: ICONS.theme,
      keywords: 'dark light mode night day appearance',
      run: () => $('theme-toggle').click()
    }
  ];

  let isOpen = false;
  let filtered = COMMANDS.slice();
  let selectedIdx = 0;
  let previousFocus = null;

  function renderList() {
    const q = input.value.trim().toLowerCase();
    filtered = q
      ? COMMANDS.filter((c) =>
          `${c.title} ${c.sub} ${c.keywords}`.toLowerCase().includes(q)
        )
      : COMMANDS.slice();
    if (selectedIdx >= filtered.length) selectedIdx = 0;

    if (filtered.length === 0) {
      listEl.innerHTML = '<div class="cmd-empty">No matching commands.</div>';
      return;
    }

    listEl.innerHTML = filtered
      .map(
        (cmd, idx) =>
          `<button type="button" class="cmd-item${idx === selectedIdx ? ' is-selected' : ''}" role="option" aria-selected="${idx === selectedIdx ? 'true' : 'false'}" data-cmd-idx="${idx}">` +
            `<span class="cmd-item-left">` +
              `<span class="icon-well" aria-hidden="true">${cmd.icon}</span>` +
              `<span class="cmd-item-text">` +
                `<span class="cmd-item-title">${escapeHtml(cmd.title)}</span>` +
                `<span class="cmd-item-sub">${escapeHtml(cmd.sub)}</span>` +
              `</span>` +
            `</span>` +
            `<span class="cmd-kbd">${escapeHtml(cmd.kbd)}</span>` +
          `</button>`
      )
      .join('');

    listEl.querySelectorAll('.cmd-item').forEach((item) => {
      const idx = Number(item.dataset.cmdIdx);
      item.addEventListener('pointerenter', (e) => {
        if (e.pointerType !== 'touch') {
          selectedIdx = idx;
          updateSelection();
        }
      });
      item.addEventListener('click', () => runIndex(idx));
    });
  }

  function updateSelection() {
    const items = listEl.querySelectorAll('.cmd-item');
    items.forEach((el, i) => {
      const sel = i === selectedIdx;
      el.classList.toggle('is-selected', sel);
      el.setAttribute('aria-selected', sel ? 'true' : 'false');
      if (sel) el.scrollIntoView({ block: 'nearest' });
    });
  }

  function runIndex(idx) {
    const cmd = filtered[idx];
    if (!cmd) return;
    closePalette(false);
    cmd.run();
  }

  function openPalette() {
    if (isOpen) return;
    isOpen = true;
    previousFocus = document.activeElement;
    input.value = '';
    selectedIdx = 0;
    renderList();
    overlay.classList.add('is-open');
    overlay.setAttribute('aria-hidden', 'false');
    requestAnimationFrame(() => input.focus());
  }

  function closePalette(restoreFocus = true) {
    if (!isOpen) return;
    isOpen = false;
    overlay.classList.remove('is-open');
    overlay.setAttribute('aria-hidden', 'true');
    if (restoreFocus && previousFocus && typeof previousFocus.focus === 'function') {
      previousFocus.focus();
    }
  }

  if (triggerBtn) {
    triggerBtn.addEventListener('click', () => {
      if (isOpen) closePalette();
      else openPalette();
    });
  }

  const closeBtn = $('btn-cmd-close');
  if (closeBtn) {
    closeBtn.addEventListener('click', () => closePalette());
  }

  overlay.addEventListener('click', (e) => {
    if (e.target === overlay) closePalette();
  });

  input.addEventListener('input', () => {
    selectedIdx = 0;
    renderList();
  });

  input.addEventListener('keydown', (e) => {
    if (e.key === 'ArrowDown') {
      e.preventDefault();
      if (filtered.length > 0) {
        selectedIdx = (selectedIdx + 1) % filtered.length;
        updateSelection();
      }
    } else if (e.key === 'ArrowUp') {
      e.preventDefault();
      if (filtered.length > 0) {
        selectedIdx = (selectedIdx - 1 + filtered.length) % filtered.length;
        updateSelection();
      }
    } else if (e.key === 'Enter') {
      e.preventDefault();
      runIndex(selectedIdx);
    } else if (e.key === 'Escape') {
      e.preventDefault();
      closePalette();
    }
  });

  document.addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'k') {
      e.preventDefault();
      if (isOpen) closePalette();
      else openPalette();
      return;
    }
    if (e.key === 'Escape' && isOpen) {
      e.preventDefault();
      closePalette();
      return;
    }
    if (e.key === '/' && !isOpen && !e.metaKey && !e.ctrlKey && !e.altKey) {
      const tag = document.activeElement && document.activeElement.tagName;
      const editable =
        tag === 'INPUT' ||
        tag === 'TEXTAREA' ||
        (document.activeElement && document.activeElement.isContentEditable);
      if (!editable) {
        e.preventDefault();
        openPalette();
      }
    }
  });
}

/* ONLINE_SHARE_START */
// ---------------------------------------------------------------------------
// 4. First-Class /s/:id#k=... Encrypted Link Receive & Opt-In Share Flow
//    - Strictly same-origin (/api/v1/blobs & /api/v1/account/status), zero network on page load
//    - Live brave.new+ Pro link controls (100 MiB, 24h/7d/30d/1y/10y, 1/5/25 reads)
//    - Human-click-gated receive card prevents link-preview bots burning reads
//    - Stripped completely by build_offline.mjs inside brave-new-offline.html
// ---------------------------------------------------------------------------

const SHARE_MAGIC = 'PIVAULT1';
const SHARE_MIN_BYTES = 19676;
const SHARE_FREE_MAX_BYTES = 5 * 1024 * 1024;
const SHARE_PRO_DEFAULT_MAX_BYTES = 100 * 1024 * 1024;
const SHARE_SEED_BYTES = 32;
const SHARE_SEED_B64URL_LEN = 43;
const SHARE_PATH_RE = /^\/s\/([A-Za-z0-9_-]{16,64})\/?$/;
const PLUS_LOCAL_TOKEN_KEY = 'brave-new-plus-token';
const PLUS_SESSION_TOKEN_KEY = 'brave-new-plus-session-token';
const PLUS_TOKEN_RE = /^bn_pro_[A-Za-z0-9_-]{24,128}$/;

const SHARE_TTL_LABELS = Object.freeze({
  86400: '24h',
  604800: '7d',
  2592000: '30d',
  31536000: '1y',
  315360000: '10y'
});

function isOnlineHttpRuntime() {
  return (
    globalThis.__BRAVE_NEW_OFFLINE__ !== true &&
    typeof window !== 'undefined' &&
    (window.location.protocol === 'http:' || window.location.protocol === 'https:')
  );
}

function safeReadStorage(storage, key) {
  try {
    return storage ? storage.getItem(key) : null;
  } catch {
    return null;
  }
}

function safeWriteStorage(storage, key, value) {
  try {
    if (storage) storage.setItem(key, value);
  } catch {
    // Ignore restricted storage contexts
  }
}

function safeDeleteStorage(storage, key) {
  try {
    if (storage) storage.removeItem(key);
  } catch {
    // Ignore restricted storage contexts
  }
}

function base64UrlEncode(bytes) {
  const src = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  const parts = [];
  for (let i = 0; i < src.length; i += 8192) {
    const end = Math.min(src.length, i + 8192);
    let chunk = '';
    for (let j = i; j < end; j++) chunk += String.fromCharCode(src[j]);
    parts.push(chunk);
  }
  return btoa(parts.join('')).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

function base64UrlDecode(str) {
  if (typeof str !== 'string' || !/^[A-Za-z0-9_-]+$/.test(str)) {
    throw new Error('Invalid base64url key fragment');
  }
  const pad = (4 - (str.length % 4)) % 4;
  const b64 = str.replace(/-/g, '+').replace(/_/g, '/') + '='.repeat(pad);
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

function assertPivaultContainer(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.byteLength < SHARE_MIN_BYTES) {
    throw new Error('Payload is not a valid sealed .pivault container');
  }
  for (let i = 0; i < SHARE_MAGIC.length; i++) {
    if (bytes[i] !== SHARE_MAGIC.charCodeAt(i)) {
      throw new Error('Missing PIVAULT1 header magic');
    }
  }
}

function shareUploadButtonIdleLabel() {
  if (state.proAccount && state.proToken) {
    const ttlLabel = SHARE_TTL_LABELS[state.proTtlSeconds] || '24h';
    return `Generate ${ttlLabel} link`;
  }
  return 'Generate 24h link';
}

function renderShareProState() {
  const isPro = Boolean(state.proAccount && state.proAccount.active === true && state.proToken);
  const activeHead = $('share-pro-active');
  const badgeText = $('share-pro-badge-text');
  const proControls = $('share-pro-controls');
  const freeControls = $('share-free-controls');
  const freeFooter = $('share-free-footer');
  const tokenBox = $('share-pro-token-box');
  const uploadBtn = $('btn-share-upload');

  if (activeHead) activeHead.classList.toggle('hidden', !isPro);
  if (proControls) proControls.classList.toggle('hidden', !isPro);
  if (freeControls) freeControls.classList.toggle('hidden', isPro);
  if (freeFooter) freeFooter.classList.toggle('hidden', isPro);
  if (isPro && tokenBox) tokenBox.classList.add('hidden');

  if (isPro && badgeText) {
    const capBytes = state.proAccount.maxBytes || SHARE_PRO_DEFAULT_MAX_BYTES;
    const capMiB = Math.round(capBytes / (1024 * 1024));
    const planTag = state.proAccount.tier === 'teams' ? 'brave.new Teams active' : 'brave.new+ active';
    badgeText.textContent = `${planTag} · up to ${capMiB} MiB`;
  }

  document.querySelectorAll('[data-share-ttl]').forEach((btn) => {
    const active = Number(btn.dataset.shareTtl) === state.proTtlSeconds;
    btn.classList.toggle('is-active', active);
    btn.setAttribute('aria-pressed', active ? 'true' : 'false');
  });
  document.querySelectorAll('[data-share-reads]').forEach((btn) => {
    const active = Number(btn.dataset.shareReads) === state.proMaxReads;
    btn.classList.toggle('is-active', active);
    btn.setAttribute('aria-pressed', active ? 'true' : 'false');
  });

  if (uploadBtn && !uploadBtn.disabled) {
    uploadBtn.textContent = shareUploadButtonIdleLabel();
  }
}

async function verifyShareProToken(rawToken, { persist = false, silent = false } = {}) {
  const token = String(rawToken || '').trim();
  const statusEl = $('share-link-status');
  const verifyBtn = $('btn-share-pro-verify');

  if (!PLUS_TOKEN_RE.test(token)) {
    state.proToken = '';
    state.proAccount = null;
    renderShareProState();
    if (!silent && statusEl) {
      setNotice(statusEl, 'err', 'Invalid token format (expected bn_pro_ followed by base64url characters).');
    }
    return false;
  }

  if (verifyBtn && !silent) {
    verifyBtn.disabled = true;
    verifyBtn.textContent = 'Verifying...';
  }

  try {
    const res = await fetch('/api/v1/account/status', {
      method: 'GET',
      headers: { Authorization: `Bearer ${token}` },
      cache: 'no-store',
      referrerPolicy: 'no-referrer'
    });

    let data = null;
    try {
      data = await res.json();
    } catch {
      data = null;
    }

    if (res.ok && data && data.active === true) {
      state.proToken = token;
      state.proAccount = data;
      if (persist) {
        safeWriteStorage(window.localStorage, PLUS_LOCAL_TOKEN_KEY, token);
      }
      renderShareProState();
      if (!silent && statusEl) {
        setNotice(statusEl, 'ok', 'brave.new+ token verified. Pro link limits (up to 100 MiB, 10y, 25 reads) are active.');
      }
      announce('brave.new+ access token verified for encrypted links.');
      return true;
    }

    state.proToken = '';
    state.proAccount = null;
    renderShareProState();
    if (!silent && statusEl) {
      if (res.status === 401) {
        setNotice(statusEl, 'err', 'Token is inactive, expired, or revoked. Falling back to free 5 MiB / 24h mode.');
      } else {
        setNotice(statusEl, 'err', `Could not verify brave.new+ token (HTTP ${res.status}).`);
      }
    }
    return false;
  } catch {
    state.proToken = '';
    state.proAccount = null;
    renderShareProState();
    if (!silent && statusEl) {
      setNotice(statusEl, 'err', 'Unable to reach /api/v1/account/status on this origin.');
    }
    return false;
  } finally {
    if (verifyBtn) {
      verifyBtn.disabled = false;
      verifyBtn.textContent = 'Verify';
    }
  }
}

function updateShareLinkButtonVisibility(allowed) {
  const btn = $('btn-create-share-link');
  if (!btn) return;
  const show = Boolean(allowed) && isOnlineHttpRuntime();
  btn.classList.toggle('hidden', !show);
}

function resetShareLinkPanel() {
  state.activeShareLink = null;
  const panel = $('share-link-panel');
  const setup = $('share-link-setup');
  const ready = $('share-link-ready');
  const status = $('share-link-status');
  const uploadBtn = $('btn-share-upload');
  const burnBtn = $('btn-burn-share-link');
  const nativeShareBtn = $('btn-share-native');
  if (panel) panel.classList.add('hidden');
  if (setup) setup.classList.remove('hidden');
  if (ready) ready.classList.add('hidden');
  if (status) status.classList.add('hidden');
  if (uploadBtn) {
    uploadBtn.disabled = false;
    uploadBtn.textContent = shareUploadButtonIdleLabel();
  }
  if (burnBtn) {
    burnBtn.disabled = false;
    burnBtn.classList.add('hidden');
  }
  if (nativeShareBtn) {
    nativeShareBtn.classList.add('hidden');
  }
}

function initShareLinks() {
  if (!isOnlineHttpRuntime()) {
    updateShareLinkButtonVisibility(false);
    return;
  }

  renderShareProState();

  // A. Opt-in Create encrypted link controls on Lock receipt
  const openBtn = $('btn-create-share-link');
  const cancelBtn = $('btn-share-cancel');
  const uploadBtn = $('btn-share-upload');
  const copyBtn = $('btn-copy-share-link');
  const nativeShareBtn = $('btn-share-native');
  const burnBtn = $('btn-burn-share-link');
  const proToggleBtn = $('btn-share-pro-toggle');
  const proTokenBox = $('share-pro-token-box');
  const proTokenInput = $('share-pro-token-input');
  const proVerifyBtn = $('btn-share-pro-verify');
  const proRememberChk = $('share-pro-remember');
  const proClearBtn = $('btn-share-pro-clear');
  const canNativeShare = typeof navigator !== 'undefined' && typeof navigator.share === 'function';

  document.querySelectorAll('[data-share-ttl]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const ttl = Number(btn.dataset.shareTtl);
      if (Number.isSafeInteger(ttl) && ttl >= 60) {
        state.proTtlSeconds = ttl;
        renderShareProState();
      }
    });
  });

  document.querySelectorAll('[data-share-reads]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const reads = Number(btn.dataset.shareReads);
      if (Number.isSafeInteger(reads) && reads >= 1) {
        state.proMaxReads = reads;
        renderShareProState();
      }
    });
  });

  if (proToggleBtn && proTokenBox) {
    proToggleBtn.addEventListener('click', () => {
      const show = proTokenBox.classList.contains('hidden');
      proTokenBox.classList.toggle('hidden', !show);
      if (show && proTokenInput) {
        const stored =
          safeReadStorage(window.localStorage, PLUS_LOCAL_TOKEN_KEY) ||
          safeReadStorage(window.sessionStorage, PLUS_SESSION_TOKEN_KEY) ||
          '';
        if (stored && !proTokenInput.value) proTokenInput.value = stored;
        requestAnimationFrame(() => proTokenInput.focus());
      }
    });
  }

  if (proVerifyBtn && proTokenInput) {
    const runVerify = () => {
      const persist = Boolean(proRememberChk && proRememberChk.checked);
      verifyShareProToken(proTokenInput.value, { persist, silent: false });
    };
    proVerifyBtn.addEventListener('click', runVerify);
    proTokenInput.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') {
        e.preventDefault();
        runVerify();
      }
    });
  }

  if (proClearBtn) {
    proClearBtn.addEventListener('click', () => {
      safeDeleteStorage(window.localStorage, PLUS_LOCAL_TOKEN_KEY);
      safeDeleteStorage(window.sessionStorage, PLUS_SESSION_TOKEN_KEY);
      state.proToken = '';
      state.proAccount = null;
      state.proCheckedStorage = true;
      if (proTokenInput) proTokenInput.value = '';
      renderShareProState();
      const statusEl = $('share-link-status');
      if (statusEl) {
        setNotice(statusEl, 'ok', 'Cleared brave.new+ token from this browser. Reverted to free 5 MiB / 24h links.');
      }
      announce('Cleared brave.new+ token from browser storage.');
    });
  }

  if (openBtn) {
    openBtn.addEventListener('click', () => {
      const panel = $('share-link-panel');
      if (!panel) return;
      const opening = panel.classList.contains('hidden');
      if (opening) {
        panel.classList.remove('hidden');
        if (!state.activeShareLink) {
          $('share-link-setup').classList.remove('hidden');
          $('share-link-ready').classList.add('hidden');
        }
        $('share-link-status').classList.add('hidden');
        // Detect any saved brave.new+ token ONLY after user opts into encrypted links
        if (!state.proAccount && !state.proCheckedStorage) {
          state.proCheckedStorage = true;
          const saved =
            safeReadStorage(window.localStorage, PLUS_LOCAL_TOKEN_KEY) ||
            safeReadStorage(window.sessionStorage, PLUS_SESSION_TOKEN_KEY);
          if (saved && PLUS_TOKEN_RE.test(saved.trim())) {
            verifyShareProToken(saved.trim(), { persist: false, silent: true });
          }
        }
        renderShareProState();
      } else {
        panel.classList.add('hidden');
      }
    });
  }

  if (cancelBtn) {
    cancelBtn.addEventListener('click', () => {
      const panel = $('share-link-panel');
      if (panel) panel.classList.add('hidden');
      const status = $('share-link-status');
      if (status) status.classList.add('hidden');
    });
  }

  if (uploadBtn) {
    uploadBtn.addEventListener('click', async () => {
      const statusEl = $('share-link-status');
      if (!state.lastPlaintextBytes) {
        setNotice(statusEl, 'err', 'Lock a local file or note first before creating an encrypted link.');
        return;
      }

      const isPro = Boolean(state.proAccount && state.proAccount.active === true && state.proToken);
      const maxLinkBytes = isPro
        ? (state.proAccount.maxBytes || SHARE_PRO_DEFAULT_MAX_BYTES)
        : SHARE_FREE_MAX_BYTES;
      const estimatedBytes = state.lastSealedBytes
        ? state.lastSealedBytes.byteLength
        : state.lastPlaintextBytes.byteLength + SHARE_MIN_BYTES;

      if (estimatedBytes > maxLinkBytes) {
        const capMiB = Math.round(maxLinkBytes / (1024 * 1024));
        const upgradeMsg = isPro
          ? `Encrypted payload (${formatBytes(estimatedBytes)}) exceeds the ${capMiB} MiB link limit. Download the local .pivault file above for unlimited size.`
          : `Encrypted payload (${formatBytes(estimatedBytes)}) exceeds the free ${capMiB} MiB link limit. Save the .pivault locally (unlimited) or unlock 100 MiB links on <a href="/plus">brave.new+</a>.`;
        setNotice(statusEl, 'err', upgradeMsg);
        return;
      }

      uploadBtn.disabled = true;
      uploadBtn.textContent = 'Sealing & uploading...';
      statusEl.classList.add('hidden');

      const seed = new Uint8Array(SHARE_SEED_BYTES);
      let secBytes = null;
      try {
        crypto.getRandomValues(seed);
        const kp = pivaultKeyGenFromSeed(seed);
        secBytes = kp.secFile;
        const sealed = await pivaultEncrypt(kp.pubFile, state.lastPlaintextBytes);
        // Scrub ephemeral secret key immediately before any network upload
        secBytes.fill(0);
        secBytes = null;

        const ct = sealed.sealedBytes instanceof Uint8Array
          ? sealed.sealedBytes
          : new Uint8Array(sealed.sealedBytes);
        assertPivaultContainer(ct);

        const maxDownloads = isPro
          ? state.proMaxReads
          : (Boolean($('share-burn-toggle') && $('share-burn-toggle').checked) ? 1 : 5);
        const ttl = isPro ? state.proTtlSeconds : 86400;

        const reqHeaders = {
          'Content-Type': 'application/octet-stream',
          'X-Vault-Max-Downloads': String(maxDownloads),
          'X-Max-Downloads': String(maxDownloads),
          'X-Vault-Ttl': String(ttl),
          'X-TTL-Seconds': String(ttl)
        };
        if (isPro) {
          reqHeaders.Authorization = `Bearer ${state.proToken}`;
        }

        let res;
        try {
          res = await fetch('/api/v1/blobs', {
            method: 'POST',
            headers: reqHeaders,
            body: ct,
            cache: 'no-store',
            referrerPolicy: 'no-referrer'
          });
        } catch {
          setNotice(
            statusEl,
            'err',
            'Network error while uploading ciphertext. Local file download above works 100% offline.'
          );
          return;
        }

        if (res.status === 404 || res.status === 405 || res.status === 501) {
          setNotice(
            statusEl,
            'err',
            'Encrypted links require the brave.new+ Worker runtime; local file download above works 100% offline.'
          );
          return;
        }

        let data = {};
        try {
          data = await res.json();
        } catch {
          data = {};
        }

        if (!res.ok) {
          setNotice(statusEl, 'err', escapeHtml(data.error || `Encrypted link upload failed (HTTP ${res.status}).`));
          return;
        }

        const keyFragment = base64UrlEncode(seed);
        const base = data.shareUrlBase || `${window.location.origin}/s/${encodeURIComponent(data.id)}`;
        const fullUrl = `${base}#k=${keyFragment}`;
        state.activeShareLink = {
          id: data.id,
          url: fullUrl,
          deleteToken: data.deleteToken || null,
          maxDownloads: data.maxDownloads ?? maxDownloads,
          ttlSeconds: ttl,
          expiresAt: data.expiresAt || null
        };

        const urlEl = $('share-link-url');
        const metaEl = $('share-link-meta');
        if (urlEl) {
          urlEl.textContent = fullUrl;
          urlEl.title = fullUrl;
        }
        if (metaEl) {
          const readsLabel = state.activeShareLink.maxDownloads === 1
            ? 'Burn after 1 read'
            : `Up to ${state.activeShareLink.maxDownloads} reads`;
          const ttlLabel = SHARE_TTL_LABELS[ttl] || `${Math.round(ttl / 3600)}h`;
          metaEl.textContent = `${readsLabel} · ${ttlLabel} expiry · ${formatBytes(ct.byteLength)}`;
        }
        $('share-link-setup').classList.add('hidden');
        $('share-link-ready').classList.remove('hidden');
        if (nativeShareBtn) nativeShareBtn.classList.toggle('hidden', !canNativeShare);
        if (burnBtn) burnBtn.classList.toggle('hidden', !state.activeShareLink.deleteToken);
        announce('Zero-knowledge encrypted link created. The decryption key stays in the URL fragment.');
      } catch (err) {
        setNotice(statusEl, 'err', `Could not create encrypted link: ${escapeHtml(err.message)}`);
      } finally {
        seed.fill(0);
        if (secBytes) secBytes.fill(0);
        uploadBtn.disabled = false;
        uploadBtn.textContent = shareUploadButtonIdleLabel();
      }
    });
  }

  if (copyBtn) {
    copyBtn.addEventListener('click', () => {
      if (state.activeShareLink && state.activeShareLink.url) {
        copyTextWithFeedback(state.activeShareLink.url, copyBtn, 'Copy link');
      }
    });
  }

  if (nativeShareBtn && canNativeShare) {
    nativeShareBtn.addEventListener('click', async () => {
      if (!state.activeShareLink || !state.activeShareLink.url) return;
      try {
        await navigator.share({
          title: 'brave.new encrypted link',
          url: state.activeShareLink.url
        });
        announce('Opened device share sheet for encrypted link.');
      } catch (err) {
        if (err && err.name === 'AbortError') return;
        const statusEl = $('share-link-status');
        if (statusEl) {
          setNotice(statusEl, 'err', 'Device share sheet was unavailable; use Copy link above.');
        }
      }
    });
  }

  if (burnBtn) {
    burnBtn.addEventListener('click', async () => {
      const link = state.activeShareLink;
      const statusEl = $('share-link-status');
      if (!link || !link.id || !link.deleteToken) return;
      burnBtn.disabled = true;
      try {
        const res = await fetch(`/api/v1/blobs/${encodeURIComponent(link.id)}`, {
          method: 'DELETE',
          headers: { 'X-Delete-Token': link.deleteToken },
          cache: 'no-store',
          referrerPolicy: 'no-referrer'
        });
        let data = {};
        try {
          data = await res.json();
        } catch {
          data = {};
        }
        if (!res.ok) {
          setNotice(statusEl, 'err', escapeHtml(data.error || `Could not burn link (HTTP ${res.status}).`));
          burnBtn.disabled = false;
          return;
        }
        state.activeShareLink = null;
        $('share-link-ready').classList.add('hidden');
        $('share-link-setup').classList.remove('hidden');
        setNotice(statusEl, 'ok', 'Encrypted link permanently burned on server.');
        announce('Encrypted link permanently burned on server.');
      } catch {
        setNotice(statusEl, 'err', 'Network error while burning link.');
        burnBtn.disabled = false;
      }
    });
  }

  // B. Human-click-gated /s/:id#k=... Receive Flow (ZERO network requests on page load!)
  const pathMatch = SHARE_PATH_RE.exec(window.location.pathname);
  if (!pathMatch) return;

  const blobId = pathMatch[1];
  const rawHash = window.location.hash.startsWith('#') ? window.location.hash.slice(1) : window.location.hash;
  const hashParams = new URLSearchParams(rawHash);
  const keyFragment = hashParams.get('k');

  let keyValid = false;
  if (keyFragment && keyFragment.length === SHARE_SEED_B64URL_LEN) {
    try {
      const checkSeed = base64UrlDecode(keyFragment);
      keyValid = checkSeed.byteLength === SHARE_SEED_BYTES;
      checkSeed.fill(0);
    } catch {
      keyValid = false;
    }
  }

  switchHeroMode('unlock');
  const dropStage = $('unlock-drop-stage');
  const recCard = $('share-receive-card');
  const recMeta = $('share-receive-meta');
  const recKeyStatus = $('share-receive-key-status');
  const fetchBtn = $('btn-share-fetch-unlock');
  const recCancelBtn = $('btn-share-receive-cancel');
  const errEl = $('unlock-error');

  if (dropStage) dropStage.classList.add('hidden');
  if (recCard) recCard.classList.remove('hidden');
  if (recMeta) recMeta.textContent = `Link ID ${blobId.slice(0, 12)}... · Zero requests sent yet`;

  if (!keyValid) {
    if (recKeyStatus) recKeyStatus.textContent = 'Missing or malformed #k= key';
    if (fetchBtn) fetchBtn.disabled = true;
    setNotice(
      errEl,
      'err',
      'This encrypted link is missing a valid 256-bit #k= decryption key in the URL fragment.'
    );
  } else {
    state.pendingReceiveShare = { id: blobId, keyFragment };
    if (fetchBtn) fetchBtn.disabled = false;
  }

  if (recCancelBtn) {
    recCancelBtn.addEventListener('click', () => {
      state.pendingReceiveShare = null;
      resetUnlockStage();
    });
  }

  if (fetchBtn) {
    fetchBtn.addEventListener('click', async () => {
      const pending = state.pendingReceiveShare;
      if (!pending) return;

      const prog = $('unlock-progress');
      const resStage = $('unlock-result');
      const preview = $('unlock-preview');

      errEl.classList.add('hidden');
      prog.classList.remove('hidden');
      prog.value = 18;
      fetchBtn.disabled = true;
      fetchBtn.textContent = 'Fetching & unlocking locally...';

      let seed = null;
      let secBytes = null;
      try {
        seed = base64UrlDecode(pending.keyFragment);
        if (seed.byteLength !== SHARE_SEED_BYTES) {
          throw new Error('Invalid #k= ephemeral seed length');
        }

        let res;
        try {
          res = await fetch(`/api/v1/blobs/${encodeURIComponent(pending.id)}`, {
            method: 'GET',
            cache: 'no-store',
            referrerPolicy: 'no-referrer'
          });
        } catch {
          prog.classList.add('hidden');
          fetchBtn.disabled = false;
          fetchBtn.textContent = 'Fetch & unlock locally';
          setNotice(
            errEl,
            'err',
            'Network error while fetching encrypted link. Your #k= key fragment was preserved so you can retry.'
          );
          return;
        }

        if (res.status === 410) {
          prog.classList.add('hidden');
          fetchBtn.disabled = true;
          fetchBtn.textContent = 'Link burned or expired';
          setNotice(errEl, 'err', 'This encrypted link has already been burned or expired.');
          return;
        }
        if (res.status === 404) {
          prog.classList.add('hidden');
          fetchBtn.disabled = false;
          fetchBtn.textContent = 'Fetch & unlock locally';
          setNotice(errEl, 'err', 'Encrypted link not found or expired.');
          return;
        }
        if (!res.ok) {
          prog.classList.add('hidden');
          fetchBtn.disabled = false;
          fetchBtn.textContent = 'Fetch & unlock locally';
          setNotice(errEl, 'err', `Could not fetch encrypted link (HTTP ${res.status}).`);
          return;
        }

        // Wipe #k= ONLY after res.ok succeeds so transient failures never destroy the key
        if (typeof window.history?.replaceState === 'function' && window.location.hash) {
          window.history.replaceState(null, '', window.location.pathname + window.location.search);
        }
        state.pendingReceiveShare = null;

        prog.value = 45;
        const ctBytes = new Uint8Array(await res.arrayBuffer());
        assertPivaultContainer(ctBytes);

        const t0 = performance.now();
        const derived = pivaultKeyGenFromSeed(seed);
        secBytes = derived.secFile;
        const dec = await pivaultDecrypt(secBytes, ctBytes, {
          onProgress: (frac) => { prog.value = 45 + Math.round(frac * 55); }
        });
        const dt = performance.now() - t0;

        const printable = isPrintableUtf8(dec.plaintext);
        const origName = `brave-new-${pending.id.slice(0, 8)}.${printable ? 'txt' : 'bin'}`;
        state.unlockRestoredBytes = dec.plaintext;
        state.unlockRestoredName = origName;

        const isTarBundle = renderUnlockBundle(dec.plaintext, origName, true);
        const displayName = state.unlockRestoredName || origName;

        const remHeader = res.headers.get('X-Vault-Downloads-Remaining');
        let remNote = '';
        if (remHeader !== null && remHeader !== '') {
          const remNum = Number(remHeader);
          if (Number.isFinite(remNum)) {
            remNote = remNum <= 0 ? ' · Burned on server' : ` · ${remNum} read(s) remaining`;
          }
        }

        $('unlock-result-headline').textContent = `Verified in ${dt.toFixed(1)} ms`;
        const uSize = $('unlock-result-size');
        if (uSize) uSize.textContent = formatBytes(dec.plaintextBytes);
        const bundleMeta = isTarBundle && state.unlockBundleFiles
          ? ` · ${state.unlockBundleFiles.length} files unpacked`
          : '';
        $('unlock-result-meta').textContent = `${displayName}${bundleMeta} · AEAD tag authentic${remNote}`;

        if (!isTarBundle && printable) {
          const sample = dec.plaintext.subarray(0, Math.min(dec.plaintext.length, 1400));
          preview.textContent = new TextDecoder('utf-8', { fatal: false }).decode(sample);
          preview.classList.remove('hidden');
        } else {
          preview.classList.add('hidden');
        }

        prog.classList.add('hidden');
        if (recCard) recCard.classList.add('hidden');
        resStage.classList.remove('hidden');
        resStage.classList.remove('is-engaging');
        void resStage.offsetWidth;
        resStage.classList.add('is-engaging');
        announce(`Encrypted link verified and unlocked locally in ${dt.toFixed(1)} milliseconds.`);
      } catch (err) {
        prog.classList.add('hidden');
        fetchBtn.disabled = !state.pendingReceiveShare;
        fetchBtn.textContent = state.pendingReceiveShare ? 'Fetch & unlock locally' : 'Link consumed';
        setNotice(errEl, 'err', `Unlock failed: ${escapeHtml(err.message)}`);
      } finally {
        if (seed) seed.fill(0);
        if (secBytes) secBytes.fill(0);
      }
    });
  }
}
/* ONLINE_SHARE_END */

// ---------------------------------------------------------------------------
// Boot
// ---------------------------------------------------------------------------

function boot() {
  initThemeToggle();
  initAperture();
  initKeysSection();
  initVisualizers();
  initReferenceDrawers();
  initBezelSheen();
  initTriptychCapsules();
  initCommandPalette();
  initShareLinks();
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', boot);
} else {
  boot();
}
