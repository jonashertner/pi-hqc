/**
 * brave.new+ Zero-Knowledge Billing & Subscriber Controller
 *
 * Security invariants:
 *   - Generates 256-bit CSPRNG bearer tokens (`bn_pro_<43 base64url chars>`) strictly
 *     in the browser using `crypto.getRandomValues(new Uint8Array(32))`.
 *   - Computes `tokenHash = SHA-256(token)` (64 lowercase hex chars) locally and sends
 *     ONLY `{ plan, seats, tokenHash }` to `POST /api/v1/checkout/session` (never the raw token).
 *   - Zero external dependencies, zero third-party network calls, strict CSP compatible.
 *   - Browser storage for bearer tokens is strictly opt-in and can be cleared in 1 click.
 */

const THEME_STORAGE_KEY = 'brave-new-theme';
const SESSION_TOKEN_KEY = 'brave-new-plus-session-token';
const LOCAL_TOKEN_KEY = 'brave-new-plus-token';

const MIN_TEAMS_SEATS = 2;
const MAX_TEAMS_SEATS = 100;
const TEAMS_UNIT_USD = 29;
const PERSONAL_MONTHLY_USD = 9;
const PERSONAL_YEARLY_USD = 90;

const LOWER_HEX64_RE = /^[0-9a-f]{64}$/;
const TOKEN_FORMAT_RE = /^bn_pro_[A-Za-z0-9_-]{24,128}$/;

// ---------------------------------------------------------------------------
// Exported Pure Helpers (Directly Unit-Tested in test/plus.test.mjs)
// ---------------------------------------------------------------------------

export function base64UrlEncode(bytes) {
  const src = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  let bin = '';
  for (let i = 0; i < src.length; i++) {
    bin += String.fromCharCode(src[i]);
  }
  return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

export function generateAccessToken() {
  const randomBytes = new Uint8Array(32);
  crypto.getRandomValues(randomBytes);
  return `bn_pro_${base64UrlEncode(randomBytes)}`;
}

export async function sha256Hex(text) {
  const encoded = new TextEncoder().encode(String(text));
  const digest = await crypto.subtle.digest('SHA-256', encoded);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, '0')).join('');
}

export function clampSeats(value) {
  const parsed = Number.parseInt(String(value), 10);
  if (!Number.isFinite(parsed)) return MIN_TEAMS_SEATS;
  return Math.max(MIN_TEAMS_SEATS, Math.min(MAX_TEAMS_SEATS, parsed));
}

export function calculatePlanTotal(plan, seats = 1) {
  if (plan === 'plus_monthly') {
    return { amountUsd: PERSONAL_MONTHLY_USD, period: 'month', seats: 1 };
  }
  if (plan === 'plus_yearly') {
    return { amountUsd: PERSONAL_YEARLY_USD, period: 'year', seats: 1 };
  }
  if (plan === 'teams_monthly') {
    const safeSeats = clampSeats(seats);
    return { amountUsd: safeSeats * TEAMS_UNIT_USD, period: 'month', seats: safeSeats };
  }
  throw new Error(`Unknown plan: ${plan}`);
}

export function buildCheckoutPayload(plan, seats, tokenHash) {
  if (typeof tokenHash !== 'string' || !LOWER_HEX64_RE.test(tokenHash) || tokenHash.startsWith('bn_pro_')) {
    throw new Error('Zero-knowledge invariant violated: tokenHash must be 64 lowercase hex SHA-256 chars');
  }
  const normalizedSeats = plan === 'teams_monthly' ? clampSeats(seats) : 1;
  return {
    plan,
    seats: normalizedSeats,
    tokenHash,
  };
}

export function formatPlanLabel(plan, seats = 1) {
  if (plan === 'plus_monthly') return 'brave.new+ Personal ($9 / month)';
  if (plan === 'plus_yearly') return 'brave.new+ Personal ($90 / year)';
  if (plan === 'teams_monthly') {
    const safeSeats = clampSeats(seats);
    return `brave.new Teams (${safeSeats} seats, $${(safeSeats * TEAMS_UNIT_USD).toLocaleString()} / month)`;
  }
  return String(plan);
}

export function formatBytes(bytes) {
  if (!Number.isFinite(bytes) || bytes < 0) return '0 B';
  if (bytes < 1024) return `${bytes} B`;
  if (bytes < 1024 * 1024) return `${(bytes / 1024).toFixed(1)} KiB`;
  return `${(bytes / (1024 * 1024)).toFixed(0)} MiB`;
}

export function formatDuration(seconds) {
  if (!Number.isFinite(seconds) || seconds <= 0) return '0s';
  if (seconds >= 31536000) {
    const years = Math.round(seconds / 31536000);
    return `${years} ${years === 1 ? 'year' : 'years'}`;
  }
  if (seconds >= 86400) {
    const days = Math.round(seconds / 86400);
    return `${days} ${days === 1 ? 'day' : 'days'}`;
  }
  if (seconds >= 3600) {
    const hours = Math.round(seconds / 3600);
    return `${hours} ${hours === 1 ? 'hour' : 'hours'}`;
  }
  return `${Math.round(seconds)} seconds`;
}

// ---------------------------------------------------------------------------
// DOM Application Controller (Browser Only)
// ---------------------------------------------------------------------------

function $(id) {
  return document.getElementById(id);
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function announce(text) {
  const live = $('sr-live');
  if (!live) return;
  live.textContent = '';
  requestAnimationFrame(() => {
    live.textContent = text;
  });
}

function safeStorageGet(storage, key) {
  try {
    return storage.getItem(key);
  } catch {
    return null;
  }
}

function safeStorageSet(storage, key, val) {
  try {
    storage.setItem(key, val);
    return true;
  } catch {
    return false;
  }
}

function safeStorageRemove(storage, key) {
  try {
    storage.removeItem(key);
  } catch {
    // Ignore storage access restrictions
  }
}

function setNotice(el, kind, message) {
  if (!el) return;
  el.classList.remove('hidden', 'notice-ok', 'notice-err');
  if (kind === 'ok') el.classList.add('notice-ok');
  if (kind === 'err') el.classList.add('notice-err');
  el.setAttribute('role', kind === 'err' ? 'alert' : 'status');
  el.setAttribute('aria-live', kind === 'err' ? 'assertive' : 'polite');
  el.textContent = message;
}

function clearNotice(el) {
  if (!el) return;
  el.classList.add('hidden');
  el.classList.remove('notice-ok', 'notice-err');
  el.textContent = '';
}

async function copyTextWithFeedback(text, btn, restLabel) {
  let ok = false;
  try {
    if (navigator.clipboard && typeof navigator.clipboard.writeText === 'function') {
      await navigator.clipboard.writeText(text);
      ok = true;
    }
  } catch {
    ok = false;
  }
  if (!ok) {
    try {
      const ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.className = 'sr-only';
      document.body.appendChild(ta);
      ta.select();
      ok = document.execCommand('copy');
      document.body.removeChild(ta);
    } catch {
      ok = false;
    }
  }
  if (btn) {
    btn.classList.add('is-copied');
    btn.textContent = ok ? 'Copied' : 'Select & copy above';
    setTimeout(() => {
      btn.classList.remove('is-copied');
      btn.textContent = restLabel;
    }, 1800);
  }
  announce(ok ? 'Private access token copied to clipboard.' : 'Select and copy the token manually.');
}

function downloadTokenTxt(token, tokenHash, planLabel, filename = 'brave-new-plus-token.txt') {
  const ts = new Date().toISOString();
  const body = [
    'brave.new+ Private Access Token (Zero-Knowledge Bearer Key)',
    '===========================================================',
    '',
    `Created (UTC):  ${ts}`,
    `Plan:           ${planLabel}`,
    `Access Token:   ${token}`,
    `SHA-256 Hash:   ${tokenHash}`,
    '',
    'IMPORTANT:',
    '- Store this token in your password manager or offline safe.',
    '- brave.new stores ONLY the SHA-256 hash above and cannot recover lost tokens.',
    '- Use this token at https://brave.new/plus to verify status, open Stripe Billing Portal,',
    '  or rotate your token, and pass it as `Authorization: Bearer <token>` in CLI / MCP tools.',
    '',
  ].join('\n');

  const blob = new Blob([body], { type: 'text/plain;charset=utf-8' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  document.body.removeChild(a);
  setTimeout(() => URL.revokeObjectURL(url), 1000);
  announce(`Downloaded ${filename}.`);
}

function printTokenSheet(token, tokenHash, planLabel) {
  const sheet = $('print-token-sheet');
  if (!sheet) return;
  const ts = new Date().toISOString();
  sheet.innerHTML =
    `<div class="print-sheet">` +
      `<div class="print-head">` +
        `<span class="print-brand">brave.new+</span>` +
        `<span class="print-tag">Zero-Knowledge Private Access Token</span>` +
      `</div>` +
      `<div class="print-meta-grid">` +
        `<div><div class="print-meta-label">Created (UTC)</div><div class="print-meta-val">${escapeHtml(ts)}</div></div>` +
        `<div><div class="print-meta-label">Selected Plan</div><div class="print-meta-val">${escapeHtml(planLabel)}</div></div>` +
        `<div><div class="print-meta-label">Server-Stored Hash (SHA-256)</div><div class="print-meta-val">${escapeHtml(tokenHash)}</div></div>` +
        `<div><div class="print-meta-label">Verification Endpoint</div><div class="print-meta-val">https://brave.new/plus</div></div>` +
      `</div>` +
      `<p class="print-note"><strong>Archival Notice:</strong> Keep this sheet offline in a physical safe. ` +
      `brave.new stores strictly the SHA-256 hash above and cannot recover a lost bearer token. ` +
      `Active tokens may be rotated at https://brave.new/plus; subscriptions can always be managed via Stripe Billing Portal.</p>` +
      `<div class="plus-token-print-box">${escapeHtml(token)}</div>` +
      `<div class="print-foot">` +
        `<span>Zero accounts &middot; Zero passwords &middot; Client-pre-hashed SHA-256 billing</span>` +
        `<span>brave.new+ &middot; Brave New Foundation (in formation)</span>` +
      `</div>` +
    `</div>`;
  announce('Prepared archival token sheet for printing.');
  if (typeof window !== 'undefined' && typeof window.print === 'function') {
    window.print();
  }
}

function isSafeRedirectUrl(url) {
  if (typeof url !== 'string' || !url) return false;
  try {
    const parsed = new URL(url);
    return parsed.protocol === 'https:';
  } catch {
    return false;
  }
}

function initThemeToggle() {
  const toggle = $('theme-toggle');
  if (!toggle) return;

  function applyTheme(mode, persist) {
    const resolved = mode === 'night' ? 'night' : 'day';
    if (resolved === 'night') {
      document.documentElement.dataset.theme = 'night';
      toggle.dataset.theme = 'night';
    } else {
      delete document.documentElement.dataset.theme;
      toggle.dataset.theme = 'day';
    }
    if (persist) {
      safeStorageSet(window.localStorage, THEME_STORAGE_KEY, resolved);
    }
  }

  const saved = safeStorageGet(window.localStorage, THEME_STORAGE_KEY);
  applyTheme(saved === 'night' ? 'night' : 'day', false);

  toggle.addEventListener('click', () => {
    const next = toggle.dataset.theme === 'night' ? 'day' : 'night';
    applyTheme(next, true);
    announce(`Switched to ${next} appearance.`);
  });

  window.addEventListener('storage', (ev) => {
    if (ev.key === THEME_STORAGE_KEY) {
      applyTheme(ev.newValue === 'night' ? 'night' : 'day', false);
    }
  });
}

function initBezelSheen() {
  if (
    typeof window === 'undefined' ||
    !window.matchMedia ||
    window.matchMedia('(prefers-reduced-motion: reduce)').matches ||
    !window.matchMedia('(hover: hover) and (pointer: fine)').matches
  ) {
    return;
  }
  document.querySelectorAll('.bezel-tray').forEach((tray) => {
    tray.addEventListener('pointermove', (ev) => {
      const rect = tray.getBoundingClientRect();
      tray.style.setProperty('--mx', `${(ev.clientX - rect.left).toFixed(1)}px`);
      tray.style.setProperty('--my', `${(ev.clientY - rect.top).toFixed(1)}px`);
      tray.classList.add('has-sheen');
    });
    tray.addEventListener('pointerleave', () => {
      tray.classList.remove('has-sheen');
    });
  });
}

function initPlusApp() {
  initThemeToggle();
  initBezelSheen();

  const state = {
    personalInterval: 'monthly',
    teamsSeats: MIN_TEAMS_SEATS,
    selectedPlan: null,
    selectedSeats: 1,
    pendingToken: '',
    pendingTokenHash: '',
    verifiedToken: '',
    rotateToken: '',
    rotateTokenHash: '',
  };

  // --- Personal Monthly / Yearly Toggle ---
  const billingSwitch = $('personal-billing-switch');
  const priceFigure = $('personal-price-figure');
  const priceUnit = $('personal-price-unit');
  const priceSub = $('personal-price-sub');
  const savingsBadge = $('personal-savings-badge');

  function updatePersonalInterval(interval) {
    state.personalInterval = interval === 'yearly' ? 'yearly' : 'monthly';
    if (billingSwitch) billingSwitch.dataset.active = state.personalInterval;
    document.querySelectorAll('[data-interval]').forEach((btn) => {
      const active = btn.dataset.interval === state.personalInterval;
      btn.classList.toggle('is-active', active);
      btn.setAttribute('aria-selected', active ? 'true' : 'false');
    });
    if (state.personalInterval === 'yearly') {
      if (priceFigure) priceFigure.textContent = '$90';
      if (priceUnit) priceUnit.textContent = '/ year';
      if (priceSub) priceSub.textContent = '$7.50 / month equivalent (2 months free). Cancel anytime.';
      if (savingsBadge) savingsBadge.textContent = 'Save 2 months';
    } else {
      if (priceFigure) priceFigure.textContent = '$9';
      if (priceUnit) priceUnit.textContent = '/ month';
      if (priceSub) priceSub.textContent = 'Or $90 / year (2 months free). Cancel anytime.';
      if (savingsBadge) savingsBadge.textContent = 'Zero accounts';
    }
    if (state.selectedPlan === 'plus_monthly' || state.selectedPlan === 'plus_yearly') {
      state.selectedPlan = state.personalInterval === 'yearly' ? 'plus_yearly' : 'plus_monthly';
      renderCheckoutSummary();
    }
  }

  document.querySelectorAll('[data-interval]').forEach((btn) => {
    btn.addEventListener('click', () => updatePersonalInterval(btn.dataset.interval));
  });

  // --- Teams Seat Stepper (2..100) ---
  const seatsInput = $('teams-seats-input');
  const btnSeatsDec = $('btn-seats-dec');
  const btnSeatsInc = $('btn-seats-inc');
  const teamsTotalLine = $('teams-total-line');

  function updateTeamsSeats(nextVal) {
    state.teamsSeats = clampSeats(nextVal);
    if (seatsInput) seatsInput.value = String(state.teamsSeats);
    if (btnSeatsDec) btnSeatsDec.disabled = state.teamsSeats <= MIN_TEAMS_SEATS;
    if (btnSeatsInc) btnSeatsInc.disabled = state.teamsSeats >= MAX_TEAMS_SEATS;
    const total = state.teamsSeats * TEAMS_UNIT_USD;
    if (teamsTotalLine) {
      teamsTotalLine.textContent = `Total: $${total.toLocaleString()} / month for ${state.teamsSeats} seats`;
    }
    if (state.selectedPlan === 'teams_monthly') {
      state.selectedSeats = state.teamsSeats;
      renderCheckoutSummary();
    }
  }

  if (btnSeatsDec) btnSeatsDec.addEventListener('click', () => updateTeamsSeats(state.teamsSeats - 1));
  if (btnSeatsInc) btnSeatsInc.addEventListener('click', () => updateTeamsSeats(state.teamsSeats + 1));
  if (seatsInput) {
    seatsInput.addEventListener('change', () => updateTeamsSeats(seatsInput.value));
    seatsInput.addEventListener('blur', () => updateTeamsSeats(seatsInput.value));
  }
  updateTeamsSeats(MIN_TEAMS_SEATS);

  // --- Step 1: Client-Pre-Hashed Checkout Stage ---
  const checkoutStage = $('checkout-stage');
  const checkoutPlanBadge = $('checkout-plan-badge');
  const checkoutSummaryVal = $('checkout-summary-val');
  const generatedTokenVal = $('generated-token-val');
  const generatedHashVal = $('generated-hash-val');
  const chkSessionRemember = $('chk-session-remember');
  const chkSavedToken = $('chk-saved-token');
  const btnOpenStripe = $('btn-open-stripe');
  const checkoutNotice = $('checkout-notice');

  function renderCheckoutSummary() {
    if (!state.selectedPlan) return;
    const label = formatPlanLabel(state.selectedPlan, state.selectedSeats);
    if (checkoutPlanBadge) checkoutPlanBadge.textContent = label;
    if (checkoutSummaryVal) checkoutSummaryVal.textContent = label;
  }

  async function refreshCheckoutToken() {
    state.pendingToken = generateAccessToken();
    state.pendingTokenHash = await sha256Hex(state.pendingToken);
    if (generatedTokenVal) generatedTokenVal.textContent = state.pendingToken;
    if (generatedHashVal) generatedHashVal.textContent = state.pendingTokenHash;
    if (chkSavedToken) chkSavedToken.checked = false;
    if (btnOpenStripe) btnOpenStripe.disabled = true;
    clearNotice(checkoutNotice);
  }

  async function openCheckoutStage(plan, seats) {
    state.selectedPlan = plan;
    state.selectedSeats = plan === 'teams_monthly' ? clampSeats(seats) : 1;
    renderCheckoutSummary();
    if (!state.pendingToken) {
      await refreshCheckoutToken();
    } else {
      if (chkSavedToken) chkSavedToken.checked = false;
      if (btnOpenStripe) btnOpenStripe.disabled = true;
      clearNotice(checkoutNotice);
    }
    if (checkoutStage) {
      checkoutStage.classList.remove('hidden');
      checkoutStage.scrollIntoView({ behavior: 'smooth', block: 'start' });
    }
    announce(`Prepared Step 1 token generation for ${formatPlanLabel(state.selectedPlan, state.selectedSeats)}.`);
  }

  const btnSelectPersonal = $('btn-select-personal');
  if (btnSelectPersonal) {
    btnSelectPersonal.addEventListener('click', () => {
      const plan = state.personalInterval === 'yearly' ? 'plus_yearly' : 'plus_monthly';
      openCheckoutStage(plan, 1);
    });
  }

  const btnSelectTeams = $('btn-select-teams');
  if (btnSelectTeams) {
    btnSelectTeams.addEventListener('click', () => {
      openCheckoutStage('teams_monthly', state.teamsSeats);
    });
  }

  const btnRegenToken = $('btn-regen-token');
  if (btnRegenToken) {
    btnRegenToken.addEventListener('click', async () => {
      await refreshCheckoutToken();
      announce('Generated a fresh 256-bit private access token locally.');
    });
  }

  const btnCopyToken = $('btn-copy-token');
  if (btnCopyToken) {
    btnCopyToken.addEventListener('click', () => {
      if (state.pendingToken) copyTextWithFeedback(state.pendingToken, btnCopyToken, 'Copy token');
    });
  }

  const btnDownloadToken = $('btn-download-token');
  if (btnDownloadToken) {
    btnDownloadToken.addEventListener('click', () => {
      if (!state.pendingToken) return;
      downloadTokenTxt(
        state.pendingToken,
        state.pendingTokenHash,
        formatPlanLabel(state.selectedPlan || 'plus_monthly', state.selectedSeats)
      );
    });
  }

  const btnPrintToken = $('btn-print-token');
  if (btnPrintToken) {
    btnPrintToken.addEventListener('click', () => {
      if (!state.pendingToken) return;
      printTokenSheet(
        state.pendingToken,
        state.pendingTokenHash,
        formatPlanLabel(state.selectedPlan || 'plus_monthly', state.selectedSeats)
      );
    });
  }

  if (chkSavedToken) {
    chkSavedToken.addEventListener('change', () => {
      if (btnOpenStripe) btnOpenStripe.disabled = !chkSavedToken.checked;
    });
  }

  const btnCheckoutCancel = $('btn-checkout-cancel');
  if (btnCheckoutCancel) {
    btnCheckoutCancel.addEventListener('click', () => {
      if (checkoutStage) checkoutStage.classList.add('hidden');
      clearNotice(checkoutNotice);
    });
  }

  if (btnOpenStripe) {
    btnOpenStripe.addEventListener('click', async () => {
      if (!chkSavedToken || !chkSavedToken.checked || !state.selectedPlan || !state.pendingTokenHash) return;

      const payload = buildCheckoutPayload(state.selectedPlan, state.selectedSeats, state.pendingTokenHash);
      btnOpenStripe.disabled = true;
      btnOpenStripe.textContent = 'Opening Stripe Checkout...';
      clearNotice(checkoutNotice);

      if (window.location.protocol === 'file:') {
        btnOpenStripe.disabled = false;
        btnOpenStripe.textContent = 'Open Stripe Checkout';
        setNotice(
          checkoutNotice,
          'info',
          `Local file preview detected. Your browser computed tokenHash ${payload.tokenHash.slice(0, 16)}... locally (only the SHA-256 hash goes to Stripe; the bearer token is sent over TLS to brave.new later for upload/billing authorization). Deploy behind the brave.new Cloudflare Worker with Stripe secrets to launch live Stripe Checkout.`
        );
        return;
      }

      try {
        const res = await fetch('/api/v1/checkout/session', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify(payload),
          cache: 'no-store',
          referrerPolicy: 'no-referrer',
        });

        let data = null;
        try {
          data = await res.json();
        } catch {
          data = null;
        }

        if (res.ok && data && isSafeRedirectUrl(data.checkoutUrl)) {
          if (chkSessionRemember && chkSessionRemember.checked && state.pendingToken) {
            safeStorageSet(window.sessionStorage, SESSION_TOKEN_KEY, state.pendingToken);
          } else {
            safeStorageRemove(window.sessionStorage, SESSION_TOKEN_KEY);
          }
          window.location.assign(data.checkoutUrl);
          return;
        }

        if (res.status === 503 || res.status === 404 || res.status === 405 || res.status === 501) {
          setNotice(
            checkoutNotice,
            'info',
            `Local preview / Stripe not yet configured on this server (HTTP ${res.status}). Your browser sent strictly { plan: "${payload.plan}", seats: ${payload.seats}, tokenHash: "${payload.tokenHash.slice(0, 16)}..." } to checkout (the raw bearer token is never sent to Stripe). Configure STRIPE_SECRET_KEY and Price IDs on the Worker to enable live checkout.`
          );
        } else {
          const errMsg = data && typeof data.error === 'string' ? data.error : `Checkout session failed (HTTP ${res.status})`;
          setNotice(checkoutNotice, 'err', errMsg);
        }
      } catch {
        setNotice(
          checkoutNotice,
          'info',
          `Local static preview detected: /api/v1/checkout/session is unreachable on this origin. Only SHA-256 hash ${payload.tokenHash.slice(0, 16)}... was prepared for Stripe metadata.`
        );
      } finally {
        btnOpenStripe.disabled = !(chkSavedToken && chkSavedToken.checked);
        btnOpenStripe.textContent = 'Open Stripe Checkout';
      }
    });
  }

  // --- Existing Subscriber / Post-Checkout Panel ---
  const verifyInput = $('verify-token-input');
  const btnToggleVis = $('btn-toggle-token-vis');
  const chkLocalRemember = $('chk-local-remember');
  const btnVerify = $('btn-verify-token');
  const btnClearToken = $('btn-clear-token');
  const btnClearTokenActive = $('btn-clear-token-active');
  const verifyNotice = $('verify-notice');
  const statusPanel = $('account-status-panel');
  const statusTierBadge = $('status-tier-badge');
  const statusPlanVal = $('status-plan-val');
  const statusSeatsVal = $('status-seats-val');
  const statusBytesVal = $('status-bytes-val');
  const statusTtlVal = $('status-ttl-val');
  const statusDownloadsVal = $('status-downloads-val');
  const btnBillingPortal = $('btn-billing-portal');

  // Rotation panel elements
  const btnToggleRotate = $('btn-toggle-rotate');
  const rotatePanel = $('rotate-panel');
  const rotateTokenVal = $('rotate-token-val');
  const rotateHashVal = $('rotate-hash-val');
  const btnRegenRotate = $('btn-regen-rotate');
  const btnCopyRotate = $('btn-copy-rotate');
  const btnDownloadRotate = $('btn-download-rotate');
  const chkSavedRotate = $('chk-saved-rotate');
  const btnConfirmRotate = $('btn-confirm-rotate');
  const btnCancelRotate = $('btn-cancel-rotate');
  const rotateNotice = $('rotate-notice');

  if (btnToggleVis && verifyInput) {
    btnToggleVis.addEventListener('click', () => {
      const showing = verifyInput.type === 'text';
      verifyInput.type = showing ? 'password' : 'text';
      btnToggleVis.textContent = showing ? 'Show' : 'Hide';
      btnToggleVis.setAttribute('aria-pressed', showing ? 'false' : 'true');
    });
  }

  function clearStoredTokens(showMessage = true) {
    safeStorageRemove(window.sessionStorage, SESSION_TOKEN_KEY);
    safeStorageRemove(window.localStorage, LOCAL_TOKEN_KEY);
    state.verifiedToken = '';
    state.rotateToken = '';
    state.rotateTokenHash = '';
    if (verifyInput) {
      verifyInput.value = '';
      verifyInput.type = 'password';
    }
    if (btnToggleVis) {
      btnToggleVis.textContent = 'Show';
      btnToggleVis.setAttribute('aria-pressed', 'false');
    }
    if (chkLocalRemember) chkLocalRemember.checked = false;
    if (statusPanel) statusPanel.classList.add('hidden');
    if (rotatePanel) rotatePanel.classList.add('hidden');
    clearNotice(rotateNotice);
    if (showMessage) {
      setNotice(verifyNotice, 'ok', 'Cleared private token from browser memory, sessionStorage, and localStorage.');
      announce('Cleared private token from browser storage.');
    }
  }

  if (btnClearToken) btnClearToken.addEventListener('click', () => clearStoredTokens(true));
  if (btnClearTokenActive) btnClearTokenActive.addEventListener('click', () => clearStoredTokens(true));

  if (chkLocalRemember) {
    chkLocalRemember.addEventListener('change', () => {
      const val = verifyInput ? verifyInput.value.trim() : '';
      if (chkLocalRemember.checked && val) {
        safeStorageSet(window.localStorage, LOCAL_TOKEN_KEY, val);
      } else {
        safeStorageRemove(window.localStorage, LOCAL_TOKEN_KEY);
      }
    });
  }

  function renderAccountStatus(data) {
    if (!statusPanel) return;
    const isTeams = data.tier === 'teams' || data.plan === 'teams_monthly';
    if (statusTierBadge) statusTierBadge.textContent = isTeams ? 'brave.new Teams' : 'brave.new+ Personal';
    if (statusPlanVal) statusPlanVal.textContent = formatPlanLabel(data.plan || 'plus_monthly', data.seats || 1);
    if (statusSeatsVal) statusSeatsVal.textContent = `${data.seats || 1} ${(data.seats || 1) === 1 ? 'seat' : 'seats'}`;
    if (statusBytesVal) statusBytesVal.textContent = formatBytes(data.maxBytes || 104857600);
    if (statusTtlVal) statusTtlVal.textContent = formatDuration(data.maxTtlSeconds || 315360000);
    if (statusDownloadsVal) statusDownloadsVal.textContent = `${data.maxDownloads || 25} downloads / link`;
    if (btnBillingPortal) {
      btnBillingPortal.disabled = data.hasBillingPortal === false;
    }
    statusPanel.classList.remove('hidden');
  }

  async function verifyCurrentToken() {
    const token = verifyInput ? verifyInput.value.trim() : '';
    clearNotice(verifyNotice);

    if (!token) {
      setNotice(verifyNotice, 'err', 'Paste your private bn_pro_... token first.');
      return;
    }
    if (!TOKEN_FORMAT_RE.test(token)) {
      setNotice(verifyNotice, 'err', 'Token format looks invalid (expected bn_pro_ followed by base64url characters).');
      return;
    }

    if (chkLocalRemember && chkLocalRemember.checked) {
      safeStorageSet(window.localStorage, LOCAL_TOKEN_KEY, token);
    }

    if (btnVerify) {
      btnVerify.disabled = true;
      btnVerify.textContent = 'Verifying...';
    }

    try {
      const res = await fetch('/api/v1/account/status', {
        method: 'GET',
        headers: { Authorization: `Bearer ${token}` },
        cache: 'no-store',
        referrerPolicy: 'no-referrer',
      });

      let data = null;
      try {
        data = await res.json();
      } catch {
        data = null;
      }

      if (res.ok && data && data.active === true) {
        state.verifiedToken = token;
        renderAccountStatus(data);
        setNotice(verifyNotice, 'ok', 'Token verified. Your zero-knowledge vault entitlements are active.');
        announce('Subscription verified and active.');
      } else if (res.status === 401) {
        state.verifiedToken = '';
        if (statusPanel) statusPanel.classList.add('hidden');
        setNotice(
          verifyNotice,
          'err',
          'Token is inactive, revoked, or not yet provisioned. If you just completed Stripe Checkout, wait a few seconds for the webhook and click Verify token again.'
        );
      } else if (res.status === 404 || res.status === 405 || res.status === 501) {
        if (statusPanel) statusPanel.classList.add('hidden');
        setNotice(
          verifyNotice,
          'info',
          `Local static preview detected (HTTP ${res.status}): /api/v1/account/status requires the deployed brave.new Cloudflare Worker.`
        );
      } else {
        if (statusPanel) statusPanel.classList.add('hidden');
        setNotice(
          verifyNotice,
          'err',
          (data && typeof data.error === 'string' ? data.error : `Verification failed (HTTP ${res.status})`)
        );
      }
    } catch {
      if (statusPanel) statusPanel.classList.add('hidden');
      setNotice(
        verifyNotice,
        'info',
        'Local preview detected: /api/v1/account/status is not running on this static origin.'
      );
    } finally {
      if (btnVerify) {
        btnVerify.disabled = false;
        btnVerify.textContent = 'Verify token';
      }
    }
  }

  if (btnVerify) btnVerify.addEventListener('click', verifyCurrentToken);
  if (verifyInput) {
    verifyInput.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter') {
        ev.preventDefault();
        verifyCurrentToken();
      }
    });
  }

  // --- Billing Portal ---
  if (btnBillingPortal) {
    btnBillingPortal.addEventListener('click', async () => {
      if (!state.verifiedToken) return;
      btnBillingPortal.disabled = true;
      btnBillingPortal.textContent = 'Opening portal...';
      clearNotice(verifyNotice);

      try {
        const res = await fetch('/api/v1/billing/portal', {
          method: 'POST',
          headers: { Authorization: `Bearer ${state.verifiedToken}` },
          cache: 'no-store',
          referrerPolicy: 'no-referrer',
        });
        let data = null;
        try {
          data = await res.json();
        } catch {
          data = null;
        }
        if (res.ok && data && isSafeRedirectUrl(data.portalUrl)) {
          window.location.assign(data.portalUrl);
          return;
        }
        if (res.status === 503) {
          setNotice(verifyNotice, 'info', 'Stripe Billing Portal is not configured on this deployment yet (HTTP 503).');
        } else {
          setNotice(
            verifyNotice,
            'err',
            (data && typeof data.error === 'string' ? data.error : `Billing portal failed (HTTP ${res.status})`)
          );
        }
      } catch {
        setNotice(verifyNotice, 'err', 'Unable to reach /api/v1/billing/portal on this origin.');
      } finally {
        btnBillingPortal.disabled = false;
        btnBillingPortal.textContent = 'Open Billing Portal';
      }
    });
  }

  // --- Zero-Knowledge Token Rotation ---
  async function prepareRotationToken() {
    state.rotateToken = generateAccessToken();
    state.rotateTokenHash = await sha256Hex(state.rotateToken);
    if (rotateTokenVal) rotateTokenVal.textContent = state.rotateToken;
    if (rotateHashVal) rotateHashVal.textContent = state.rotateTokenHash;
    if (chkSavedRotate) chkSavedRotate.checked = false;
    if (btnConfirmRotate) btnConfirmRotate.disabled = true;
    clearNotice(rotateNotice);
  }

  if (btnToggleRotate) {
    btnToggleRotate.addEventListener('click', async () => {
      if (!rotatePanel) return;
      const opening = rotatePanel.classList.contains('hidden');
      if (opening) {
        await prepareRotationToken();
        rotatePanel.classList.remove('hidden');
      } else {
        rotatePanel.classList.add('hidden');
      }
    });
  }

  if (btnRegenRotate) btnRegenRotate.addEventListener('click', prepareRotationToken);
  if (btnCopyRotate) {
    btnCopyRotate.addEventListener('click', () => {
      if (state.rotateToken) copyTextWithFeedback(state.rotateToken, btnCopyRotate, 'Copy replacement');
    });
  }
  if (btnDownloadRotate) {
    btnDownloadRotate.addEventListener('click', () => {
      if (state.rotateToken) {
        downloadTokenTxt(state.rotateToken, state.rotateTokenHash, 'Rotated active subscription', 'brave-new-plus-token-rotated.txt');
      }
    });
  }
  if (chkSavedRotate) {
    chkSavedRotate.addEventListener('change', () => {
      if (btnConfirmRotate) btnConfirmRotate.disabled = !chkSavedRotate.checked;
    });
  }
  if (btnCancelRotate) {
    btnCancelRotate.addEventListener('click', () => {
      if (rotatePanel) rotatePanel.classList.add('hidden');
      clearNotice(rotateNotice);
    });
  }

  if (btnConfirmRotate) {
    btnConfirmRotate.addEventListener('click', async () => {
      if (!state.verifiedToken || !state.rotateTokenHash || !(chkSavedRotate && chkSavedRotate.checked)) return;
      btnConfirmRotate.disabled = true;
      btnConfirmRotate.textContent = 'Rotating...';
      clearNotice(rotateNotice);

      try {
        const res = await fetch('/api/v1/account/rotate', {
          method: 'POST',
          headers: {
            'Content-Type': 'application/json',
            Authorization: `Bearer ${state.verifiedToken}`,
          },
          body: JSON.stringify({ newTokenHash: state.rotateTokenHash }),
          cache: 'no-store',
          referrerPolicy: 'no-referrer',
        });
        let data = null;
        try {
          data = await res.json();
        } catch {
          data = null;
        }
        if (res.ok && data && data.rotated === true) {
          const replacement = state.rotateToken;
          state.verifiedToken = replacement;
          if (verifyInput) verifyInput.value = replacement;
          if (chkLocalRemember && chkLocalRemember.checked) {
            safeStorageSet(window.localStorage, LOCAL_TOKEN_KEY, replacement);
          }
          if (safeStorageGet(window.sessionStorage, SESSION_TOKEN_KEY)) {
            safeStorageSet(window.sessionStorage, SESSION_TOKEN_KEY, replacement);
          }
          if (rotatePanel) rotatePanel.classList.add('hidden');
          setNotice(verifyNotice, 'ok', 'Token rotated successfully. Your previous token has been revoked.');
          announce('Access token rotated and previous token revoked.');
        } else {
          setNotice(
            rotateNotice,
            'err',
            (data && typeof data.error === 'string' ? data.error : `Token rotation failed (HTTP ${res.status})`)
          );
        }
      } catch {
        setNotice(rotateNotice, 'err', 'Unable to reach /api/v1/account/rotate on this origin.');
      } finally {
        btnConfirmRotate.disabled = !(chkSavedRotate && chkSavedRotate.checked);
        btnConfirmRotate.textContent = 'Confirm token rotation';
      }
    });
  }

  // --- Post-Checkout Query Banner + Optional Opt-In Token Auto-Load ---
  const returnBanner = $('checkout-return-banner');
  const params = new URLSearchParams(window.location.search);
  const checkoutState = params.get('checkout');
  if (checkoutState === 'success' && returnBanner) {
    setNotice(
      returnBanner,
      'ok',
      'Stripe Checkout succeeded. Your subscription is activated as soon as Stripe delivers the webhook (usually within 1 to 3 seconds). Paste or verify your saved bn_pro_... token below.'
    );
  } else if (checkoutState === 'cancel' && returnBanner) {
    setNotice(
      returnBanner,
      'info',
      'Stripe Checkout was canceled. No charge was made and your locally generated token was not activated.'
    );
  }

  const sessionToken = safeStorageGet(window.sessionStorage, SESSION_TOKEN_KEY);
  const localToken = safeStorageGet(window.localStorage, LOCAL_TOKEN_KEY);
  const autoToken = sessionToken || localToken;
  if (autoToken && verifyInput) {
    verifyInput.value = autoToken;
    if (localToken && chkLocalRemember) chkLocalRemember.checked = true;
    if (checkoutState === 'success') {
      verifyCurrentToken();
    }
  }
}

if (typeof document !== 'undefined') {
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', initPlusApp, { once: true });
  } else {
    initPlusApp();
  }
}
