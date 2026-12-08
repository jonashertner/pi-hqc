#!/usr/bin/env node
/**
 * brave.new Self-Contained Offline Bundle Builder & Hygiene Auditor
 *
 * Generates brave-new-offline.html:
 *   - Single self-contained HTML file that runs via file:// on air-gapped machines
 *   - Exact zero-network inline CSP (default-src 'none'; connect-src 'none')
 *   - Cleanly falls back to Georgia / system-ui / ui-monospace (zero external font fetches)
 *   - Verifies JS syntax of bundled IIFE via Node vm.Script
 *   - Audits ALL site files for zero em dashes (U+2014) and zero network primitives
 */

import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));

function stripModuleSyntax(src) {
  // Remove multiline and single-line local ES import statements
  let out = src.replace(/^\s*import\s+[\s\S]*?from\s+['"]\.\/[^'"]+['"];?\s*$/gm, '');
  // Convert `export function|async function|class|const|let|var` to plain declarations
  out = out.replace(/^export\s+(?=(?:async\s+function|function|class|const|let|var)\b)/gm, '');
  return out;
}

function buildOffline() {
  const indexHtml = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8');
  const stylesCss = fs.readFileSync(path.join(__dirname, 'styles.css'), 'utf8');
  const cryptoJs = fs.readFileSync(path.join(__dirname, 'crypto-engine.js'), 'utf8');
  const simJs = fs.readFileSync(path.join(__dirname, 'weak-key-sim.js'), 'utf8');
  const appJs = fs.readFileSync(path.join(__dirname, 'app.js'), 'utf8');

  // Strip self-hosted font URLs for offline bundle (graceful Georgia / system-ui / ui-monospace fallback)
  const offlineCss = stylesCss.replace(
    /\/\*\s*SELF_HOSTED_FONTS_START\s*\*\/[\s\S]*?\/\*\s*SELF_HOSTED_FONTS_END\s*\*\//,
    '/* Offline bundle: uses local system Georgia / system-ui / ui-monospace stack (zero external files) */'
  );

  // Strip online same-origin share-link code completely from the air-gapped offline edition
  const onlineShareRe = /\/\*\s*ONLINE_SHARE_START\s*\*\/[\s\S]*?\/\*\s*ONLINE_SHARE_END\s*\*\//;
  assert.ok(onlineShareRe.test(appJs), 'Expected ONLINE_SHARE markers in app.js');
  const offlineAppJs = appJs.replace(
    onlineShareRe,
    [
      '/* Air-gapped offline edition: zero network share-link code included */',
      'function updateShareLinkButtonVisibility() {}',
      'function resetShareLinkPanel() {}',
      'function initShareLinks() {}'
    ].join('\n')
  );

  // Combine ES modules into a single clean classic IIFE for file:// compatibility
  const combinedJs = [
    '(function () {',
    '  "use strict";',
    '  globalThis.__BRAVE_NEW_OFFLINE__ = true;',
    '',
    '  // --- crypto-engine.js ---',
    stripModuleSyntax(cryptoJs),
    '',
    '  // --- weak-key-sim.js ---',
    stripModuleSyntax(simJs),
    '',
    '  // --- app.js ---',
    stripModuleSyntax(offlineAppJs),
    '})();'
  ].join('\n');

  // Verify bundled JS parses cleanly with zero syntax errors
  new vm.Script(combinedJs, { filename: 'brave-new-offline-bundle.js' });

  // Guard against literal </script inside JS
  const safeJs = combinedJs.replace(/<\/script/gi, '<\\/script');

  const offlineCsp =
    "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; " +
    "img-src 'self' data:; font-src 'self'; connect-src 'none'; object-src 'none'; " +
    "base-uri 'none'; form-action 'none';";

  let offlineHtml = indexHtml;
  // Strip all online-only encrypted link & Pro share UI blocks completely from offline edition
  const onlineShareHtmlRe = /<!--\s*ONLINE_SHARE_HTML_START\s*-->[\s\S]*?<!--\s*ONLINE_SHARE_HTML_END\s*-->/g;
  assert.ok(onlineShareHtmlRe.test(offlineHtml), 'Expected ONLINE_SHARE_HTML markers in index.html');
  offlineHtml = offlineHtml.replace(onlineShareHtmlRe, '');
  // Strip web-hosted discovery metadata links, OpenGraph/Twitter tags, apple-touch-icon, and JSON-LD
  offlineHtml = offlineHtml.replace(/^\s*<link rel="(?:canonical|alternate|describedby|license|apple-touch-icon)"[^>]*>\r?\n?/gm, '');
  offlineHtml = offlineHtml.replace(/^\s*<meta (?:property="og:|name="twitter:)[^>]*>\r?\n?/gm, '');
  offlineHtml = offlineHtml.replace(/^\s*<script type="application\/ld\+json">[\s\S]*?<\/script>\r?\n?/gm, '');
  offlineHtml = offlineHtml.replace(
    /<meta http-equiv="Content-Security-Policy" content="[^"]*">/,
    `<meta http-equiv="Content-Security-Policy" content="${offlineCsp}">`
  );
  // Upgrade offline badge tooltip & command-palette footer to reflect strict air-gapped connect-src 'none'
  const onlinePillTitle = 'title="Local lock and unlock make zero network requests; zero third-party hosts permitted"';
  assert.ok(offlineHtml.includes(onlinePillTitle), 'Expected honest online offline-pill tooltip in index.html');
  offlineHtml = offlineHtml.replace(
    onlinePillTitle,
    'title="Strict connect-src \'none\': your browser blocks all network connections"'
  );
  const onlineCmdFooter = '<span>Local crypto &middot; zero third-party network</span>';
  assert.ok(offlineHtml.includes(onlineCmdFooter), 'Expected honest online cmd-footer copy in index.html');
  offlineHtml = offlineHtml.replace(
    onlineCmdFooter,
    '<span>100% air-gapped &middot; connect-src \'none\'</span>'
  );
  const cssTagRe = /<link rel="stylesheet" href="\/?styles\.css">/;
  const jsTagRe = /<script type="module" src="\/?app\.js"><\/script>/;
  assert.ok(cssTagRe.test(offlineHtml), 'Expected stylesheet link in index.html');
  assert.ok(jsTagRe.test(offlineHtml), 'Expected module script tag in index.html');
  offlineHtml = offlineHtml.replace(
    cssTagRe,
    `<style>\n${offlineCss}\n  </style>`
  );
  offlineHtml = offlineHtml.replace(
    jsTagRe,
    `<script>\n${safeJs}\n  </script>`
  );

  const outPath = path.join(__dirname, 'brave-new-offline.html');
  const indexPath = path.join(__dirname, 'index.html');
  const sizeBadgeRe = /(<code id="offline-size-badge">)[^<]*(<\/code>)/;

  // Synchronize displayed offline KiB badge in index.html + brave-new-offline.html to exact built KiB
  if (sizeBadgeRe.test(indexHtml)) {
    const exactKiB = Math.round(Buffer.byteLength(offlineHtml, 'utf8') / 1024);
    const updatedIndex = indexHtml.replace(sizeBadgeRe, `$1~${exactKiB} KiB$2`);
    if (updatedIndex !== indexHtml) {
      fs.writeFileSync(indexPath, updatedIndex, 'utf8');
    }
    offlineHtml = offlineHtml.replace(sizeBadgeRe, `$1~${exactKiB} KiB$2`);
  }

  fs.writeFileSync(outPath, offlineHtml, 'utf8');
  const offlineBuf = fs.readFileSync(outPath);
  const offlineSha256 = crypto.createHash('sha256').update(offlineBuf).digest('hex');

  // Hygiene & Zero-Network Audit across ALL site files
  const auditFiles = [
    'index.html',
    '404.html',
    'plus.html',
    'plus.css',
    'plus.js',
    'robots.txt',
    'sitemap.xml',
    'styles.css',
    'crypto-engine.js',
    'weak-key-sim.js',
    'app.js',
    'brave-new-offline.html',
    'test_interop.mjs',
    'build_offline.mjs',
    'llms.txt',
    'llms-full.txt',
    'SKILL.md',
    '.well-known/brave-new.json',
    '.well-known/security.txt',
    'api/spec.json',
    'api/proofs.json',
    'api/kats.json',
    'api/openapi.json',
    'server-card.json'
  ];

  const runtimeCodeFiles = new Set([
    'index.html',
    '404.html',
    'styles.css',
    'crypto-engine.js',
    'weak-key-sim.js',
    'app.js',
    'brave-new-offline.html'
  ]);

  function isBlueHex(hex) {
    let raw = hex.slice(1);
    if (raw.length === 3 || raw.length === 4) {
      raw = raw.slice(0, 3).split('').map((c) => c + c).join('');
    } else if (raw.length === 6 || raw.length === 8) {
      raw = raw.slice(0, 6);
    } else {
      return false;
    }
    const r = Number.parseInt(raw.slice(0, 2), 16);
    const g = Number.parseInt(raw.slice(2, 4), 16);
    const b = Number.parseInt(raw.slice(4, 6), 16);
    return b > r + 14 && b > g + 14;
  }

  const passiveDocAnchorRe =
    /<a\b[^>]*\bhref="https:\/\/(?:jhertner\.com|github\.com\/jonashertner\/pi-hqc(?:\/tree\/main\/lean|\/releases\/tag\/v1\.0\.[012])?|github\.com\/google-deepmind\/formal-papers-2026\/pull\/24|github\.com\/anthropics\/formal-math|doi\.org\/10\.5281\/zenodo\.2498074[67])"[^>]*\btarget="_blank"\s+rel="noopener noreferrer"[^>]*>[^<]*<\/a>/g;

  const visualFiles = new Set([
    'index.html',
    '404.html',
    'plus.html',
    'styles.css',
    'plus.css',
    'app.js',
    'plus.js',
    'weak-key-sim.js',
    'brave-new-offline.html'
  ]);

  console.log('=========================================================================');
  console.log('brave.new Offline Bundle Build & Strict Hygiene Audit');
  console.log('=========================================================================');

  for (const fname of auditFiles) {
    const fpath = path.join(__dirname, fname);
    const content = fs.readFileSync(fpath, 'utf8');
    const emDashCount = (content.match(/\u2014/g) || []).length;
    assert.equal(emDashCount, 0, `EM DASH FOUND in ${fname} (${emDashCount} occurrences)`);

    if (fname.endsWith('.json')) {
      JSON.parse(content);
    }

    if (visualFiles.has(fname)) {
      const hexes = content.match(/#[0-9a-fA-F]{3,8}\b/g) || [];
      for (const h of hexes) {
        assert.equal(isBlueHex(h), false, `Blue hex ${h} detected in ${fname}`);
      }
      assert.equal(/https?:\/\/(?:wa\.me|t\.me)\b/i.test(content), false, `Forbidden third-party web-share URL in ${fname}`);
    }

    let netStatus = 'metadata/docs';
    if (runtimeCodeFiles.has(fname)) {
      if (fname === 'app.js') {
        // Outside ONLINE_SHARE block, app.js MUST have zero network primitives;
        // inside ONLINE_SHARE block, only same-origin /api/v1/blobs and /api/v1/account/status fetch are permitted.
        const outsideShare = content.replace(onlineShareRe, '');
        assert.equal(
          /\b(fetch\s*\(|XMLHttpRequest|WebSocket|sendBeacon|EventSource)\b/.test(outsideShare),
          false,
          'Network API found outside ONLINE_SHARE block in app.js'
        );
        assert.equal(/\b(XMLHttpRequest|WebSocket|sendBeacon|EventSource)\b/.test(content), false, 'Forbidden network API in app.js');
        const fetchCalls = [...content.matchAll(/fetch\s*\(\s*(['"`])([^'"`]+)\1/g)].map((m) => m[2]);
        assert.ok(fetchCalls.length > 0, 'Expected click-gated /api/v1/blobs fetch inside ONLINE_SHARE');
        for (const target of fetchCalls) {
          const allowed = target.startsWith('/api/v1/blobs') || target === '/api/v1/account/status';
          assert.ok(allowed, `Unexpected non-same-origin fetch target in app.js: ${target}`);
        }
        netStatus = 'same-origin opt-in only';
      } else {
        assert.equal(/\b(fetch\s*\(|XMLHttpRequest|WebSocket|sendBeacon|EventSource)\b/.test(content), false, `Network API found in ${fname}`);
        netStatus = '0 network calls';
      }

      // Strip passive non-fetched XML SVG namespace and allowlisted passive documentation <a> anchors
      let stripped = content
        .replace(/xmlns='http:\/\/www\.w3\.org\/2000\/svg'/g, '')
        .replace(passiveDocAnchorRe, '');
      if (fname === 'index.html') {
        // Only passive non-fetched head metadata and JSON-LD schema identifiers may carry https://
        stripped = stripped
          .replace(/<link rel="(?:canonical|license)" href="https:\/\/[^"]+">/g, '')
          .replace(/<meta (?:property="og:(?:url|image)"|name="twitter:image") content="https:\/\/[^"]+">/g, '')
          .replace(/<script type="application\/ld\+json">[\s\S]*?<\/script>/g, '');
      }
      assert.equal(/https?:\/\//i.test(stripped), false, `Unexpected external URL in ${fname}`);
    }

    const bytes = fs.statSync(fpath).size;
    console.log(
      `  [OK] ${fname.padEnd(28, ' ')} | ${String(bytes).padStart(7, ' ')} B ` +
      `(${(bytes / 1024).toFixed(1).padStart(5, ' ')} KiB) | 0 em dashes | ${netStatus}`
    );
  }

  // Verify brave-new-offline.html has zero local asset/script/link external references and strict connect-src 'none'
  assert.ok(offlineHtml.includes("connect-src 'none'"), 'Offline HTML must strictly enforce connect-src none');
  assert.ok(offlineHtml.includes("Strict connect-src 'none': your browser blocks all network connections"), 'Offline HTML must carry air-gapped tooltip');
  assert.ok(offlineHtml.includes("100% air-gapped &middot; connect-src 'none'"), 'Offline HTML must carry air-gapped cmd-footer');
  assert.equal(/\bfetch\s*\(/.test(offlineHtml), false, 'Offline HTML must contain zero fetch() calls');
  assert.equal(/\b(XMLHttpRequest|WebSocket|sendBeacon|EventSource)\b/.test(offlineHtml), false, 'Offline HTML must contain zero network primitives');
  assert.equal(/\bnavigator\.share\b/.test(offlineHtml), false, 'Offline HTML must strip online navigator.share block');
  assert.equal(/id="(?:share-link-panel|share-pro-controls|btn-create-share-link|share-receive-card)"/.test(offlineHtml), false, 'Offline HTML must omit all online link and Pro share controls');
  assert.equal(/\.woff2/i.test(offlineHtml), false, 'Offline HTML should not reference external .woff2 files');
  assert.equal(/apple-touch-icon|og\.png/i.test(offlineHtml), false, 'Offline HTML should not reference external web images');
  assert.equal(/<script[^>]+src=/i.test(offlineHtml), false, 'Offline HTML should not have external script src');
  assert.equal(/<link[^>]+rel="stylesheet"/i.test(offlineHtml), false, 'Offline HTML should not have external stylesheet link');
  const offlineNoSvgNs = offlineHtml.replace(/xmlns='http:\/\/www\.w3\.org\/2000\/svg'/g, '');
  assert.equal(/<(?:script|link|img|iframe|source)\b[^>]*https?:\/\//i.test(offlineNoSvgNs), false, 'Offline HTML must not load any external resource tags');

  console.log(`\n  brave-new-offline.html exact bytes : ${offlineBuf.byteLength.toLocaleString()} B (${(offlineBuf.byteLength / 1024).toFixed(2)} KiB)`);
  console.log(`  brave-new-offline.html SHA-256     : ${offlineSha256}`);
  console.log('\n[PASS] Generated self-contained brave-new-offline.html and passed all strict audits.');
}

buildOffline();
