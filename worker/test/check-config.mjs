#!/usr/bin/env node
/**
 * Validates wrangler.jsonc against Wrangler 4.171.1 config-schema.json
 * and audits all worker/ source, test, and documentation files for zero em dashes (U+2014).
 */

import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const WORKER_ROOT = path.resolve(__dirname, "..");

function stripJsoncComments(src) {
  let out = "";
  let inString = false;
  let escape = false;
  for (let i = 0; i < src.length; i++) {
    const ch = src[i];
    const next = src[i + 1];
    if (inString) {
      out += ch;
      if (escape) {
        escape = false;
      } else if (ch === "\\") {
        escape = true;
      } else if (ch === "\"") {
        inString = false;
      }
      continue;
    }
    if (ch === "\"") {
      inString = true;
      out += ch;
      continue;
    }
    if (ch === "/" && next === "/") {
      while (i < src.length && src[i] !== "\n") i++;
      out += "\n";
      continue;
    }
    if (ch === "/" && next === "*") {
      i += 2;
      while (i < src.length && !(src[i] === "*" && src[i + 1] === "/")) i++;
      i++;
      continue;
    }
    out += ch;
  }
  return out;
}

function resolveRef(rootSchema, node) {
  if (!node || typeof node !== "object") return node;
  if (typeof node.$ref === "string" && node.$ref.startsWith("#/")) {
    const parts = node.$ref.slice(2).split("/");
    let cur = rootSchema;
    for (const p of parts) cur = cur[p];
    return resolveRef(rootSchema, cur);
  }
  return node;
}

function validateObjectAgainstDef(rootSchema, defName, obj, label) {
  const def = resolveRef(rootSchema, rootSchema.definitions[defName]);
  assert.ok(def && def.properties, `Missing schema definition ${defName}`);
  const allowed = new Set(Object.keys(def.properties));
  for (const key of Object.keys(obj)) {
    if (key === "$schema") continue;
    assert.ok(allowed.has(key), `${label}: unknown property "${key}" not in ${defName}`);
  }
  for (const req of def.required ?? []) {
    assert.ok(req in obj, `${label}: missing required property "${req}" in ${defName}`);
  }
  return def;
}

function validateWranglerConfig() {
  const schemaPath = path.join(WORKER_ROOT, "node_modules", "wrangler", "config-schema.json");
  const configPath = path.join(WORKER_ROOT, "wrangler.jsonc");
  const schema = JSON.parse(fs.readFileSync(schemaPath, "utf8"));
  const raw = fs.readFileSync(configPath, "utf8");
  const config = JSON.parse(stripJsoncComments(raw));

  // Validate top-level keys against RawConfig in Wrangler 4.171.1 config-schema.json
  validateObjectAgainstDef(schema, "RawConfig", config, "wrangler.jsonc");
  assert.equal(config.name, "brave-new-vault");
  assert.equal(config.main, "src/index.ts");

  // Validate durable_objects against RawDurableObjectsConfig + DurableObjectBindings
  assert.ok(config.durable_objects, "wrangler.jsonc must declare durable_objects");
  validateObjectAgainstDef(schema, "RawDurableObjectsConfig", config.durable_objects, "durable_objects");
  assert.ok(Array.isArray(config.durable_objects.bindings), "durable_objects.bindings must be an array");
  const doBindingDef = resolveRef(schema, schema.definitions.DurableObjectBindings).items;
  const doBindingAllowed = new Set(Object.keys(doBindingDef.properties));
  for (const b of config.durable_objects.bindings) {
    for (const k of Object.keys(b)) {
      assert.ok(doBindingAllowed.has(k), `durable_objects.bindings: unknown key "${k}"`);
    }
    for (const req of doBindingDef.required) {
      assert.ok(typeof b[req] === "string" && b[req].length > 0, `durable_objects.bindings: missing "${req}"`);
    }
  }
  const vaultDoBinding = config.durable_objects.bindings.find(
    (b) => b.name === "VAULT_BLOB_DO" && b.class_name === "VaultBlobDO"
  );
  assert.ok(vaultDoBinding, "Expected VAULT_BLOB_DO -> VaultBlobDO binding");

  // Validate migrations against DurableObjectMigration
  assert.ok(Array.isArray(config.migrations) && config.migrations.length >= 1, "wrangler.jsonc must declare migrations");
  for (const m of config.migrations) {
    validateObjectAgainstDef(schema, "DurableObjectMigration", m, "migrations[]");
  }
  const v1 = config.migrations.find(
    (m) => m.tag === "v1" && Array.isArray(m.new_sqlite_classes) && m.new_sqlite_classes.includes("VaultBlobDO")
  );
  assert.ok(v1, 'Expected migration v1 with new_sqlite_classes: ["VaultBlobDO"]');

  // Validate assets and observability
  validateObjectAgainstDef(schema, "Assets", config.assets, "assets");
  validateObjectAgainstDef(schema, "Observability", config.observability, "observability");

  console.log("[PASS] wrangler.jsonc validated cleanly against Wrangler 4.171.1 config-schema.json");
}

function auditHygiene() {
  const files = [
    "wrangler.jsonc",
    "package.json",
    "tsconfig.json",
    "DEPLOY.md",
    "STRIPE_AND_CLOUDFLARE_SETUP.md",
    "client-share.js",
    "src/env.ts",
    "src/blob-do.ts",
    "src/checkout-routes.ts",
    "src/index.ts",
    "test/worker.test.mjs",
    "test/check-config.mjs",
  ];
  for (const rel of files) {
    const content = fs.readFileSync(path.join(WORKER_ROOT, rel), "utf8");
    const count = (content.match(/\u2014/g) || []).length;
    assert.equal(count, 0, `EM DASH (U+2014) found in worker/${rel} (${count} occurrences)`);
  }
  console.log(`[PASS] Zero em dashes across all ${files.length} worker files`);
}

validateWranglerConfig();
auditHygiene();
