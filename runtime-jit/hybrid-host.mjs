// Prompt: prompts/cli/hybrid-host.prompt.md

// Hybrid scenario execution for Prompt-JIT (#4138). A migrated prompt can call other prompts and the
// code that has not moved yet in one test. This module gives the host side of that:
// - resolveHybrid: per migrated operation, its declared dependencies, called interfaces and resource
//   bindings, from a migration plan and the person's approved resource settings.
// - createCodeExecutor: runs a declared code dependency in an offline child Node process, after its
//   pinned files, build inputs and resources match. Declared adapter modules (such as `src/db.js`)
//   are swapped for a stub that sends each call to a resource the host owns.
// The executor is the JavaScript and TypeScript worker for local code. Routing stays in the Runtime
// Client dispatcher (pdd.door.v2): it chooses each route and owns the validation decision. The local
// dispatcher used by the tests lives in test/helpers/hybrid-dispatcher.mjs.

import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { lstatSync, mkdtempSync, readFileSync, realpathSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { isAbsolute, join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { fault, parseJson, stringifyJson } from './module-host.mjs';
import { PLAN_SCHEMA, targetPrompt } from './migration-batch.mjs';

export const HYBRID_SCHEMA = 'pdd.hybrid-bindings.v1';
export const DEFAULT_LIMITS = Object.freeze({ timeMs: 5_000, outputBytes: 256 * 1024, maxDepth: 8, effects: 256 });
const KINDS = new Set(['simulation', 'sqlite', 'remote']);
const ADAPTER_OPS = new Set(['query', 'all', 'get', 'run']);

const plainObject = value => value !== null && typeof value === 'object' &&
  [null, Object.prototype].includes(Object.getPrototypeOf(value));
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const byString = (a, b) => (a > b) - (a < b);
const jsonValue = (value, depth = 0) => depth <= 64 && (value === null || typeof value === 'string' ||
  typeof value === 'boolean' || (typeof value === 'number' && Number.isFinite(value)) ||
  (Array.isArray(value) ? value.every(item => jsonValue(item, depth + 1))
    : plainObject(value) && Object.values(value).every(item => jsonValue(item, depth + 1))));

function diag(code, message, extra = {}) {
  return { code, severity: 'error', message, ...extra };
}

function readBytes(root, path) {
  try {
    const full = isAbsolute(path) ? path : join(root, path);
    if (!lstatSync(full).isFile()) return null;
    return readFileSync(full);
  } catch {
    return null;
  }
}

/** The isolation this Node can enforce for pinned code, or null when it cannot. */
export function isolationLevel(flags = process.allowedNodeEnvironmentFlags) {
  if (!flags.has('--permission')) return null;
  return flags.has('--allow-net') ? 'permission+net' : 'permission+guard';
}

// ---------------------------------------------------------------------------
// Resources: the person's approved settings stay in the host. Only opaque IDs, digests and
// capability metadata leave it.
// ---------------------------------------------------------------------------

function resourceDigest(root, name, config) {
  const parts = { name, kind: config.kind, adapter: config.adapter, grants: [...(config.grants ?? ['read'])].sort() };
  if (config.kind === 'simulation') parts.seed = config.seed ?? null;
  if (config.kind === 'sqlite') {
    const bytes = readBytes(root, config.database ?? '');
    parts.database = bytes ? sha256(bytes) : null;
  }
  if (config.kind === 'remote') parts.remote = sha256(String(config.url ?? ''));
  return sha256(stringifyJson(parts));
}

function publicResource(root, name, config) {
  const digest = resourceDigest(root, name, config);
  return {
    binding_id: 'bind:' + sha256(name + '\n' + digest).slice(0, 16), resource: name,
    mode: config.kind === 'sqlite' ? 'local' : config.kind, grants: [...(config.grants ?? ['read'])].sort(), digest,
  };
}

// Problems with one resource setting, before any code runs. Live access is not offered here.
function resourceProblem(root, name, config) {
  if (!plainObject(config) || !KINDS.has(config.kind) || typeof config.adapter !== 'string') {
    return diag('resource-invalid', `Resource ${name} needs a kind (simulation, sqlite or remote) and an adapter module.`, { resource: name });
  }
  if (config.kind === 'remote') {
    return diag('remote-binding-offline', `Resource ${name} is a remote database. Offline runs refuse it. A live run is separate and not supported here.`, { resource: name });
  }
  if (config.kind === 'sqlite' && !readBytes(root, config.database ?? '')) {
    return diag('resource-unavailable', `Resource ${name} names a local SQLite file that is not there. PDD does not swap in a simulation.`, { resource: name });
  }
  if (config.kind === 'simulation' && !plainObject(config.seed?.tables) && typeof config.seed?.sql !== 'string') {
    return diag('resource-unavailable', `Resource ${name} is a simulation with no declared seed tables or SQL.`, { resource: name });
  }
  return null;
}

// One fresh database per scenario: a seeded in-memory simulation, or a copy of the local file. The code
// may commit or roll back, so a transaction cannot protect the file. It is only ever read.
async function openResource(root, config, clockShiftMs = 0) {
  const { DatabaseSync, backup } = await import('node:sqlite');
  const writable = (config.grants ?? ['read']).includes('write');
  if (config.kind === 'sqlite') {
    const dir = mkdtempSync(join(tmpdir(), 'pdd-sqlite-'));
    const remove = () => rmSync(dir, { recursive: true, force: true });
    try {
      const source = new DatabaseSync(isAbsolute(config.database) ? config.database : join(root, config.database), { readOnly: true });
      try { await backup(source, join(dir, 'copy.db')); } finally { source.close(); }
      const db = new DatabaseSync(join(dir, 'copy.db'));
      moveClock(DatabaseSync, db, clockShiftMs);
      if (!writable) db.exec('PRAGMA query_only = ON');
      return { db, close() { try { db.close(); } finally { remove(); } } };
    } catch (error) { remove(); throw error; }
  }
  const db = new DatabaseSync(':memory:');
  moveClock(DatabaseSync, db, clockShiftMs);
  if (typeof config.seed.sql === 'string') db.exec(config.seed.sql);
  for (const [table, spec] of Object.entries(config.seed.tables ?? {}).sort(([a], [b]) => byString(a, b))) {
    // A declared type decides how SQLite computes: 799 / 100 is 7 in an integer column and 7.99 without a type.
    const typeOf = index => (/^[\w ]+(?:\([\d, ]+\))?$/.test(spec.types?.[index] ?? '') ? ' ' + spec.types[index] : '');
    const columns = spec.columns.map((column, index) => '"' + String(column).replaceAll('"', '""') + '"' + typeOf(index));
    db.exec(`CREATE TABLE "${table.replaceAll('"', '""')}" (${columns.join(', ')})`);
    const insert = db.prepare(`INSERT INTO "${table.replaceAll('"', '""')}" VALUES (${columns.map(() => '?').join(', ')})`);
    for (const row of spec.rows ?? []) insert.run(...row);
  }
  if (!writable) db.exec('PRAGMA query_only = ON');
  return { db, close() { db.close(); } };
}

// Moves the clock of one database ahead, for local capture: `current_timestamp`, and `'now'` in SQLite's date functions.
function moveClock(DatabaseSync, db, shiftMs) {
  if (!shiftMs) return;
  const real = new DatabaseSync(':memory:');
  const now = () => new Date(Date.now() + shiftMs).toISOString().replace('T', ' ').replace('Z', '');
  const ask = (name, args) => real.prepare(`select ${name}(${args.map(() => '?').join(', ')}) as value`).get(...args).value;
  // The position of the first time value in each function's arguments. A missing one means now.
  for (const [name, at] of Object.entries({ date: 0, time: 0, datetime: 0, julianday: 0, unixepoch: 0, strftime: 1, timediff: 0 })) {
    db.function(name, { varargs: true, deterministic: true }, (...args) => {
      const given = args.length <= at ? [...args, 'now'] : args;
      return ask(name, given.map((value, index) => (index >= at && typeof value === 'string' && /^now$/i.test(value) ? now() : value)));
    });
  }
  for (const [name, use] of [['current_timestamp', 'datetime'], ['current_date', 'date'], ['current_time', 'time']]) {
    db.function(name, { deterministic: true }, () => ask(use, [now()]));
  }
}

// Every table of a scenario's database as `{ columns, types?, rows }`, the shape of a simulation seed, in
// table and row order. Only local capture reads it; it never leaves this machine.
function dumpTables(db) {
  const tables = {};
  const quote = name => '"' + String(name).replaceAll('"', '""') + '"';
  // A 64-bit ID does not fit a JavaScript number. Read every integer as a BigInt, and keep the large ones as text.
  const cell = value => (value instanceof Uint8Array ? Buffer.from(value).toString('base64')
    : typeof value === 'bigint' ? (Number.isSafeInteger(Number(value)) ? Number(value) : value.toString()) : value);
  const read = sql => { const statement = db.prepare(sql); statement.setReadBigInts(true); return statement.all(); };
  for (const { name } of db.prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name").all()) {
    const info = db.prepare(`PRAGMA table_info(${quote(name)})`).all();
    const columns = info.map(column => column.name);
    const types = info.map(column => column.type);
    let rows;
    try { rows = read(`SELECT * FROM ${quote(name)} ORDER BY rowid`); }
    catch { rows = read(`SELECT * FROM ${quote(name)} ORDER BY ${columns.map((_, index) => index + 1).join(', ')}`); }
    tables[name] = { columns, ...(types.some(Boolean) ? { types } : {}), rows: rows.map(row => columns.map(column => cell(row[column]))) };
  }
  return tables;
}

// ---------------------------------------------------------------------------
// resolveHybrid
// ---------------------------------------------------------------------------

/**
 * The hybrid bindings for one batch of a migration plan: for each migrated operation, the calls it
 * may make (staged peers and active prompts as `prompt`, the rest as pinned `code`), their
 * interfaces and the resources they reach. A route that cannot run blocks only its consumers.
 */
export function resolveHybrid({ root, plan, batch: batchId, resources = {}, results = {} }) {
  const diagnostics = [];
  if (!plainObject(plan) || plan.schema_version !== PLAN_SCHEMA) {
    return { schema: HYBRID_SCHEMA, ok: false, operations: [], routes: {}, resources: [], diagnostics: [diag('plan-invalid', 'The plan is not a pdd.migration-plan.v1 record.')] };
  }
  const batch = (plan.batches ?? []).find(item => item.id === batchId);
  if (!batch) {
    return { schema: HYBRID_SCHEMA, ok: false, plan_id: plan.plan_id, operations: [], routes: {}, resources: [], diagnostics: [diag('unknown-batch', `${batchId} is not a batch of this plan.`)] };
  }
  // A blocked batch has nothing callable: the planner already said it cannot be generated as is.
  if (isBlocked(plan, batch)) {
    const reasons = [...new Set((plan.diagnostics ?? []).filter(item => item.severity === 'error' && batch.modules.includes(item.module))
      .map(item => item.code))].sort(byString);
    return {
      schema: HYBRID_SCHEMA, ok: false, plan_id: plan.plan_id, batch: batch.id, root_candidates: [], operations: [], routes: {}, links: {},
      resources: [], build_inputs: plan.build_inputs ?? [],
      diagnostics: [diag('batch-blocked', `${batch.id} is blocked in the plan${reasons.length ? ` (${reasons.join(', ')})` : ''}, so none of its operations can run.`, { reasons })],
    };
  }
  const modules = new Map((plan.modules ?? []).map(module => [module.id, module]));
  const promptPath = id => modules.get(id)?.owner_prompt ?? targetPrompt(id);
  // Where each import goes, as the planner resolved it, so the executor never resolves it a second way.
  const links = {};
  for (const edge of plan.edges ?? []) (links[edge.path] ??= {})[edge.specifier] = edge.target ?? edge.to;

  // Resources: public metadata, adapters by file, and per-resource problems.
  const publicByName = {};
  const adapterOf = new Map();
  const resourceProblems = new Map();
  for (const [name, config] of Object.entries(resources).sort(([a], [b]) => byString(a, b))) {
    const problem = resourceProblem(root, name, config);
    if (problem) {
      diagnostics.push(problem);
      resourceProblems.set(name, problem.code);
    }
    if (plainObject(config) && typeof config.adapter === 'string') {
      if (adapterOf.has(config.adapter)) {
        diagnostics.push(diag('resource-invalid', `Two resources use the adapter ${config.adapter}.`, { resource: name }));
        resourceProblems.set(name, 'resource-invalid');
      }
      adapterOf.set(config.adapter, name);
      if (KINDS.has(config.kind)) publicByName[name] = publicResource(root, name, config);
    }
  }

  // Code routes: one per (module, name) the batch calls as code, including prerequisite modules
  // whose own batch is not published yet.
  const refs = [...(batch.contract_refs ?? []), ...prerequisiteRefs(plan, batch, modules)];
  const routes = {};
  for (const ref of refs) {
    if (ref.route !== 'code') continue;
    const module = modules.get(ref.module);
    const pins = ref.pins?.length ? ref.pins : module?.files ?? [];
    const adapters = Object.fromEntries(pins.filter(pin => adapterOf.has(pin.path)).map(pin => [pin.path, adapterOf.get(pin.path)]));
    const used = [...new Set(Object.values(adapters))].sort();
    const blocked = [];
    for (const name of used) if (resourceProblems.has(name)) blocked.push(resourceProblems.get(name));
    if (ref.pending) {
      blocked.push('prerequisite-pending');
      diagnostics.push(diag('prerequisite-pending', `${ref.module} is in ${ref.prerequisite}, which is not published and cannot run as pinned code. Its consumers wait for it.`, { module: ref.module, batch: ref.prerequisite }));
    }
    // Outside effects need a declared adapter. Pinned code never reaches them on its own.
    if ((ref.effects ?? []).length && !used.length) {
      blocked.push('undeclared-effect');
      diagnostics.push(diag('undeclared-effect', `${ref.module} reaches ${ref.effects.join(', ')} with no declared adapter, so it cannot run offline. Its consumers are blocked.`, { module: ref.module }));
    }
    const evidence = {
      pins: pins.map(pin => [pin.path, pin.sha256]), build: (plan.build_inputs ?? []).map(input => [input.path, input.sha256]),
      resources: used.map(name => publicByName[name]?.digest ?? null),
    };
    for (const name of ref.names) {
      const exported = module?.exports?.find(item => item.name === name);
      // JS undefined is not JSON null. It maps to null only when the person's settings declare it.
      const rule = plainObject(results) ? results[`${ref.module}#${name}`] : undefined;
      const undefined_result = plainObject(rule) && Object.keys(rule).length === 1 && rule.undefined === 'null' ? 'null' : undefined;
      const evidence_key = sha256(stringifyJson(undefined_result ? { ...evidence, undefined_result } : evidence));
      routes[`${ref.module}#${name}`] = {
        route: 'code', module: ref.module, operation: name, file: module?.files?.[0]?.path ?? ref.module,
        params: paramNames(exported?.signature), domain_errors: [...(module?.domain_errors ?? [])].sort(),
        contract_digest: ref.contract_digest, pins, adapters, resources: used, evidence_key,
        ...(ref.prerequisite ? { prerequisite: ref.prerequisite } : {}),
        ...(undefined_result ? { undefined_result } : {}),
        ...(blocked.length ? { blocked: [...new Set(blocked)].sort() } : {}),
      };
    }
  }
  for (const key of Object.keys(plainObject(results) ? results : {}).sort(byString)) {
    if (!routes[key]) diagnostics.push(diag('result-rule-invalid', `${key} is not a code route of this batch, so its result rule cannot apply.`, { operation: key }));
    else if (!routes[key].undefined_result) diagnostics.push(diag('result-rule-invalid', `The result rule for ${key} is not { "undefined": "null" }.`, { operation: key }));
  }

  // Migrated operations: their calls, from the plan's import edges.
  const members = new Set(batch.modules);
  const operations = [];
  for (const id of batch.modules) {
    const module = modules.get(id);
    const path = promptPath(id);
    const dependencies = {};
    const called_interfaces = {};
    const bindings = {};
    const declared_resources = {};
    const blocked = new Set();
    const keys = [];
    for (const edge of (plan.edges ?? []).filter(item => item.from === id && item.required)) {
      for (const name of edge.names ?? []) {
        if (members.has(edge.to)) {
          const peer = modules.get(edge.to);
          dependencies[`${promptPath(edge.to)}#${name}`] = { route: 'prompt', module: edge.to, operation: name, candidate: true, contract_digest: peer?.contract_digest };
        } else {
          const ref = refs.find(item => item.module === edge.to);
          if (!ref) continue;
          if (ref.route === 'prompt') {
            dependencies[`${promptPath(edge.to)}#${name}`] = { route: 'prompt', module: edge.to, operation: name, contract_digest: ref.contract_digest };
          } else {
            const route = routes[`${edge.to}#${name}`];
            dependencies[`${edge.to}#${name}`] = { route: 'code', module: edge.to, operation: name, contract_digest: ref.contract_digest, evidence_key: route.evidence_key };
            keys.push(route.evidence_key);
            for (const code of route.blocked ?? []) blocked.add(code);
            for (const resource of route.resources) {
              const meta = publicByName[resource];
              if (!meta) continue;
              bindings[resource] = { id: meta.binding_id };
              declared_resources[resource] = meta;
            }
          }
        }
      }
    }
    for (const [key, dep] of Object.entries(dependencies)) {
      const target = modules.get(dep.module);
      const exported = target?.exports?.find(item => item.name === dep.operation);
      const params = paramNames(exported?.signature);
      if (!params && dep.route === 'code') {
        // A constant, class, wrapped function, rest parameter or re-export. Every call would be refused.
        diagnostics.push({ ...diag('not-callable', `${key} is not a function with plain named parameters, so a prompt cannot call it.`, { module: dep.module, operation: dep.operation }), severity: 'warning' });
        continue;
      }
      called_interfaces[key] = {
        route: dep.route, params: params ?? [], domain_errors: [...(target?.domain_errors ?? [])].sort(),
        contract_digest: dep.contract_digest,
      };
    }
    for (const operation of module?.exports?.filter(item => item.kind === 'function').map(item => item.name) ?? []) {
      operations.push({
        path, operation, module: id, dependencies, called_interfaces, declared_resources, bindings,
        evidence_key: sha256(stringifyJson([...keys].sort())),
        ...(blocked.size ? { blocked: [...blocked].sort() } : {}),
      });
    }
  }
  return {
    schema: HYBRID_SCHEMA, ok: !diagnostics.some(item => item.severity === 'error'), plan_id: plan.plan_id, batch: batch.id, root_candidates: operations.map(op => `${op.path}#${op.operation}`),
    operations, routes, links, resources: Object.values(publicByName), build_inputs: plan.build_inputs ?? [], diagnostics,
  };
}

function isBlocked(plan, batch) {
  const listed = new Set(plan.blocked ?? []);
  return batch.blocked === true || listed.has(batch.id) || batch.modules.some(id => listed.has(id));
}

// A module this batch imports from one of its prerequisite batches is still the original code until
// that batch is published, so it is called as pinned code: its batch's files plus the code those
// files call. When that cannot be pinned (a blocked batch, a prompt route, a missing batch), the ref
// is pending and its consumers wait.
function prerequisiteRefs(plan, batch, modules) {
  const batches = new Map((plan.batches ?? []).map(item => [item.id, item]));
  const owner = new Map();
  for (const item of plan.batches ?? []) for (const id of item.modules) owner.set(id, item.id);
  const closure = [];
  const seen = new Set();
  const visit = id => {
    if (seen.has(id)) return;
    seen.add(id);
    closure.push(id);
    for (const next of batches.get(id)?.prerequisites ?? []) visit(next);
  };
  for (const id of batch.prerequisites ?? []) visit(id);
  if (!closure.length) return [];
  let pending = null;
  const pins = new Map();
  const effects = new Set();
  for (const id of closure) {
    const item = batches.get(id);
    if (!item || isBlocked(plan, item) || (item.contract_refs ?? []).some(ref => ref.route !== 'code')) { pending ??= id; continue; }
    for (const module of item.modules) for (const effect of modules.get(module)?.effects ?? []) effects.add(effect);
    for (const ref of item.contract_refs ?? []) for (const effect of ref.effects ?? []) effects.add(effect);
    for (const module of item.modules) for (const file of modules.get(module)?.files ?? []) pins.set(file.path, file);
    for (const ref of item.contract_refs ?? []) for (const pin of ref.pins ?? modules.get(ref.module)?.files ?? []) pins.set(pin.path, pin);
  }
  const pinned = [...pins.values()].sort((a, b) => byString(a.path, b.path));
  const direct = new Set(batch.contract_refs?.map(ref => ref.module) ?? []);
  const names = new Map();
  for (const edge of plan.edges ?? []) {
    if (!edge.required || !batch.modules.includes(edge.from) || batch.modules.includes(edge.to) || direct.has(edge.to)) continue;
    if (!seen.has(owner.get(edge.to))) continue;
    if (!names.has(edge.to)) names.set(edge.to, new Set());
    for (const name of edge.names ?? []) names.get(edge.to).add(name);
  }
  return [...names].sort(([a], [b]) => byString(a, b)).map(([id, set]) => ({
    module: id, route: 'code', names: [...set].sort(byString), contract_digest: modules.get(id)?.contract_digest,
    pins: pinned, effects: [...effects].sort(byString), prerequisite: owner.get(id), ...(pending ? { pending: true } : {}),
  }));
}

/** Input names of a signature's top-level parameters, ignoring types and defaults. Destructured ones are named by
 * position (arg0, arg1). Null for a rest parameter, duplicate names or unbalanced brackets. */
export function paramNames(signature) {
  if (typeof signature !== 'string') return null;
  const parts = []; let depth = 0, start = 0, quote = '';
  for (let i = 0; i < signature.length; i++) {
    const c = signature[i];
    if (quote) { if (c === '\\') i++; else if (c === quote) quote = ''; continue; }
    if (c === "'" || c === '"' || c === '`') quote = c;
    else if ('([{<'.includes(c)) depth++;
    else if (c === '>' && signature[i - 1] === '=') continue;           // the arrow in a function type
    else if (')]}>'.includes(c)) depth--;
    else if (c === ',' && depth === 0) { parts.push(signature.slice(start, i)); start = i + 1; }
  }
  if (depth !== 0 || quote) return null;
  parts.push(signature.slice(start));
  // TypeScript's `this` parameter is a type, not an argument.
  const names = parts.map(p => p.trim()).filter(p => p && !/^this\s*:/.test(p)).map((p, i) => {
    if (p.startsWith('...')) return null;                                // rest parameters need an explicit rule
    if (/^[{[]/.test(p)) return `arg${i}`;
    return /^([A-Za-z_$][\w$]*)\s*\??\s*(?=[:=]|$)/.exec(p)?.[1] ?? null;
  });
  return names.every(Boolean) && new Set(names).size === names.length ? names : null;
}

// ---------------------------------------------------------------------------
// The child process that runs pinned code.
// ---------------------------------------------------------------------------

// Runs in `node --permission --allow-fs-read=<root>`: no writes, child processes, workers or
// native addons. The guard also turns off network calls on Node versions whose permission model
// does not cover the network yet. Each module file loaded from the workspace must match its pin.
const CHILD = String.raw`
'use strict';
const { registerHooks, syncBuiltinESMExports } = require('node:module');
const { createHash } = require('node:crypto');
let refused = false;
// A plain function, so that it also stops code that calls it with new.
const offline = function () { refused = true; const error = new Error('Network access is off for pinned code.'); error.code = 'ERR_PDD_OFFLINE'; throw error; };
for (const name of ['net', 'tls', 'http', 'https', 'http2', 'dgram', 'dns']) {
  const mod = require('node:' + name);
  for (const key of ['connect', 'createConnection', 'request', 'get', 'createSocket', 'lookup', 'lookupService', 'resolve', 'resolve4', 'resolve6', 'resolveAny', 'reverse']) {
    if (typeof mod[key] === 'function') mod[key] = offline;
  }
  if (mod.promises) for (const key of Object.keys(mod.promises)) if (typeof mod.promises[key] === 'function') mod.promises[key] = offline;
}
require('node:net').Socket.prototype.connect = offline;
require('node:dgram').Socket.prototype.send = offline;
// The other DNS lookups, and the built-in SQLite driver, which can write any file.
const dns = require('node:dns');
for (const key of Object.keys(dns)) if (/^resolve|^Resolver$/.test(key)) dns[key] = offline;
const sqlite = require('node:sqlite');
for (const key of Object.keys(sqlite)) if (typeof sqlite[key] === 'function') sqlite[key] = offline;
syncBuiltinESMExports();
for (const key of ['fetch', 'WebSocket', 'EventSource']) if (key in globalThis) globalThis[key] = offline;
// Moves the clock ahead: Date, Intl and Temporal. Capture runs a case at two times to find answers that hold a date.
const moveClock = shift => {
  const RealDate = Date;
  const real = RealDate.now.bind(RealDate);
  const now = () => real() + shift;
  RealDate.now = now;
  const Moved = new Proxy(RealDate, {
    construct: (target, args, created) => Reflect.construct(target, args.length ? args : [now()], created),
    apply: () => new RealDate(now()).toString(),
  });
  RealDate.prototype.constructor = Moved;
  globalThis.Date = Moved;
  const format = Intl.DateTimeFormat.prototype;
  const formatOf = Object.getOwnPropertyDescriptor(format, 'format');
  Object.defineProperty(format, 'format', { ...formatOf, get() { const run = formatOf.get.call(this); return date => run(date === undefined ? now() : date); } });
  const parts = format.formatToParts;
  format.formatToParts = function (date) { return parts.call(this, date === undefined ? now() : date); };
  Object.defineProperty(performance, 'timeOrigin', { value: performance.timeOrigin + shift, configurable: true });
  if (typeof Temporal === 'undefined') return;
  const instant = Temporal.Now.instant.bind(Temporal.Now);
  const zoned = zone => instant().add({ milliseconds: shift }).toZonedDateTimeISO(zone ?? Temporal.Now.timeZoneId());
  Object.assign(Temporal.Now, { instant: () => instant().add({ milliseconds: shift }), zonedDateTimeISO: zoned,
    plainDateTimeISO: zone => zoned(zone).toPlainDateTime(), plainDateISO: zone => zoned(zone).toPlainDate(), plainTimeISO: zone => zoned(zone).toPlainTime() });
};
let started = false;
let keep = false;
let seq = 0;
const pending = new Map();
let readEarly = false;
const effect = (resource, op, args) => {
  const id = ++seq;
  const reply = new Promise((resolve, reject) => { pending.set(id, { resolve, reject }); });
  process.send({ effect: { id, resource, op, args } });
  return awaited(reply);
};
// Reading a field of the promise itself, such as row.stock, means the code expects a synchronous driver.
function awaited(reply) {
  return new Proxy(reply, { get(target, key) {
    if (typeof key === 'string' && !(key in target)) readEarly = true;
    const value = target[key];
    return typeof value === 'function' ? value.bind(target) : value;
  } });
}
const jsonValue = (value, depth = 0) => depth <= 64 && (value === null || typeof value === 'string' ||
  typeof value === 'boolean' || (typeof value === 'number' && Number.isFinite(value)) ||
  (Array.isArray(value) ? value.every(item => jsonValue(item, depth + 1))
    : value !== null && typeof value === 'object' && [null, Object.prototype].includes(Object.getPrototypeOf(value)) &&
      Object.values(value).every(item => jsonValue(item, depth + 1))));
// The code of a domain error, or null.
const domainCode = (error, domain) => typeof error?.code === 'string' && domain.includes(error.code) ? error.code
  : typeof error?.message === 'string' && domain.includes(error.message) ? error.message : null;
// Case capture only: calls from the batch to code outside it, in order. Null when one could be missed.
const CALL_BYTES = 64 * 1024;
let calls = null;
let missed = false;
let domainErrors = [];
const recorded = (module, operation, names, adapter, fn) => typeof fn !== 'function' ? fn : new Proxy(fn, { apply(target, self, args) {
  const entry = { module, operation };
  calls?.push(entry);
  const given = names && args.length <= names.length && args.every(value => value === undefined || jsonValue(value))
    ? JSON.stringify(Object.fromEntries(args.flatMap((value, i) => value === undefined ? [] : [[names[i], value]]))) : null;
  // Copied at once, because the code may change these values later. A call that returns nothing answers null.
  const settle = outcome => {
    if (given !== null && (!('result' in outcome) || jsonValue(outcome.result))) Object.assign(entry, { input: JSON.parse(given), outcome: JSON.parse(JSON.stringify(outcome)) });
  };
  const answered = value => { settle({ status: 'returned', result: value === undefined ? null : value }); return value; };
  const threw = error => {
    const code = domainCode(error, domainErrors);
    if (code) settle({ status: 'domain-error', error: { code } });
    throw error;
  };
  let result;
  try { result = Reflect.apply(target, self, args); } catch (error) { return threw(error); }
  if (!(result instanceof Promise)) return answered(result);
  const reply = result.then(answered, threw);
  return adapter ? awaited(reply) : reply;
} });
const seenCalls = () => {
  if (missed || !calls) return null;
  const small = list => JSON.stringify(list).length <= CALL_BYTES;
  const names = calls.map(({ module, operation }) => ({ module, operation }));
  return small(calls) ? calls : small(names) ? names : null;
};
const done = given => {
  // Code can catch a refused call, or go on without waiting for a reply. What it returns then is not its real answer.
  const outcome = refused ? { status: 'refused', error: { code: 'isolation-refused', reason: 'The code tried to reach the network, files or processes.' } }
    : pending.size || readEarly ? { status: 'unknown', error: { code: 'effect-not-awaited', reason: 'The code did not wait for a resource call.' } } : given;
  process.send({ done: outcome, ...(calls ? { calls: seenCalls() } : {}) }, () => { if (!keep) process.exit(0); });
};
process.on('message', async message => {
  if (message.reply) {
    const entry = pending.get(message.reply.id);
    pending.delete(message.reply.id);
    if (!entry) return;
    if (message.reply.ok) entry.resolve(message.reply.value);
    else entry.reject(Object.assign(new Error(message.reply.message), { code: message.reply.code }));
    return;
  }
  const { url, name, args, adapters, pins, links, root, domain, undefinedResult, clockShiftMs, watch } = message.start;
  keep = message.start.keep === true;
  if (!started && clockShiftMs) moveClock(clockShiftMs);
  if (!started) Object.defineProperty(globalThis, '__pddEffect', { value: effect });
  if (!started) Object.defineProperty(globalThis, '__pddRecorded', { value: recorded });
  calls = watch ? [] : null;
  domainErrors = domain;
  const wrapped = new Map();
  // A process that is kept for a whole scenario loads its files once, so its memory lasts from step to step.
  if (!started) registerHooks({
    resolve(specifier, context, next) {
      if (context.parentURL?.startsWith('pdd-call:')) return { url: specifier, shortCircuit: true };
      // The plan already resolved this import, including names without an extension and mapped aliases.
      const linked = links[context.parentURL]?.[specifier];
      const found = linked ? { url: linked, shortCircuit: true } : next(specifier, context);
      const adapter = Object.hasOwn(adapters, found.url);
      const target = adapter ? { url: 'pdd-adapter:' + encodeURIComponent(found.url), shortCircuit: true } : found;
      const id = watch?.imports[context.parentURL]?.[specifier];
      if (id === undefined) return target;
      // A CommonJS caller gets the module itself, so its calls are not seen.
      if (context.conditions?.includes('require')) { missed = true; return target; }
      const url = 'pdd-call:' + encodeURIComponent(target.url);
      wrapped.set(url, { url: target.url, id, adapter });
      return { url, shortCircuit: true };
    },
    load(target, context, next) {
      if (wrapped.has(target)) {
        // The same module, with each function the batch calls recorded. Its own names win over those of the star export.
        const { url, id, adapter } = wrapped.get(target);
        const { functions, hasDefault } = watch.modules[id];
        const wrap = name => 'globalThis.__pddRecorded(' + [id, name, functions[name], adapter].map(item => JSON.stringify(item)).join(', ') + ', real[' + JSON.stringify(name) + '])';
        const source = ['import * as real from ' + JSON.stringify(url) + ';', 'export * from ' + JSON.stringify(url) + ';',
          ...Object.keys(functions).map((name, i) => 'const call' + i + ' = ' + wrap(name) + '; export { call' + i + ' as ' + name + ' };'),
          Object.hasOwn(functions, 'default') ? '' : hasDefault ? 'export { default } from ' + JSON.stringify(url) + ';' : 'const none = real.default; export { none as default };'].join('\n');
        return { format: 'module', source, shortCircuit: true };
      }
      if (target.startsWith('pdd-adapter:')) {
        const adapter = adapters[decodeURIComponent(target.slice('pdd-adapter:'.length))];
        const source = adapter.names.map(item => 'export const ' + item + ' = (...args) => globalThis.__pddEffect(' +
          JSON.stringify(adapter.resource) + ', ' + JSON.stringify(item) + ', args);').join('\n');
        return { format: 'module', source, shortCircuit: true };
      }
      const loaded = next(target, context);
      if (target.startsWith('file:') && !target.includes('/node_modules/')) {
        const bytes = typeof loaded.source === 'string' ? Buffer.from(loaded.source) : Buffer.from(loaded.source ?? []);
        if (!Object.hasOwn(pins, target) || pins[target] !== createHash('sha256').update(bytes).digest('hex')) {
          const error = new Error('unpinned');
          error.code = 'ERR_PDD_UNPINNED';
          error.changed = Object.hasOwn(pins, target);
          error.url = target;
          throw error;
        }
      }
      return loaded;
    },
  });
  started = true;
  let mod;
  try { mod = await import(url); }
  catch (error) {
    if (error?.code === 'ERR_PDD_UNPINNED') return done({ status: 'refused', error: error.changed ? { code: 'source-changed', reason: 'A file it loads does not match the plan.' }
      : { code: 'not-local-code', reason: 'It loads a file that the plan does not run as code. If that file is already a prompt, local code cannot call it yet.' } });
    return done({ status: 'unavailable', error: { code: 'load-failed', reason: 'The module did not load.' } });
  }
  if (typeof mod[name] !== 'function') return done({ status: 'refused', error: { code: 'export-missing', reason: 'The module does not export this function.' } });
  try {
    let result = await mod[name](...args.map(item => item[0]));
    if (result === undefined) {
      if (undefinedResult !== 'null') return done({ status: 'unknown', error: { code: 'result-undefined', reason: 'The code returned undefined, and this operation does not declare it as null.' } });
      result = null;
    }
    if (!jsonValue(result)) return done({ status: 'unknown', error: { code: 'result-invalid', reason: 'The result is not a JSON value.' } });
    return done({ status: 'returned', result });
  } catch (error) {
    const code = domainCode(error, domain);
    if (code) return done({ status: 'domain-error', error: { code } });
    if (error?.code === 'ERR_PDD_OFFLINE' || error?.code === 'ERR_ACCESS_DENIED') {
      return done({ status: 'refused', error: { code: 'isolation-refused', reason: 'The code tried to reach the network, files or processes.' } });
    }
    if (error?.code === 'ERR_PDD_EFFECT') return done({ status: 'refused', error: { code: error.effectCode ?? 'effect-refused', reason: 'A resource call was refused.' } });
    return done({ status: 'unavailable', error: { code: 'code-error', reason: 'The code threw ' + (typeof error?.name === 'string' ? error.name : 'a value') + ' that is not a domain error.' } });
  }
});
`;

// ---------------------------------------------------------------------------
// createCodeExecutor
// ---------------------------------------------------------------------------

/**
 * Runs declared code routes from `resolveHybrid`. `openScenario()` gives fresh resources for one
 * scenario; its `call()` never retries and never switches routes.
 */
export function createCodeExecutor({ root, hybrid, resources = {}, limits: given = {}, onSpawn, trace = false } = {}) {
  const limits = { ...DEFAULT_LIMITS, ...given };
  // Node resolves modules by their real path, so pins and adapters are keyed by it too.
  const rootDir = realpathSync(resolve(root));
  const rootUrl = pathToFileURL(rootDir + '/').href;
  const isolation = isolationLevel();
  const links = Object.fromEntries(Object.entries(hybrid.links ?? {}).map(([file, names]) => [pathToFileURL(join(rootDir, file)).href,
    Object.fromEntries(Object.entries(names).map(([name, to]) => [name, pathToFileURL(join(rootDir, to)).href]))]));

  function check(route) {
    if (!isolation) return fault('refused', 'isolation-unavailable', 'This Node cannot run code with the permission model, so the code route is off.');
    for (const pin of route.pins) {
      const bytes = readBytes(rootDir, pin.path);
      if (!bytes || sha256(bytes) !== pin.sha256) return fault('refused', 'source-changed', `${pin.path} does not match the plan.`);
    }
    for (const input of hybrid.build_inputs ?? []) {
      const bytes = readBytes(rootDir, input.path);
      if (!bytes || sha256(bytes) !== input.sha256) return fault('refused', 'source-changed', `${input.path} does not match the plan.`);
    }
    for (const name of route.resources) {
      const meta = hybrid.resources.find(item => item.resource === name);
      if (!meta || !resources[name] || resourceDigest(rootDir, name, resources[name]) !== meta.digest) {
        return fault('refused', 'resource-changed', `Resource ${name} does not match the approved binding.`);
      }
    }
    return null;
  }

  /**
   * Local capture only (#4268): `keepProcess` runs every call of the scenario in one process, so what the code keeps
   * in memory lasts between steps, as in the real program. `clockShiftMs` moves the clock of the code and its
   * databases ahead.
   */
  async function openScenario({ keepProcess = false, clockShiftMs = 0 } = {}) {
    const worker = keepProcess ? { child: null } : null;
    const open = new Map();
    const opening = new Map();
    // Two calls at the same time share one database.
    const acquire = name => {
      if (!opening.has(name)) opening.set(name, openResource(rootDir, resources[name], clockShiftMs).then(handle => { open.set(name, handle); }));
      return opening.get(name);
    };
    const receipts = [];
    const scenario = {
      receipts,
      async call({ path, operation, input, call_id, depth = 0, signal }) {
        const route = hybrid.routes[`${path}#${operation}`];
        const evidence = { route: 'code', path, operation, call_id, depth, isolation };
        const finish = outcome => ({ outcome, evidence: { ...evidence, ...(route ? { evidence_key: route.evidence_key } : {}), status: outcome.status } });
        if (!route) return finish(fault('refused', 'undeclared-call', `${path}#${operation} is not a declared code route.`));
        if (route.blocked) return finish(fault('refused', route.blocked[0], `${path}#${operation} is blocked: ${route.blocked.join(', ')}.`));
        if (depth > limits.maxDepth) return finish(fault('refused', 'depth-limit', 'The call is nested too deeply.'));
        if (!route.params) return finish(fault('refused', 'input-invalid', 'Its parameters are not plain names, so the input cannot be mapped.'));
        if (!plainObject(input) || !jsonValue(input) || !Object.keys(input).every(key => route.params.includes(key))) {
          return finish(fault('refused', 'input-invalid', 'The input is not a JSON object whose keys are the parameter names.'));
        }
        const problem = check(route);
        if (problem) return finish(problem);
        for (const name of route.resources) if (!open.has(name)) await acquire(name);
        // One entry per parameter, empty when it was left out, so defaults apply and nothing arrives as null.
        const args = route.params.map(name => (Object.hasOwn(input, name) ? [input[name]] : []));
        while (args.length && !args.at(-1).length) args.pop();
        const adapters = {};
        for (const [file, resource] of Object.entries(route.adapters)) {
          adapters[pathToFileURL(join(rootDir, file)).href] = { resource, names: adapterExports(rootDir, file) };
        }
        const pins = Object.fromEntries(route.pins.map(pin => [pathToFileURL(join(rootDir, pin.path)).href, pin.sha256]));
        // Case capture only: the imports whose calls are recorded, by file and by the module they load.
        const watch = route.watch && { modules: route.watch.modules,
          imports: Object.fromEntries(Object.entries(route.watch.imports).map(([file, names]) => [pathToFileURL(join(rootDir, file)).href, names])) };
        let calls = null;
        const run = await runChild({
          start: {
            url: pathToFileURL(join(rootDir, route.file)).href, name: operation, args,
            adapters, pins, links, root: rootUrl, domain: route.domain_errors, undefinedResult: route.undefined_result,
            keep: keepProcess, clockShiftMs, ...(watch ? { watch } : {}),
          },
        }, { route, open, receipts, call_id, signal, worker, onCalls: list => { calls = list; } });
        return { ...finish(run), ...(watch ? { calls } : {}) };
      },
      // Local capture only (#4268): the tables of each named resource as they are now.
      async snapshot(names) {
        const out = {};
        for (const name of names) {
          if (!resources[name]) continue;
          if (!open.has(name)) open.set(name, await openResource(rootDir, resources[name], clockShiftMs));
          out[name] = { tables: dumpTables(open.get(name).db) };
        }
        return out;
      },
      close() {
        try { worker?.child?.kill('SIGKILL'); } catch { /* gone */ }
        for (const handle of open.values()) handle.close();
        open.clear();
        opening.clear();
      },
    };
    return scenario;
  }

  function runChild(message, { route, open, receipts, call_id, signal, worker, onCalls }) {
    return new Promise(resolvePromise => {
      let settled = false;
      let wrote = false;
      let effects = 0;
      const flags = ['--permission', '--allow-fs-read=' + rootDir];
      if (route.file.endsWith('.ts') && !process.features?.typescript) flags.push('--experimental-strip-types');
      const kept = worker?.child;
      const child = kept ?? spawn(process.execPath, [...flags, '-e', CHILD], {
        cwd: rootDir, env: {}, stdio: ['ignore', 'ignore', 'pipe', 'ipc'], serialization: 'json',
      });
      if (worker) worker.child = child;
      if (!kept) {
        onSpawn?.({ path: route.module, operation: message.start.name });
        child.stderr.on('data', () => {});
        // A kept process can fail between two calls, when no call is listening.
        child.on('error', () => {});
      }
      let size = 0;
      const finish = outcome => {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        signal?.removeEventListener('abort', onAbort);
        child.off('error', onError).off('close', onClose).off('message', onMessage);
        if (!worker || !['returned', 'domain-error'].includes(outcome.status)) try { child.kill('SIGKILL'); } catch { /* gone */ }
        resolvePromise(outcome);
      };
      // An unknown end after a write is never retried: the write may have happened.
      const uncertain = code => wrote
        ? { ...fault('unknown', 'uncertain-effect', 'It stopped after a write, so the write may have happened. It is not retried.'), retry: false, cause: code }
        : { ...fault('unknown', code, 'The code did not finish.'), retry: false };
      const timer = setTimeout(() => finish(uncertain('timeout')), limits.timeMs);
      const onAbort = () => finish(wrote ? uncertain('cancelled') : fault('cancelled', 'cancelled', 'The run was cancelled.'));
      const onError = () => finish(fault('unavailable', 'executor-failed', 'The code process could not start.'));
      const onClose = () => finish(uncertain('executor-exited'));
      if (signal?.aborted) return onAbort();
      if (kept && !kept.connected) return onClose();
      signal?.addEventListener('abort', onAbort, { once: true });
      child.on('error', onError);
      child.on('close', onClose);
      child.on('message', onMessage);
      function onMessage(reply) {
        size += Buffer.byteLength(stringifyJson(reply));
        if (size > limits.outputBytes) return finish(uncertain('output-limit'));
        if (plainObject(reply?.done)) {
          onCalls(Array.isArray(reply.calls) ? reply.calls : null);
          return finish(reply.done);
        }
        if (!plainObject(reply?.effect)) return finish(fault('unknown', 'executor-reply-malformed', 'The code process wrote a malformed message.'));
        const { id, resource, op, args } = reply.effect;
        const answer = (value, error) => { if (!settled) child.send({ reply: error ? { id, ok: false, code: 'ERR_PDD_EFFECT', message: error } : { id, ok: true, value } }); };
        effects += 1;
        if (effects > limits.effects) return answer(null, 'effect-limit');
        if (!route.resources.includes(resource) || !ADAPTER_OPS.has(op) || !Array.isArray(args) || typeof args[0] !== 'string' || args.length > 2) {
          receipts.push({ call_id, resource, op, ok: false, code: 'undeclared-effect' });
          return answer(null, 'undeclared-effect');
        }
        const config = resources[resource];
        const meta = hybrid.resources.find(item => item.resource === resource);
        const [sql, params = []] = args;
        const write = !/^(?:select|with|values)\b/i.test(sql.replace(/^(?:\s+|--[^\n]*(?:\n|$)|\/\*[\s\S]*?\*\/)+/, ''));
        const list = Array.isArray(params) ? params : [params];
        const receipt = { call_id, binding_id: meta.binding_id, op, access: write ? 'write' : 'read', statement: sha256(sql).slice(0, 16),
          ...(trace ? { args: list } : {}) };
        if (write && !(config.grants ?? ['read']).includes('write')) {
          receipts.push({ ...receipt, ok: false, code: 'grant-denied' });
          return answer(null, 'grant-denied');
        }
        try {
          const { db } = open.get(resource);
          const statement = db.prepare(sql);
          // SQLite knows whether a statement gives rows. `insert ... returning` does, and `with ... delete` does not.
          if (!statement.columns().length) {
            const info = statement.run(...list);
            wrote = true;
            const value = { changes: Number(info.changes) };
            receipts.push({ ...receipt, access: 'write', ok: true, changes: value.changes, ...(trace ? { result: value } : {}) });
            return answer(value);
          }
          const total = () => db.prepare('select total_changes() as n').get().n;
          const before = total();
          const rows = statement.all(...list).map(row => ({ ...row }));
          const changes = total() - before;
          if (write || changes) wrote = true;
          const value = op === 'get' ? rows[0] ?? null : rows;
          receipts.push({ ...receipt, ...(changes ? { access: 'write', changes } : {}), ok: true, rows: rows.length, ...(trace ? { result: value } : {}) });
          return answer(value);
        } catch (error) {
          const code = /readonly database/.test(error?.message) ? 'grant-denied' : 'statement-failed';
          receipts.push({ ...receipt, ok: false, code });
          return answer(null, code);
        }
      }
      child.send(message);
    });
  }

  return { isolation, openScenario, check: key => (hybrid.routes[key] ? check(hybrid.routes[key]) : fault('refused', 'undeclared-call', `${key} is not a declared code route.`)) };
}

// The functions an adapter module exports. Each becomes a stub; the host answers only query, all, get and run.
// Other exports are left out: a stub would silently replace a constant, so code that imports one does not load.
function adapterExports(root, file) {
  const text = readBytes(root, file)?.toString('utf8') ?? '';
  const names = [...text.matchAll(/export\s+(?:async\s+)?function\s*\*?\s*([A-Za-z_$][\w$]*)/g)].map(match => match[1]);
  for (const [, name, value] of text.matchAll(/export\s+(?:const|let)\s+([A-Za-z_$][\w$]*)[^=\n]*=\s*([^\n]*)/g)) {
    if (ADAPTER_OPS.has(name) || /^(?:async\b|function\b|\(|<|[A-Za-z_$][\w$]*\s*=>)/.test(value)) names.push(name);
  }
  return [...new Set(names)].sort();
}

/** Read a hybrid resources file: `{ "<name>": { kind, adapter, grants?, seed? | database? | url? } }`. */
export function loadResources(root, path) {
  const bytes = readBytes(root, path);
  if (!bytes) return {};
  const value = parseJson(bytes.toString('utf8'));
  return plainObject(value) ? value : {};
}

