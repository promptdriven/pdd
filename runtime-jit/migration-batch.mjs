// Prompt: prompts/cli/migration-batch.prompt.md

// generatePromptBatch: turn one batch of a pdd.migration-plan.v1 plan into a staged candidate
// prompt, Story and prompt-runtime.program-scenario.v1 tests per module (#4137). Every test step
// comes from a frozen pdd.case-inventory.v1 record (#4262). The provider writes prose from the
// code and its interfaces; it never sees a case, an expected value or a test file.

import { createHash, randomBytes } from 'node:crypto';
import { existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, relative } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { parseJson, stringifyJson } from './module-host.mjs';
import { expandScenario } from './operations.mjs';

export const BATCH_SCHEMA = 'pdd.migration-batch.v1';
export const PLAN_SCHEMA = 'pdd.migration-plan.v1';
export const SCENARIO_SCHEMA = 'prompt-runtime.program-scenario.v1';
export const GENERATOR_VERSION = 'migration-batch/5';
export const STAGE_ROOT = '.pdd/migrate/staged';
export const REVISION_ROOT = '.pdd/migrate/revisions';
export const LOCAL_COMPARISON_ROOT = '.pdd/local-comparison';
export const LOCAL_COMPARISON_SCHEMA = 'pdd.local-comparison.v1';

export const CASES_SCHEMA = 'pdd.case-inventory.v1';
export const CASE_ORIGINS = Object.freeze(['existing-test', 'contract', 'request', 'reviewed', 'challenge']);

// Where a test counts its calls to a port whose answer changes from call to call.
const CALL_COUNTS = 'pdd_call_counts';
// Where a test logs calls that the original code never made in its case. The call check then fails.
const UNEXPECTED_CALLS = 'pdd_unexpected_calls';
// The runtime accepts this many recorded answers per port.
const MAX_ANSWERS = 1000;

export const DEFAULT_LIMITS = Object.freeze({
  max_attempts: 2,
});

const SCENARIO_DIRS = ['test/runtime', 'tests/runtime', 'tests'];
const KEBAB = /^[a-z0-9]+(?:-[a-z0-9]+)*$/;
const IDENT = /^[A-Za-z_$][\w$]*$/;
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const plainObject = value => value !== null && typeof value === 'object' &&
  [null, Object.prototype].includes(Object.getPrototypeOf(value));
const hasReference = value => Array.isArray(value) ? value.some(hasReference)
  : plainObject(value) && Object.entries(value).some(([key, item]) => key.startsWith('$') || hasReference(item));
const byString = (a, b) => (a > b) - (a < b);

function diag(code, message, extra = {}) {
  return { code, message, ...extra };
}

/** The prompt path a module moves to: `prompts/` + its path without extension and a leading `src/`. */
export function targetPrompt(moduleId) {
  const stem = moduleId.replace(/\.(?:[cm]?[jt]sx?)$/, '').replace(/^src\//, '').replace(/\/index$/, '');
  return `prompts/${stem}.prompt.md`;
}

/** A Story and test slug: the prompt stem with `/` turned into `-`. */
export function slugFor(entryPath) {
  return entryPath.replace(/^prompts\//, '').replace(/\.prompt\.md$/, '').replaceAll('/', '-').toLowerCase()
    .replace(/[^a-z0-9-]+/g, '-').replace(/^-+|-+$/g, '') || 'module';
}

function readText(root, path) {
  try {
    const full = join(root, path);
    if (!lstatSync(full).isFile()) return null;
    return readFileSync(full, 'utf8');
  } catch {
    return null;
  }
}

function scenarioDir(root) {
  return SCENARIO_DIRS.slice(0, 2).find(dir => existsSync(join(root, dir))) ?? 'tests/runtime';
}

// Simple parameter names, or null when the list has destructuring or rest parameters.
function paramNames(signature) {
  if (signature == null || signature.trim() === '') return [];
  const names = [];
  for (const raw of signature.split(',')) {
    const name = raw.split('=')[0].split(':')[0].replace(/\?$/, '').trim();
    if (!IDENT.test(name)) return null;
    names.push(name);
  }
  return names;
}

// Repository files read on demand, so an approved test can resolve a shared `$seed` world.
class RepoFiles extends Map {
  constructor(root) { super(); this.root = root; }
  load(path) {
    if (typeof path !== 'string' || super.has(path) || path.startsWith('/') || path.split('/').includes('..')) return;
    const text = readText(this.root, path);
    if (text != null) super.set(path, Buffer.from(text));
  }
  has(path) { this.load(path); return super.has(path); }
  get(path) { this.load(path); return super.get(path); }
}

/**
 * Steps of approved scenarios in the repo, keyed by `entry_path#operation`, each with its
 * scenario's starting world. `unresolved` lists files that could not be expanded.
 */
function approvedSteps(root) {
  const out = new Map();
  const unresolved = [];
  const seen = new Set();
  const files = new RepoFiles(root);
  const walk = dir => {
    let entries;
    try { entries = readdirSync(join(root, dir), { withFileTypes: true }); } catch { return; }
    for (const entry of entries.sort((a, b) => byString(a.name, b.name))) {
      const path = `${dir}/${entry.name}`;
      if (entry.isDirectory() && !entry.name.startsWith('.')) walk(path);
      else if (entry.isFile() && path.endsWith('.json') && !path.includes('/client-jit/') && !seen.has(path)) {
        seen.add(path);
        const text = readText(root, path) ?? '';
        let scenario = null;
        try { scenario = expandScenario(parseJson(text), path, files); } catch (error) {
          unresolved.push({ path, text, reason: error?.message ?? String(error) });
          continue;
        }
        for (const [index, step] of (scenario?.steps ?? []).entries()) {
          if (!plainObject(step) || typeof step.entry_path !== 'string' || typeof step.operation !== 'string') continue;
          const before = scenario.steps.slice(0, index).map(earlier => [earlier?.operation, earlier?.input]);
          const key = `${step.entry_path}#${step.operation}`;
          if (!out.has(key)) out.set(key, []);
          // A generated test's call counters and call log are not part of its starting state.
          const world = plainObject(scenario.initial_world) ? { ...scenario.initial_world } : scenario.initial_world;
          if (plainObject(world)) { delete world[CALL_COUNTS]; delete world[UNEXPECTED_CALLS]; }
          out.get(key).push({ path, step, before, world, simulation: scenario.simulation });
        }
      }
    }
  };
  for (const dir of SCENARIO_DIRS) walk(dir);
  return { steps: out, unresolved };
}

// One JSON pointer into a value. `''` and `'/'` mean the whole value.
function pointer(value, path) {
  if (path === '' || path === '/') return { found: true, value };
  if (typeof path !== 'string' || !path.startsWith('/')) return { found: false };
  let current = value;
  for (const raw of path.slice(1).split('/')) {
    const key = raw.replaceAll('~1', '/').replaceAll('~0', '~');
    const ok = Array.isArray(current) ? /^(?:0|[1-9]\d*)$/.test(key) && Number(key) < current.length
      : plainObject(current) && Object.hasOwn(current, key);
    if (!ok) return { found: false };
    current = current[key];
  }
  return { found: true, value: current };
}

// The value a check reads. `/body#json:/total` reads `/total` inside the JSON text at `/body`.
function checked(value, check) {
  const [path, inside = check.json_path] = check.path.split('#json:');
  const got = pointer(value, path);
  if (inside === undefined || !got.found) return got;
  try { return pointer(parseJson(got.value), inside); } catch { return { found: false }; }
}

const OPERATOR_NAMES = { '=': 'equals', '==': 'equals', '!=': 'not_equals', '>=': 'at_least', gte: 'at_least', '<=': 'at_most', lte: 'at_most', '<': 'lt', '>': 'gt' };
const numbers = (a, b) => typeof a === 'number' && typeof b === 'number';
const COMPARE = {
  equals: (a, b) => isDeepStrictEqual(a, b),
  not_equals: (a, b) => !isDeepStrictEqual(a, b),
  one_of: (a, b) => Array.isArray(b) && b.some(item => isDeepStrictEqual(a, item)),
  at_least: (a, b) => numbers(a, b) && a >= b,
  at_most: (a, b) => numbers(a, b) && a <= b,
  lt: (a, b) => numbers(a, b) && a < b,
  gt: (a, b) => numbers(a, b) && a > b,
};

/**
 * Evaluates one approved check against a captured outcome. Returns null when the check is about
 * something the case did not capture (world, calls, other operators), else whether they agree and
 * what the case saw at that place.
 */
export function checkOutcome(check, outcome) {
  if (!plainObject(check)) return null;
  const op = OPERATOR_NAMES[check.op] ?? check.op;
  const error = outcome.status === 'domain-error';
  if (op === 'exists' && check.target === 'result' && typeof check.path === 'string') {
    const got = error ? { found: false } : checked(outcome.result, check);
    return { agree: got.found === (check.value ?? true), observed: { target: 'result', path: check.path, ...(got.found ? { value: got.value } : { missing: true }) } };
  }
  const compare = Object.hasOwn(COMPARE, op) ? COMPARE[op] : null;
  if (!compare) return null;
  if (check.target === 'result' && typeof check.path === 'string') {
    if (error) return { agree: false, observed: { target: 'error', path: '/code', value: outcome.error.code } };
    const got = checked(outcome.result, check);
    return got.found ? { agree: compare(got.value, check.value), observed: { target: 'result', path: check.path, value: got.value } }
      : { agree: op === 'not_equals', observed: { target: 'result', path: check.path, missing: true } };
  }
  if (check.target === 'error' && check.path === '/code') {
    if (!error) return { agree: false, observed: { target: 'result', path: '', value: outcome.result } };
    return { agree: compare(outcome.error.code, check.value), observed: { target: 'error', path: '/code', value: outcome.error.code } };
  }
  return null;
}

/** The outcome a list of `equals` checks fixes, or null when it is not complete. */
export function completeOutcome(checks) {
  if (!Array.isArray(checks) || !checks.length) return null;
  const outcome = {};
  for (const check of checks) {
    if (!plainObject(check) || check.op !== 'equals') return null;
    if (check.target === 'result' && (check.path === '' || check.path === '/')) outcome.expected = check.value;
    else if (check.target === 'error' && check.path === '/code' && typeof check.value === 'string') {
      outcome.expected_error = { code: check.value };
    } else return null;
  }
  return Object.hasOwn(outcome, 'expected') === Object.hasOwn(outcome, 'expected_error') ? null : outcome;
}

function outcomeChecks(outcome, criterion) {
  if (outcome.status === 'domain-error') {
    return [{ criterion_id: criterion, target: 'error', path: '/code', op: 'equals', value: outcome.error.code }];
  }
  return [{ criterion_id: criterion, target: 'result', path: '', op: 'equals', value: outcome.result }];
}

const validOutcome = outcome => plainObject(outcome) && (
  (outcome.status === 'returned' && Object.keys(outcome).length === 2 && Object.hasOwn(outcome, 'result')) ||
  (outcome.status === 'domain-error' && Object.keys(outcome).length === 2 && plainObject(outcome.error) &&
    typeof outcome.error.code === 'string' && Object.keys(outcome.error).length === 1));

const validEffects = effects => Array.isArray(effects) && effects.every(e => plainObject(e) &&
  typeof e.resource === 'string' && ['read', 'write'].includes(e.access) && Number.isInteger(e.count) && e.count >= 0);

// Optional richer evidence (#4268): each resource call in order, and the resources after the case.
const isJson = value => value === null || ['string', 'boolean'].includes(typeof value) ||
  (typeof value === 'number' && Number.isFinite(value)) || typeof value === 'bigint' ||
  (Array.isArray(value) && value.every(isJson)) || (plainObject(value) && Object.values(value).every(isJson));
const validTrace = trace => Array.isArray(trace) && trace.every(e => plainObject(e) &&
  Object.keys(e).every(key => ['resource', 'access', 'args', 'result'].includes(key)) &&
  typeof e.resource === 'string' && ['read', 'write'].includes(e.access) && Array.isArray(e.args) && isJson(e.args) &&
  (!Object.hasOwn(e, 'result') || isJson(e.result)));
// Calls to code outside the batch, in order. A call whose values are not plain JSON has only its name.
const validCalls = calls => Array.isArray(calls) && calls.every(e => plainObject(e) &&
  Object.keys(e).every(key => ['module', 'operation', 'input', 'outcome'].includes(key)) &&
  typeof e.module === 'string' && typeof e.operation === 'string' && Object.hasOwn(e, 'input') === Object.hasOwn(e, 'outcome') &&
  (!Object.hasOwn(e, 'input') || (plainObject(e.input) && isJson(e.input) && validOutcome(e.outcome) && isJson(e.outcome))));
const validResources = resources => Array.isArray(resources) && resources.every(r => plainObject(r) && typeof r.resource === 'string' && isJson(r));

/** The ID of a frozen case inventory: the sha256 of the record without `inventory_id`. */
export function inventoryId(record) {
  const { inventory_id: _ignored, ...rest } = record;
  return `cases:${sha256(stringifyJson(rest))}`;
}

/**
 * Checks a pdd.case-inventory.v1 record against one batch of a plan. Returns the problems as
 * diagnostics; an empty list means the cases can ground the batch's tests.
 */
export function checkCaseInventory(record, { plan, batch }) {
  const out = [];
  const bad = (message, extra) => out.push(diag('cases-invalid', message, extra));
  if (!plainObject(record) || record.schema !== CASES_SCHEMA || !Array.isArray(record.cases) || !Array.isArray(record.sources)) {
    return [diag('cases-invalid', `The cases are not a ${CASES_SCHEMA} record.`)];
  }
  if (record.inventory_id !== inventoryId(record)) {
    return [diag('cases-invalid', 'The case inventory was changed after it was frozen. Capture it again.')];
  }
  if (record.plan_id !== plan.plan_id || record.batch !== batch.id || record.batch_key !== batch.key) {
    return [diag('cases-stale', `The cases were frozen for another plan or batch, not ${batch.id} of ${plan.plan_id}. Capture them again.`)];
  }
  const modules = new Map(batch.modules.map(id => [id, plan.modules.find(m => m.id === id)]));
  const ids = new Set();
  const inputs = new Map();
  let challenge = false;
  for (const c of record.cases) {
    const where = { case: c?.case_id };
    if (!plainObject(c) || !KEBAB.test(c.case_id ?? '') || ids.has(c.case_id)) { bad('A case has a missing, duplicate or non-kebab-case case_id.', where); continue; }
    ids.add(c.case_id);
    const module = modules.get(c.module);
    if (!module) { bad(`Case ${c.case_id} names ${c.module}, which is not in ${batch.id}.`, where); continue; }
    if (!CASE_ORIGINS.includes(c.origin) || typeof c.ref !== 'string' || typeof c.summary !== 'string' || !c.summary.trim() ||
      typeof c.held_out !== 'boolean' || !plainObject(c.initial_world) || !Array.isArray(c.resources)) {
      bad(`Case ${c.case_id} needs an origin, ref, summary, held_out flag, initial_world and resources list.`, where);
      continue;
    }
    if (c.final_resources !== undefined && !validResources(c.final_resources)) {
      bad(`Case ${c.case_id} has malformed final_resources. Use the same { resource, ... } shape as resources.`, where);
    }
    if (!Number.isInteger(c.runs) || c.runs < 2) {
      out.push(diag('unconfirmed-case', `Case ${c.case_id} ran ${c.runs ?? 0} time(s). It needs two identical runs from a clean state.`, where));
    }
    if (!Array.isArray(c.steps) || !c.steps.length) { bad(`Case ${c.case_id} has no steps.`, where); continue; }
    const stepIds = new Set();
    for (const step of c.steps) {
      const exported = module.exports.find(x => x.name === step?.operation);
      const names = paramNames(exported?.signature);
      if (!plainObject(step) || !KEBAB.test(step.step_id ?? '') || stepIds.has(step.step_id) || !exported) {
        bad(`A step of case ${c.case_id} has a bad step_id or names an operation ${c.module} does not export.`, where);
        continue;
      }
      stepIds.add(step.step_id);
      if (!plainObject(step.input) || hasReference(step.input) || (names && !Object.keys(step.input).every(k => names.includes(k)))) {
        bad(`Step ${step.step_id} of case ${c.case_id} needs a literal input whose keys are the parameter names.`, where);
      }
      if (!validOutcome(step.outcome)) {
        bad(`Step ${step.step_id} of case ${c.case_id} needs a whole outcome: a returned result or a domain error code. Partial checks cannot ground a migration.`, where);
      }
      if (step.effects !== undefined && !validEffects(step.effects)) bad(`Step ${step.step_id} of case ${c.case_id} has malformed effects.`, where);
      if (step.trace !== undefined && !validTrace(step.trace)) {
        bad(`Step ${step.step_id} of case ${c.case_id} has a malformed trace. Each entry needs resource, access read or write, args as a JSON array, and an optional JSON result.`, where);
      }
      if (step.calls !== undefined && !validCalls(step.calls)) {
        bad(`Step ${step.step_id} of case ${c.case_id} has malformed calls. Each entry needs module and operation, and either both input and a whole outcome or neither.`, where);
      }
      if (c.resources.length && step.effects === undefined) {
        out.push(diag('missing-effect-observation', `Case ${c.case_id} uses ${c.resources.map(r => r?.resource).join(', ')}, but step ${step.step_id} records no reads or writes.`, where));
      }
      const key = `${c.module}#${step.operation}`;
      if (!inputs.has(key)) inputs.set(key, new Set());
      inputs.get(key).add(stringifyJson([c.initial_world, c.resources, step.input]));
    }
    if (c.origin === 'challenge' && c.held_out) challenge = true;
  }
  for (const [id, module] of modules) {
    for (const op of module.operations) {
      const seen = inputs.get(op)?.size ?? 0;
      if (!seen) out.push(diag('missing-case', `${op} has no frozen case.`, { module: id, operation: op.split('#').pop() }));
      else if (seen < 2) {
        out.push(diag('thin-coverage', `${op} is checked from only one starting state and input. Add a second case, such as a boundary or a failure.`, { module: id, operation: op.split('#').pop() }));
      }
    }
  }
  if (!challenge) out.push(diag('missing-challenge', `${batch.id} has no held-out challenge case, so a prompt written to pass the visible cases could not be caught.`));
  return out;
}

/**
 * The functions a batch calls in code outside it, each with the port name a prompt lists it under:
 * `pricing.quote` for `quote` of `src/pricing.js`. Two modules with the same file name use their whole path.
 */
function batchPorts(plan, batch) {
  const prompts = new Set((batch.contract_refs ?? []).filter(ref => ref.route === 'prompt').map(ref => ref.module));
  const found = new Map();
  for (const edge of plan.edges ?? []) {
    if (!edge.required || !batch.modules.includes(edge.from) || batch.modules.includes(edge.to) || prompts.has(edge.to)) continue;
    const functions = (plan.modules.find(m => m.id === edge.to)?.exports ?? []).filter(x => x.kind === 'function').map(x => x.name);
    if (!found.has(edge.to)) found.set(edge.to, new Set());
    for (const name of functions) if (edge.names.includes(name) || edge.names.includes('*')) found.get(edge.to).add(name);
  }
  const short = id => slugFor(`prompts/${targetPrompt(id).split('/').at(-1)}`);
  const all = [...found.keys()].map(short);
  return [...found].sort(([a], [b]) => byString(a, b)).flatMap(([module, names]) => {
    const stem = all.filter(name => name === short(module)).length > 1 ? slugFor(targetPrompt(module)) : short(module);
    return [...names].sort(byString).map(operation => ({ port: `${stem}.${operation}`, module, operation }));
  });
}

// The names listed under `## External ports` of a prompt.
function externalPorts(prompt) {
  const names = new Set();
  let inside = false;
  for (const line of prompt.split(/\r?\n/)) {
    if (/^ {0,3}#{1,2}[ \t]/.test(line)) inside = /^ {0,3}##[ \t]+external ports[ \t]*$/i.test(line);
    const item = inside && /^[ \t]*[-*+][ \t]+`([^`]+)`/.exec(line);
    if (item) names.add(item[1].trim());
  }
  return names;
}

/**
 * The answers a test gives when the prompt calls one of `ports`: what the original code got for the same input. A call
 * the original code never made is logged instead. A missing answer would not do: the runtime gives the prompt an error,
 * does not count the call and goes on, so the test could still pass.
 */
function answersFor(ports, c) {
  const simulation = {};
  const counts = {};
  const missing = [];
  let unexpected = false;
  for (const { port, module, operation } of ports) {
    const made = c.steps.flatMap(step => step.calls ?? []).filter(call => call.module === module && call.operation === operation);
    const reason = c.steps.some(step => step.calls === undefined) ? 'its calls were not recorded'
      : made.some(call => !Object.hasOwn(call, 'outcome')) ? 'the values of a call were not recorded'
        : made.length > MAX_ANSWERS ? `it makes more than ${MAX_ANSWERS} calls` : null;
    if (reason) { missing.push({ port, reason }); continue; }
    if (!made.length) {
      simulation[port] = { action: 'port.write', world_pointer: `/${UNEXPECTED_CALLS}`, result_template: { ok: true } };
      unexpected = true;
      continue;
    }
    const rows = made.map(({ input, outcome }) => ({ args: input, result: outcome.status === 'returned' ? outcome.result : { error: { code: outcome.error.code } } }));
    const once = [];
    let changes = false;
    for (const row of rows) {
      const same = once.find(other => isDeepStrictEqual(other.args, row.args));
      if (!same) once.push(row);
      else if (!isDeepStrictEqual(same.result, row.result)) changes = true;
    }
    simulation[port] = { action: 'fixture.lookup', cases: changes ? rows.map((row, i) => ({ call_index: i + 1, ...row })) : once,
      result_template: null, result_value_pointer: '', ...(changes ? { world_pointer: `/${CALL_COUNTS}/${port}` } : {}) };
    if (changes) counts[port] = 0;
  }
  const world = { ...(Object.keys(counts).length ? { [CALL_COUNTS]: counts } : {}), ...(unexpected ? { [UNEXPECTED_CALLS]: [] } : {}) };
  return { simulation, world, missing };
}

/**
 * How often one step calls each port, as the original code did. Without it, a prompt that takes the stock twice, or
 * never, passes on its answer alone. `owners` gives the prompt that lists a port; two owners would need two counts.
 */
function callChecks(ports, simulation, step, owners, criterion) {
  return ports.filter(({ port }) => simulation[port] && owners.get(port)?.length === 1).map(({ port, module, operation }) => ({
    criterion_id: criterion, target: 'calls', op: 'equals',
    path: `/resources/${owners.get(port)[0].split('/').at(-1).replace(/\.prompt\.md$/, '')}-${port.replaceAll('.', '-')}`,
    value: step.calls.filter(call => call.module === module && call.operation === operation).length,
  }));
}

// Whether an approved test's answers are the ones this case would give. Null when it has none to compare.
function sameAnswers(ports, simulation, c) {
  if (!plainObject(simulation)) return null;
  const used = ports.filter(({ port }) => simulation[port]?.action === 'fixture.lookup' || simulation[port]?.world_pointer === `/${UNEXPECTED_CALLS}`);
  if (!used.length) return null;
  const mine = answersFor(used, c);
  return mine.missing.length ? null : used.every(({ port }) => isDeepStrictEqual(simulation[port], mine.simulation[port]));
}

function stageDirFor(root, batchId) {
  const slug = batchId.replace(/^batch:/, '').replace(/[^A-Za-z0-9._-]+/g, '-');
  return { slug, rel: `${STAGE_ROOT}/${slug}`, abs: join(root, STAGE_ROOT, slug) };
}

function readManifest(dir) {
  try { return parseJson(readFileSync(join(dir, 'manifest.json'), 'utf8')); } catch { return null; }
}

// Staged files that a person edited or added: bytes that no longer match the manifest, or a file it does not list.
function editedFiles(dir, manifest) {
  if (!manifest || !Array.isArray(manifest.staged)) return [];
  const files = [...manifest.staged, ...(Array.isArray(manifest.local_comparisons) ? manifest.local_comparisons : [])];
  const known = new Set(['manifest.json', ...files.map(file => file.target)]);
  const added = readdirSync(dir, { recursive: true, withFileTypes: true })
    .filter(entry => entry.isFile() && !entry.name.startsWith('.'))
    .map(entry => relative(dir, join(entry.parentPath, entry.name)).replaceAll('\\', '/')).filter(path => !known.has(path));
  return [...files.filter(file => {
    try { return sha256(readFileSync(join(dir, file.target))) !== file.sha256; } catch { return true; }
  }).map(file => file.target), ...added.sort(byString)];
}

function pinCheck(root, plan, moduleIds) {
  const changed = [];
  for (const id of moduleIds) {
    const record = plan.modules.find(m => m.id === id);
    for (const file of record?.files ?? []) {
      const text = readText(root, file.path);
      if (text == null || sha256(Buffer.from(text)) !== file.sha256) changed.push(file.path);
    }
  }
  return changed.sort(byString);
}

function result(base, status, extra = {}) {
  return { schema: BATCH_SCHEMA, ...base, status, ok: status === 'staged' || status === 'reused', ...extra };
}

/**
 * Generates the staged candidate for one batch.
 *
 * @param {object} options
 * @param {string} options.root repository root
 * @param {object} options.plan a pdd.migration-plan.v1 record
 * @param {string} options.batch batch ID from the plan
 * @param {object} options.cases a frozen pdd.case-inventory.v1 record for this batch (#4262)
 * @param {(call: {request: object, signal?: AbortSignal, attempt: number}) => Promise<object>} options.provider
 * @param {AbortSignal} [options.signal]
 * @param {object} [options.limits]
 */
export async function generatePromptBatch({ root, plan, batch: batchId, cases, provider, signal, limits: given = {} }) {
  const limits = { ...DEFAULT_LIMITS, ...given };
  const base = { plan_id: plan?.plan_id ?? null, batch: batchId, provider_calls: 0, staged: [], operations: [], diagnostics: [] };
  if (!plan || plan.schema_version !== PLAN_SCHEMA) {
    return result(base, 'blocked', { diagnostics: [diag('plan-invalid', `The plan is not a ${PLAN_SCHEMA} record.`)] });
  }
  const batch = (plan.batches ?? []).find(b => b.id === batchId);
  if (!batch) return result(base, 'blocked', { diagnostics: [diag('unknown-batch', `${batchId} is not a batch of ${plan.plan_id}.`)] });
  if (batch.blocked) {
    return result(base, 'blocked', { diagnostics: [diag('batch-blocked', `${batchId} is blocked in the plan. Fix the plan diagnostics first.`)] });
  }

  // Frozen cases come first. Without them nothing grounds the tests, so nothing is generated.
  if (cases == null) {
    return result(base, 'blocked', { diagnostics: [diag('cases-required', `${batchId} has no frozen case inventory. Capture the original code's behavior first.`)] });
  }
  const caseProblems = checkCaseInventory(cases, { plan, batch });
  if (caseProblems.length) return result(base, 'blocked', { diagnostics: caseProblems });
  base.inventory_id = cases.inventory_id;

  const modules = batch.modules.map(id => plan.modules.find(m => m.id === id));
  const depIds = batch.contract_refs.map(ref => ref.module);
  const stage = stageDirFor(root, batchId);
  base.stage_dir = stage.rel;

  // The code must still match the plan and the snapshot the cases were captured from.
  const stale = [...new Set([...pinCheck(root, plan, [...batch.modules, ...depIds]), ...sourceCheck(root, cases.sources)])].sort(byString);
  if (stale.length) {
    return result(base, 'blocked', { diagnostics: stale.map(path => diag('source-changed', `${path} changed after the plan or the cases were made. Plan and capture again.`, { path })) });
  }

  // Targets, and files that already exist in the repository.
  const testDir = scenarioDir(root);
  const targets = modules.map(m => {
    const entry_path = targetPrompt(m.id);
    const slug = slugFor(entry_path);
    const own = cases.cases.filter(c => c.module === m.id);
    return { module: m, entry_path, slug, story_path: `user_stories/${slug}.md`, cases: own,
      tests: own.map(c => ({ case: c, path: `${testDir}/${slug}.${c.case_id}.json` })) };
  });
  const diagnostics = [];
  const seenTargets = new Set();
  for (const t of targets) {
    for (const path of [t.entry_path, t.story_path, ...t.tests.flatMap(x => [x.path, localComparisonPath(x.path)])]) {
      if (seenTargets.has(path)) diagnostics.push(diag('target-collision', `Two modules in ${batchId} move to ${path}.`, { path }));
      seenTargets.add(path);
      if (existsSync(join(root, path))) {
        diagnostics.push(diag('target-exists', `${path} already exists. PDD does not overwrite approved or hand-written files.`, { module: t.module.id, path }));
      }
    }
  }
  if (diagnostics.length) return result(base, 'blocked', { diagnostics });

  // An approved test that disagrees with a frozen case is never overruled silently. Every check
  // it makes on the result or the error code is compared, down to a single field such as /total.
  const approved = approvedSteps(root);
  const ports = batchPorts(plan, batch);
  const unresolvedSeen = new Set();
  const unclear = new Map();
  for (const t of targets) {
    for (const { path, text, reason } of approved.unresolved) {
      if (!text.includes(JSON.stringify(t.entry_path))) continue;
      diagnostics.push(diag('unresolved-approved-test', `The approved test ${path} names ${t.entry_path}, but its starting state or input cannot be resolved (${reason}), so it cannot be compared with the frozen cases. Fix it before generating.`,
        { module: t.module.id, path }));
    }
    for (const c of t.cases) {
      const start = startOf(c);
      for (const [index, step] of c.steps.entries()) {
        const before = c.steps.slice(0, index).map(earlier => [earlier.operation, earlier.input]);
        for (const { path, step: other, before: otherBefore, world = {}, simulation } of approved.steps.get(`${t.entry_path}#${step.operation}`) ?? []) {
          if (hasReference(other.input) || hasReference(world)) {
            const key = `${path}#${other.step_id}`;
            if (unresolvedSeen.has(key)) continue;
            unresolvedSeen.add(key);
            diagnostics.push(diag('unresolved-approved-test', `Step ${other.step_id} of the approved test ${path} calls ${t.entry_path}#${step.operation} from a starting state or input that is only known while it runs, so it cannot be compared with case ${c.case_id}. Review it before generating.`,
              { module: t.module.id, operation: step.operation, path, step_id: other.step_id }));
            continue;
          }
          // A step compares only with one that has the same input and came after the same calls.
          if (!isDeepStrictEqual(other.input, step.input) || !isDeepStrictEqual(otherBefore, before)) continue;
          const checks = Array.isArray(other.checks) ? other.checks : [];
          // A test with recorded answers starts from those answers. Other answers make it a different case.
          const answers = sameAnswers(ports, simulation, c);
          if (answers === false) continue;
          if (!(answers && isDeepStrictEqual(world, {})) && !isDeepStrictEqual(world, c.initial_world) && !isDeepStrictEqual(world, start)) {
            // It states the same resources with other rows, so it is a different case. A resource with no rows in `start` is not known.
            if (c.resources.every(r => Object.hasOwn(start, r.resource)) && Object.keys(start).every(name => Object.hasOwn(world, name))) continue;
            const key = `${path}#${other.step_id}`;
            const agrees = checks.every(check => checkOutcome(check, step.outcome)?.agree !== false);
            unclear.set(key, { module: t.module.id, operation: step.operation, path, step_id: other.step_id, agrees: agrees || unclear.get(key)?.agrees === true });
            continue;
          }
          for (const check of checks) {
            const compared = checkOutcome(check, step.outcome);
            if (!compared || compared.agree) continue;
            diagnostics.push(diag('expectation-conflict', `${t.module.id}#${step.operation} case ${c.case_id} disagrees with the approved test ${path} at ${check.target} ${check.path === '' ? '(whole)' : check.path}. Review them before generating.`,
              { module: t.module.id, operation: step.operation, case: c.case_id,
                evidence: [{ source: 'existing-test', ref: path, step_id: other.step_id, target: check.target, path: check.path, op: check.op, value: check.value },
                  { source: 'case', ref: c.case_id, step_id: step.step_id, ...compared.observed }] }));
            break;
          }
        }
      }
    }
  }
  // An approved test with a case's input, whose starting state PDD cannot match to any case and which no such case agrees with.
  for (const { agrees, ...where } of unclear.values()) {
    if (!agrees) diagnostics.push(diag('unresolved-approved-test', `Step ${where.step_id} of the approved test ${where.path} has the same input as a frozen case and expects another answer, and its starting state cannot be compared with the case's. Review it before generating.`, where));
  }
  if (diagnostics.length) return result(base, 'blocked', { diagnostics });

  // One key for this exact request. A retry with the same key reuses the staged files.
  const request_key = sha256(stringifyJson([GENERATOR_VERSION, plan.plan_id, batch.key, cases.inventory_id]));
  const previous = readManifest(stage.abs);
  const edited = editedFiles(stage.abs, previous);
  if (edited.length) {
    return result(base, 'blocked', { diagnostics: edited.map(path => diag('staged-edited',
      `The staged ${path} was edited or added after generation. Move or remove your change before generating again.`, { path })) });
  }
  if (previous?.request_key === request_key) {
    return result({ ...base, staged: previous.staged, operations: previous.operations, diagnostics: previous.diagnostics }, 'reused', { request_key });
  }

  // What the provider sees: code, contracts and target paths. Never cases, tests or expected values.
  const request = {
    schema: 'pdd.migration-generate-request.v1',
    plan_id: plan.plan_id,
    batch: batchId,
    cycle: batch.cycle,
    modules: targets.map(t => ({
      module: t.module.id,
      entry_path: t.entry_path,
      operations: t.module.operations.map(op => op.split('#').pop()),
      exports: t.module.exports,
      domain_errors: t.module.domain_errors ?? [],
      effects: t.module.effects ?? [],
      files: t.module.files.map(f => ({ path: f.path, text: readText(root, f.path) })),
    })),
    ports,
    dependencies: batch.contract_refs.map(ref => {
      const dep = plan.modules.find(m => m.id === ref.module);
      return { module: ref.module, route: ref.route, names: ref.names, exports: dep?.exports ?? [], contract_digest: ref.contract_digest };
    }),
  };

  let reply = null;
  let lastError = null;
  for (let attempt = 1; attempt <= limits.max_attempts; attempt += 1) {
    if (signal?.aborted) return result(base, 'cancelled', { diagnostics: [diag('cancelled', 'Generation was cancelled. Nothing was staged.')] });
    base.provider_calls += 1;
    try {
      const candidate = await provider({ request: structuredClone(request), signal, attempt });
      const problem = replyProblem(candidate, targets);
      if (!problem) { reply = candidate; break; }
      lastError = problem;
      if (problem.code === 'incomplete-cycle' || problem.code === 'incomplete-batch') break;
    } catch (error) {
      lastError = diag('provider-failed', `The provider failed: ${error?.message ?? String(error)}`);
    }
  }
  if (signal?.aborted) return result(base, 'cancelled', { diagnostics: [diag('cancelled', 'Generation was cancelled. Nothing was staged.')] });
  if (!reply) return result(base, 'blocked', { diagnostics: [lastError] });

  // Stories and tests come from the frozen cases, never from the provider.
  const operations = [];
  const files = [];
  const locals = [];
  // Prompts of one batch run together, so a test answers every port that any of them lists.
  const lists = reply.modules.map(m => ({ path: targetPrompt(m.module), names: externalPorts(m.prompt) }));
  const owners = new Map(ports.map(({ port }) => [port, lists.filter(({ names }) => names.has(port) || names.has(port.slice(0, port.indexOf('.')))).map(m => m.path)]));
  const declared = ports.filter(({ port }) => owners.get(port).length);
  // A listed port hides the code behind it. A call that is made but not listed has no answer in any test.
  for (const { port, module, operation } of declared.length ? ports.filter(item => !declared.includes(item)) : []) {
    const made = cases.cases.filter(c => c.steps.some(step => step.calls?.some(call => call.module === module && call.operation === operation)));
    if (made.length) {
      diagnostics.push(diag('call-not-listed', `The original code calls ${port} in ${made.map(c => c.case_id).join(', ')}, but no prompt lists it under External ports, so the tests cannot say what it answered. Add it to the prompt that calls it.`,
        { port, cases: made.map(c => c.case_id) }));
    }
  }
  for (const t of targets) {
    const answer = reply.modules.find(m => m.module === t.module.id);
    // The Story item and the test criterion carry the same text, as pdd lint requires.
    const criteria = t.cases.map(c => ({ id: c.case_id, text: criterionText(c) }));
    for (const { case: c, path } of t.tests) {
      const { simulation, world, missing } = answersFor(declared, c);
      for (const { port, reason } of missing) {
        diagnostics.push(diag('call-not-recorded', `The prompt lists ${port}, but test ${path} has no answer for it, because ${reason}. Capture case ${c.case_id} again with a simulated resource, or add the answer to the test's simulation.`,
          { module: t.module.id, case: c.case_id, path, port }));
      }
      const scenario = {
        schema_version: SCENARIO_SCHEMA, story_path: t.story_path, criteria: [{ id: c.case_id, text: criterionText(c) }],
        // A prompt that lists ports reaches the stock only through them, so its test gives their answers instead.
        ...(Object.keys(simulation).length ? { initial_world: world, simulation }
          : { initial_world: startOf(c) }), context: [],
        steps: c.steps.map(step => ({ step_id: step.step_id, entry_path: t.entry_path, operation: step.operation, input: step.input,
          checks: [...outcomeChecks(step.outcome, c.case_id), ...callChecks(declared, simulation, step, owners, c.case_id)] })),
      };
      files.push({ target: path, text: stringifyJson(scenario, 2) + '\n' });
      locals.push({ target: localComparisonPath(path), text: stringifyJson(localComparison(path, c), 2) + '\n' });
    }
    for (const operation of t.module.operations.map(op => op.split('#').pop())) {
      const used = t.cases.filter(c => c.steps.some(step => step.operation === operation));
      operations.push({ module: t.module.id, operation, entry_path: t.entry_path, story_path: t.story_path,
        test_paths: t.tests.filter(x => used.includes(x.case)).map(x => x.path),
        cases: used.map(c => c.case_id), held_out: used.filter(c => c.held_out).map(c => c.case_id) });
    }
    const story = [`# ${answer.story.title}`, '', answer.story.role, '', '## Acceptance criteria', '',
      ...criteria.map((c, i) => `${i + 1}. ${c.text}`), ''].join('\n');
    files.push({ target: t.entry_path, text: answer.prompt.endsWith('\n') ? answer.prompt : answer.prompt + '\n' });
    files.push({ target: t.story_path, text: story });
  }

  // Check the code again, write the draft into its own revision folder, then switch to it.
  if (signal?.aborted) return result(base, 'cancelled', { diagnostics: [diag('cancelled', 'Generation was cancelled. Nothing was staged.')] });
  const changed = [...new Set([...pinCheck(root, plan, [...batch.modules, ...depIds]), ...sourceCheck(root, cases.sources)])].sort(byString);
  if (changed.length) {
    return result(base, 'blocked', { diagnostics: changed.map(path => diag('source-changed', `${path} changed during generation. Nothing was staged.`, { path })) });
  }
  // The records are local: their own .gitignore keeps them out of Git and out of pdd lint's file
  // list, even where the project has no .pdd/.gitignore.
  if (locals.length) locals.push({ target: `${LOCAL_COMPARISON_ROOT}/.gitignore`, text: '*\n' });
  const record = list => list.map(f => ({ target: f.target, path: `${stage.rel}/${f.target}`, sha256: sha256(Buffer.from(f.text)) }))
    .sort((a, b) => byString(a.target, b.target));
  const staged = record(files);
  const manifest = {
    schema: BATCH_SCHEMA,
    generator: GENERATOR_VERSION,
    plan_id: plan.plan_id,
    batch: batchId,
    batch_key: batch.key,
    inventory_id: cases.inventory_id,
    request_key,
    cycle: batch.cycle,
    sources: modules.flatMap(m => m.files.map(f => ({ path: f.path, sha256: f.sha256 }))),
    contracts: batch.contract_refs.map(ref => ({ module: ref.module, route: ref.route, contract_digest: ref.contract_digest, implementation_digest: ref.implementation_digest })),
    staged,
    local_comparisons: record(locals),
    operations,
    diagnostics,
  };

  // Every draft gets its own revision folder, which is never deleted. The current staged folder
  // is moved aside first, checked against what was read before the provider call, and only then
  // replaced. A person's edit made in the meantime blocks the switch and stays where it is.
  const draft = revisionDir(root, stage, request_key);
  ignoreDrafts(root);
  try {
    for (const f of [...files, ...locals]) {
      mkdirSync(dirname(join(draft.abs, f.target)), { recursive: true });
      writeFileSync(join(draft.abs, f.target), f.text);
    }
    writeFileSync(join(draft.abs, 'manifest.json'), stringifyJson(manifest, 2) + '\n');
  } catch (error) {
    rmSync(draft.abs, { recursive: true, force: true });
    throw error;
  }
  const kept = { draft_dir: draft.rel };
  const conflict = switchProblem(root, stage, previous);
  if (conflict) return result(base, 'blocked', { diagnostics: conflict.map(d => ({ ...d, ...kept })) });
  let retired = null;
  if (existsSync(stage.abs)) {
    retired = revisionDir(root, stage, previous?.request_key ?? 'unknown', false);
    renameSync(stage.abs, retired.abs);
    const late = switchProblem(root, { ...stage, abs: retired.abs }, previous);
    if (late) {
      if (!existsSync(stage.abs)) renameSync(retired.abs, stage.abs);
      return result(base, 'blocked', { diagnostics: late.map(d => ({ ...d, ...kept })) });
    }
  }
  mkdirSync(dirname(stage.abs), { recursive: true });
  renameSync(draft.abs, stage.abs);
  return result({ ...base, staged, operations, diagnostics }, 'staged', { request_key, ...(retired ? { previous_dir: retired.rel } : {}) });
}

// The rows a case starts from, as { "<resource>": { "<table>": [{ "<column>": value }] } }, so that a test says why
// its answer differs from another one with the same input. Only seeds a person wrote: rows from a real database stay local.
function startOf(c) {
  const out = {};
  for (const { resource, mode, tables } of c.resources) {
    if (mode !== 'simulation' || !plainObject(tables)) continue;
    out[resource] = Object.fromEntries(Object.entries(tables).map(([name, { columns, rows }]) =>
      [name, rows.map(row => Object.fromEntries(columns.map((column, i) => [column, row[i]])))]));
  }
  return { ...out, ...c.initial_world };
}

// The criterion text shared by the Story item and the test: `**<case_id>** <summary>`.
const criterionText = c => `**${c.case_id}** ${c.summary.trim()}`;

/** Where the local comparison record of a staged test lives: `.pdd/local-comparison/<test path>`. */
export const localComparisonPath = testPath => `${LOCAL_COMPARISON_ROOT}/${testPath}`;

// What the original code did beyond its outcome, for a local comparison (#4268). Scenario steps
// accept no such keys, so it lives beside the test rather than in it.
function localComparison(testPath, c) {
  return {
    schema: LOCAL_COMPARISON_SCHEMA,
    test_path: testPath,
    case_id: c.case_id,
    resources: c.resources,
    ...(c.final_resources !== undefined ? { final_resources: c.final_resources } : {}),
    steps: c.steps.map(step => ({ step_id: step.step_id,
      ...(step.effects !== undefined ? { effects: step.effects } : {}),
      ...(step.trace !== undefined ? { trace: step.trace } : {}),
      ...(step.calls !== undefined ? { calls: step.calls } : {}) })),
  };
}

// Drafts are not part of the project until a person accepts them. Without this file, a project that does not
// ignore .pdd/ sees them in `git status`, and its own `pdd lint` reads and fails on them.
function ignoreDrafts(root) {
  const path = join(root, '.pdd/migrate/.gitignore');
  if (!existsSync(path)) writeFileSync(path, '*\n');
}

// A new revision folder under .pdd/migrate/revisions/<batch>/. Created when `create` is true.
function revisionDir(root, stage, key, create = true) {
  const name = `${String(key).slice(0, 12)}-${Date.now().toString(36)}-${randomBytes(3).toString('hex')}`;
  const rel = `${REVISION_ROOT}/${stage.slug}/${name}`;
  const abs = join(root, rel);
  mkdirSync(create ? abs : dirname(abs), { recursive: true });
  return { rel, abs };
}

// Why the staged folder may not be replaced now: it changed since it was read, or a person edited it.
function switchProblem(root, stage, previous) {
  const current = readManifest(stage.abs);
  if (stringifyJson(current) !== stringifyJson(previous)) {
    return [diag('stage-changed', `${stage.rel} changed while the provider ran. It was kept as it is, and the new draft was kept beside it.`)];
  }
  const edited = editedFiles(stage.abs, current);
  if (!edited.length) return null;
  return edited.map(path => diag('staged-edited',
    `The staged ${path} was edited while the provider ran. Your edit was kept, and the new draft was kept beside it. Compare them, then keep or remove the edit before generating again.`, { path }));
}

// Files the cases were captured from whose bytes no longer match.
function sourceCheck(root, sources) {
  return sources.filter(source => {
    const text = readText(root, source?.path ?? '');
    return text == null || sha256(Buffer.from(text)) !== source.sha256;
  }).map(source => source.path);
}

function replyProblem(reply, targets) {
  if (!plainObject(reply) || !Array.isArray(reply.modules)) return diag('reply-invalid', 'The provider reply has no modules list.');
  const missing = targets.filter(t => !reply.modules.some(m => m?.module === t.module.id)).map(t => t.module.id);
  if (missing.length) {
    const cycle = targets.length > 1;
    return diag(cycle ? 'incomplete-cycle' : 'incomplete-batch',
      `The provider reply leaves out ${missing.join(', ')}. ${cycle ? 'A cycle is staged together or not at all.' : 'Nothing was staged.'}`,
      { modules: missing });
  }
  for (const t of targets) {
    const m = reply.modules.find(item => item.module === t.module.id);
    if (typeof m.prompt !== 'string' || !m.prompt.trim()) return diag('reply-invalid', `The reply for ${t.module.id} has no prompt text.`);
    if (!plainObject(m.story) || typeof m.story.title !== 'string' || typeof m.story.role !== 'string') {
      return diag('reply-invalid', `The reply for ${t.module.id} has no Story title and role line.`);
    }
    if (['cases', 'expected', 'expected_error', 'checks'].some(key => Object.hasOwn(m, key))) {
      return diag('reply-invalid', `The reply for ${t.module.id} carries cases or expected values. Tests come from the frozen cases, not the provider.`);
    }
  }
  return null;
}

/** Reads the staged files of a batch as `{ path, bytes }` sources at their target paths. */
export function stagedSources(root, stageRel) {
  const manifest = readManifest(join(root, stageRel));
  if (!manifest) return [];
  return manifest.staged.map(file => ({ path: file.target, bytes: readFileSync(join(root, stageRel, file.target)) }));
}

