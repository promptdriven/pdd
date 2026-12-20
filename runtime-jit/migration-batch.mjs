// Prompt: prompts/cli/migration-batch.prompt.md

// generatePromptBatch: turn one batch of a pdd.migration-plan.v1 plan into a staged candidate
// prompt, Story and prompt-runtime.program-scenario.v1 tests per module (#4137). Every test step
// comes from a frozen pdd.case-inventory.v1 record (#4262). The provider writes prose from the
// code and its interfaces; it never sees a case, an expected value or a test file.

import { createHash, randomBytes } from 'node:crypto';
import { existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { parseJson, stringifyJson } from './module-host.mjs';
import { expandScenario } from './operations.mjs';

export const BATCH_SCHEMA = 'pdd.migration-batch.v1';
export const PLAN_SCHEMA = 'pdd.migration-plan.v1';
export const SCENARIO_SCHEMA = 'prompt-runtime.program-scenario.v1';
export const GENERATOR_VERSION = 'migration-batch/1';
export const STAGE_ROOT = '.pdd/migrate/staged';

export const CASES_SCHEMA = 'pdd.case-inventory.v1';
export const CASE_ORIGINS = Object.freeze(['existing-test', 'contract', 'request', 'reviewed', 'challenge']);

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

/** Steps of approved scenarios in the repo, keyed by `entry_path#operation`. */
function approvedSteps(root) {
  const out = new Map();
  const seen = new Set();
  const walk = dir => {
    let entries;
    try { entries = readdirSync(join(root, dir), { withFileTypes: true }); } catch { return; }
    for (const entry of entries.sort((a, b) => byString(a.name, b.name))) {
      const path = `${dir}/${entry.name}`;
      if (entry.isDirectory() && !entry.name.startsWith('.')) walk(path);
      else if (entry.isFile() && path.endsWith('.json') && !path.includes('/client-jit/') && !seen.has(path)) {
        seen.add(path);
        let scenario = null;
        try { scenario = expandScenario(parseJson(readFileSync(join(root, path), 'utf8')), path, new Map()); } catch { continue; }
        for (const step of scenario?.steps ?? []) {
          if (!plainObject(step) || typeof step.entry_path !== 'string' || typeof step.operation !== 'string') continue;
          const key = `${step.entry_path}#${step.operation}`;
          if (!out.has(key)) out.set(key, []);
          out.get(key).push({ path, step });
        }
      }
    }
  };
  for (const dir of SCENARIO_DIRS) walk(dir);
  return out;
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

// The same outcome in the shape completeOutcome gives for approved checks.
const asExpectation = outcome => outcome.status === 'domain-error'
  ? { expected_error: { code: outcome.error.code } } : { expected: outcome.result };

const validOutcome = outcome => plainObject(outcome) && (
  (outcome.status === 'returned' && Object.keys(outcome).length === 2 && Object.hasOwn(outcome, 'result')) ||
  (outcome.status === 'domain-error' && Object.keys(outcome).length === 2 && plainObject(outcome.error) &&
    typeof outcome.error.code === 'string' && Object.keys(outcome.error).length === 1));

const validEffects = effects => Array.isArray(effects) && effects.every(e => plainObject(e) &&
  typeof e.resource === 'string' && ['read', 'write'].includes(e.access) && Number.isInteger(e.count) && e.count >= 0);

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

function stageDirFor(root, batchId) {
  const slug = batchId.replace(/^batch:/, '').replace(/[^A-Za-z0-9._-]+/g, '-');
  return { rel: `${STAGE_ROOT}/${slug}`, abs: join(root, STAGE_ROOT, slug) };
}

function readManifest(dir) {
  try { return parseJson(readFileSync(join(dir, 'manifest.json'), 'utf8')); } catch { return null; }
}

// Staged files whose bytes no longer match the manifest: the person edited them.
function editedFiles(dir, manifest) {
  if (!manifest || !Array.isArray(manifest.staged)) return [];
  return manifest.staged.filter(file => {
    try { return sha256(readFileSync(join(dir, file.target))) !== file.sha256; } catch { return true; }
  }).map(file => file.target);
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
    for (const path of [t.entry_path, t.story_path, ...t.tests.map(x => x.path)]) {
      if (seenTargets.has(path)) diagnostics.push(diag('target-collision', `Two modules in ${batchId} move to ${path}.`, { path }));
      seenTargets.add(path);
      if (existsSync(join(root, path))) {
        diagnostics.push(diag('target-exists', `${path} already exists. PDD does not overwrite approved or hand-written files.`, { module: t.module.id, path }));
      }
    }
  }
  if (diagnostics.length) return result(base, 'blocked', { diagnostics });

  // An approved test that disagrees with a frozen case is never overruled silently.
  const existing = approvedSteps(root);
  for (const t of targets) {
    for (const c of t.cases) {
      for (const step of c.steps) {
        const captured = asExpectation(step.outcome);
        for (const { path, step: approved } of existing.get(`${t.entry_path}#${step.operation}`) ?? []) {
          const outcome = completeOutcome(approved.checks);
          if (outcome && isDeepStrictEqual(approved.input, step.input) && !isDeepStrictEqual(outcome, captured)) {
            diagnostics.push(diag('expectation-conflict', `${t.module.id}#${step.operation} case ${c.case_id} disagrees with the approved test ${path}. Review them before generating.`,
              { module: t.module.id, operation: step.operation, case: c.case_id,
                evidence: [{ source: 'existing-test', ref: path, ...outcome }, { source: 'case', ref: c.case_id, ...captured }] }));
          }
        }
      }
    }
  }
  if (diagnostics.length) return result(base, 'blocked', { diagnostics });

  // One key for this exact request. A retry with the same key reuses the staged files.
  const request_key = sha256(stringifyJson([GENERATOR_VERSION, plan.plan_id, batch.key, cases.inventory_id]));
  const previous = readManifest(stage.abs);
  const edited = editedFiles(stage.abs, previous);
  if (edited.length) {
    return result(base, 'blocked', { diagnostics: edited.map(path => diag('staged-edited',
      `The staged ${path} was edited after generation. Keep or remove the edit before generating again.`, { path })) });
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
  for (const t of targets) {
    const answer = reply.modules.find(m => m.module === t.module.id);
    const criteria = t.cases.map(c => ({ id: c.case_id, text: c.summary }));
    for (const { case: c, path } of t.tests) {
      const scenario = {
        schema_version: SCENARIO_SCHEMA, story_path: t.story_path, criteria: [{ id: c.case_id, text: c.summary }],
        initial_world: c.initial_world, context: [],
        steps: c.steps.map(step => ({ step_id: step.step_id, entry_path: t.entry_path, operation: step.operation, input: step.input,
          checks: outcomeChecks(step.outcome, c.case_id), ...(step.effects ? { effects: step.effects } : {}) })),
      };
      files.push({ target: path, text: stringifyJson(scenario, 2) + '\n' });
    }
    for (const operation of t.module.operations.map(op => op.split('#').pop())) {
      const used = t.cases.filter(c => c.steps.some(step => step.operation === operation));
      operations.push({ module: t.module.id, operation, entry_path: t.entry_path, story_path: t.story_path,
        test_paths: t.tests.filter(x => used.includes(x.case)).map(x => x.path),
        cases: used.map(c => c.case_id), held_out: used.filter(c => c.held_out).map(c => c.case_id) });
    }
    const story = [`# ${answer.story.title}`, '', answer.story.role, '', '## Acceptance criteria', '',
      ...criteria.map((c, i) => `${i + 1}. **${c.id}** ${c.text}`), ''].join('\n');
    files.push({ target: t.entry_path, text: answer.prompt.endsWith('\n') ? answer.prompt : answer.prompt + '\n' });
    files.push({ target: t.story_path, text: story });
  }

  // Stage into a fresh folder, check the code again, then swap it in.
  if (signal?.aborted) return result(base, 'cancelled', { diagnostics: [diag('cancelled', 'Generation was cancelled. Nothing was staged.')] });
  const changed = [...new Set([...pinCheck(root, plan, [...batch.modules, ...depIds]), ...sourceCheck(root, cases.sources)])].sort(byString);
  if (changed.length) {
    return result(base, 'blocked', { diagnostics: changed.map(path => diag('source-changed', `${path} changed during generation. Nothing was staged.`, { path })) });
  }
  const tmp = `${stage.abs}.tmp-${randomBytes(6).toString('hex')}`;
  const staged = files.map(f => ({ target: f.target, path: `${stage.rel}/${f.target}`, sha256: sha256(Buffer.from(f.text)) }))
    .sort((a, b) => byString(a.target, b.target));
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
    operations,
    diagnostics,
  };
  try {
    for (const f of files) {
      mkdirSync(dirname(join(tmp, f.target)), { recursive: true });
      writeFileSync(join(tmp, f.target), f.text);
    }
    writeFileSync(join(tmp, 'manifest.json'), stringifyJson(manifest, 2) + '\n');
    rmSync(stage.abs, { recursive: true, force: true });
    mkdirSync(dirname(stage.abs), { recursive: true });
    renameSync(tmp, stage.abs);
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
  return result({ ...base, staged, operations, diagnostics }, 'staged', { request_key });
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

