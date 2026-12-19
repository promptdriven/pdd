// Prompt: prompts/cli/migration-batch.prompt.md

// generatePromptBatch: turn one batch of a pdd.migration-plan.v1 plan into a staged candidate
// prompt, Story and prompt-runtime.program-scenario.v1 test per module (#4137). Expected values
// come only from reviewed examples, existing approved tests, or running the current code. The
// provider writes prose and picks inputs; it never sees an expected value or a test file.

import { spawnSync } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { existsSync, lstatSync, mkdirSync, readFileSync, readdirSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { pathToFileURL } from 'node:url';
import { parseJson, stringifyJson } from './module-host.mjs';
import { expandScenario } from './operations.mjs';

export const BATCH_SCHEMA = 'pdd.migration-batch.v1';
export const PLAN_SCHEMA = 'pdd.migration-plan.v1';
export const SCENARIO_SCHEMA = 'prompt-runtime.program-scenario.v1';
export const GENERATOR_VERSION = 'migration-batch/1';
export const STAGE_ROOT = '.pdd/migrate/staged';

export const DEFAULT_LIMITS = Object.freeze({
  max_attempts: 2,
  max_cases: 6,
  oracle_timeout_ms: 5000,
  oracle_output_bytes: 256 * 1024,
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
  const walk = dir => {
    let entries;
    try { entries = readdirSync(join(root, dir), { withFileTypes: true }); } catch { return; }
    for (const entry of entries.sort((a, b) => byString(a.name, b.name))) {
      const path = `${dir}/${entry.name}`;
      if (entry.isDirectory() && !entry.name.startsWith('.')) walk(path);
      else if (entry.isFile() && path.endsWith('.json') && !path.includes('/client-jit/')) {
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
  if (Object.hasOwn(outcome, 'expected_error')) {
    return [{ criterion_id: criterion, target: 'error', path: '/code', op: 'equals', value: outcome.expected_error.code }];
  }
  return [{ criterion_id: criterion, target: 'result', path: '', op: 'equals', value: outcome.expected }];
}

const ORACLE = `
const [url, name, args] = process.argv.slice(1);
const send = value => process.stdout.write(JSON.stringify(value));
try {
  const mod = await import(url);
  const fn = name === 'default' ? mod.default : (mod[name] ?? mod.default?.[name]);
  if (typeof fn !== 'function') { send({ kind: 'missing', message: name + ' is not an exported function' }); process.exit(0); }
  const result = await fn(...JSON.parse(args));
  const text = JSON.stringify(result);
  if (text === undefined) send({ kind: 'not-json', message: 'the result is not JSON' });
  else if (JSON.stringify(JSON.parse(text)) !== text) send({ kind: 'not-json', message: 'the result is not JSON' });
  else send({ kind: 'returned', value: JSON.parse(text) });
} catch (error) {
  send({ kind: 'threw', message: error && typeof error.message === 'string' ? error.message : String(error) });
}
`;

/**
 * Runs one exported function of the current code in a child Node process and returns its
 * outcome. A thrown message listed in `domainErrors` is an expected domain error; any other
 * failure is reported as missing evidence.
 */
export function runImplementation({ root, file, name, args, domainErrors, limits }) {
  const flags = [];
  if (/\.[cm]?ts$/.test(file) && !process.features?.typescript) flags.push('--experimental-strip-types');
  if (/\.tsx$/.test(file)) return { ok: false, reason: 'The current code is TSX, which this host cannot run.' };
  const run = spawnSync(process.execPath, [...flags, '--no-warnings', '--input-type=module', '-e', ORACLE,
    pathToFileURL(join(root, file)).href, name, JSON.stringify(args)], {
    cwd: root,
    encoding: 'utf8',
    timeout: limits.oracle_timeout_ms,
    maxBuffer: limits.oracle_output_bytes,
    env: { PATH: process.env.PATH ?? '', LANG: process.env.LANG ?? 'C', NODE_ENV: 'test' },
  });
  if (run.error || run.status !== 0) {
    return { ok: false, reason: run.error?.code === 'ETIMEDOUT' ? 'The current code did not finish in time.'
      : `The current code exited with code ${run.status ?? 'none'}.` };
  }
  let reply;
  try { reply = JSON.parse(run.stdout); } catch { return { ok: false, reason: 'The current code wrote output the host could not read.' }; }
  if (reply.kind === 'returned') return { ok: true, outcome: { expected: reply.value } };
  if (reply.kind === 'threw' && domainErrors.includes(reply.message)) {
    return { ok: true, outcome: { expected_error: { code: reply.message } } };
  }
  return { ok: false, reason: reply.kind === 'threw' ? `The current code threw "${reply.message}", which is not a listed domain error.` : `${reply.message}.` };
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
 * @param {(call: {request: object, signal?: AbortSignal, attempt: number}) => Promise<object>} options.provider
 * @param {object[]} [options.examples] reviewed examples: `{ module, operation, input, expected? , expected_error?, checks?, label? }`
 * @param {AbortSignal} [options.signal]
 * @param {object} [options.limits]
 */
export async function generatePromptBatch({ root, plan, batch: batchId, provider, examples = [], signal, limits: given = {} }) {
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
  const modules = batch.modules.map(id => plan.modules.find(m => m.id === id));
  const depIds = batch.contract_refs.map(ref => ref.module);
  const stage = stageDirFor(root, batchId);
  base.stage_dir = stage.rel;

  // The code must still match the plan.
  const stale = pinCheck(root, plan, [...batch.modules, ...depIds]);
  if (stale.length) {
    return result(base, 'blocked', { diagnostics: stale.map(path => diag('source-changed', `${path} changed after the plan was made. Plan again.`, { path })) });
  }

  // Targets, and files that already exist in the repository.
  const testDir = scenarioDir(root);
  const targets = modules.map(m => {
    const entry_path = targetPrompt(m.id);
    const slug = slugFor(entry_path);
    return { module: m, entry_path, slug, story_path: `user_stories/${slug}.md`, test_path: `${testDir}/${slug}.json` };
  });
  const diagnostics = [];
  const seenTargets = new Set();
  for (const t of targets) {
    for (const path of [t.entry_path, t.story_path, t.test_path]) {
      if (seenTargets.has(path)) diagnostics.push(diag('target-collision', `Two modules in ${batchId} move to ${path}.`, { path }));
      seenTargets.add(path);
      if (path !== t.test_path && existsSync(join(root, path))) {
        diagnostics.push(diag('target-exists', `${path} already exists. PDD does not overwrite approved or hand-written files.`, { module: t.module.id, path }));
      }
    }
  }
  if (diagnostics.length) return result(base, 'blocked', { diagnostics });

  // One key for this exact request. A retry with the same key reuses the staged files.
  const exampleDigest = sha256(stringifyJson(examples.filter(e => batch.modules.includes(e?.module))));
  const request_key = sha256(stringifyJson([GENERATOR_VERSION, plan.plan_id, batch.key, exampleDigest, limits.max_cases]));
  const previous = readManifest(stage.abs);
  const edited = editedFiles(stage.abs, previous);
  if (edited.length) {
    return result(base, 'blocked', { diagnostics: edited.map(path => diag('staged-edited',
      `The staged ${path} was edited after generation. Keep or remove the edit before generating again.`, { path })) });
  }
  if (previous?.request_key === request_key) {
    return result({ ...base, staged: previous.staged, operations: previous.operations, diagnostics: previous.diagnostics }, 'reused', { request_key });
  }

  // What the provider sees: code, contracts and target paths. Never tests or expected values.
  const request = {
    schema: 'pdd.migration-generate-request.v1',
    plan_id: plan.plan_id,
    batch: batchId,
    cycle: batch.cycle,
    max_cases: limits.max_cases,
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
      const problem = replyProblem(candidate, targets, limits);
      if (!problem) { reply = candidate; break; }
      lastError = problem;
      if (problem.code === 'incomplete-cycle' || problem.code === 'incomplete-batch') break;
    } catch (error) {
      lastError = diag('provider-failed', `The provider failed: ${error?.message ?? String(error)}`);
    }
  }
  if (signal?.aborted) return result(base, 'cancelled', { diagnostics: [diag('cancelled', 'Generation was cancelled. Nothing was staged.')] });
  if (!reply) return result(base, 'blocked', { diagnostics: [lastError] });

  // Expected values from evidence, never from the provider.
  const existing = approvedSteps(root);
  const operations = [];
  const files = [];
  for (const t of targets) {
    const answer = reply.modules.find(m => m.module === t.module.id);
    const domainErrors = [...new Set([...(t.module.domain_errors ?? []),
      ...batch.contract_refs.flatMap(ref => plan.modules.find(m => m.id === ref.module)?.domain_errors ?? [])])].sort(byString);
    const criteria = [];
    const steps = [];
    const perOp = new Map();
    for (const c of answer.cases) {
      const exportRecord = t.module.exports.find(x => x.name === c.operation);
      const evidence = [];
      for (const ex of examples) {
        if (ex?.module !== t.module.id || ex.operation !== c.operation || !isDeepStrictEqual(ex.input, c.input)) continue;
        if (Array.isArray(ex.checks)) evidence.push({ source: 'example', ref: ex.label ?? 'example', checks: ex.checks, outcome: completeOutcome(ex.checks) });
        else if (Object.hasOwn(ex, 'expected')) evidence.push({ source: 'example', ref: ex.label ?? 'example', outcome: { expected: ex.expected } });
        else if (plainObject(ex.expected_error) && typeof ex.expected_error.code === 'string') {
          evidence.push({ source: 'example', ref: ex.label ?? 'example', outcome: { expected_error: { code: ex.expected_error.code } } });
        }
      }
      for (const { path, step } of existing.get(`${t.entry_path}#${c.operation}`) ?? []) {
        if (isDeepStrictEqual(step.input, c.input)) {
          evidence.push({ source: 'existing-test', ref: path, checks: step.checks, outcome: completeOutcome(step.checks) });
        }
      }
      const names = paramNames(exportRecord?.signature);
      if (names && plainObject(c.input) && Object.keys(c.input).every(k => names.includes(k))) {
        const run = runImplementation({ root, file: t.module.files[0].path, name: c.operation,
          args: names.map(n => c.input[n]), domainErrors, limits });
        if (run.ok) evidence.push({ source: 'implementation', ref: `${t.module.files[0].path}#${c.operation}`, outcome: run.outcome });
        else if (!evidence.length) {
          diagnostics.push(diag('missing-evidence', `No expected value for ${t.module.id}#${c.operation} case ${c.name}: ${run.reason} Add a reviewed example.`,
            { module: t.module.id, operation: c.operation, case: c.name }));
        }
      } else if (!evidence.length) {
        diagnostics.push(diag('missing-evidence', `No expected value for ${t.module.id}#${c.operation} case ${c.name}: its input does not match the parameters, so the current code cannot run it. Add a reviewed example.`,
          { module: t.module.id, operation: c.operation, case: c.name }));
      }
      if (!evidence.length) continue;
      const complete = evidence.filter(e => e.outcome);
      const distinct = complete.filter((e, i) => complete.findIndex(o => isDeepStrictEqual(o.outcome, e.outcome)) === i);
      if (distinct.length > 1) {
        diagnostics.push(diag('expectation-conflict', `${t.module.id}#${c.operation} case ${c.name} has conflicting expected values from ${complete.map(e => `${e.source} ${e.ref}`).join(' and ')}. Review them before generating.`,
          { module: t.module.id, operation: c.operation, case: c.name, evidence: complete.map(e => ({ source: e.source, ref: e.ref, ...e.outcome })) }));
        continue;
      }
      const chosen = complete[0] ?? evidence[0];
      const checks = chosen.outcome ? outcomeChecks(chosen.outcome, c.name)
        : chosen.checks.map(check => ({ ...check, criterion_id: c.name }));
      criteria.push({ id: c.name, text: c.summary });
      steps.push({ step_id: c.name, entry_path: t.entry_path, operation: c.operation, input: c.input, checks });
      const op = perOp.get(c.operation) ?? { complete: 0, partial: 0, evidence: [] };
      if (chosen.outcome) op.complete += 1; else op.partial += 1;
      op.evidence.push({ case: c.name, source: chosen.source, ref: chosen.ref, complete: Boolean(chosen.outcome) });
      perOp.set(c.operation, op);
    }
    for (const [operation, op] of [...perOp].sort(([a], [b]) => byString(a, b))) {
      if (!op.complete) {
        diagnostics.push(diag('missing-complete-outcome', `${t.module.id}#${operation} has only partial checks, so Client JIT cannot validate it. Add a case whose whole result or error code is known.`,
          { module: t.module.id, operation }));
      }
      operations.push({ module: t.module.id, operation, entry_path: t.entry_path, story_path: t.story_path, test_path: t.test_path,
        step_ids: op.evidence.map(e => e.case), vectors: op.complete, validatable: op.complete > 0, evidence: op.evidence });
    }
    if (!steps.length) {
      diagnostics.push(diag('no-cases', `${t.module.id} has no case with evidence, so nothing is staged for it.`, { module: t.module.id }));
      continue;
    }
    const story = [`# ${answer.story.title}`, '', answer.story.role, '', '## Acceptance criteria', '',
      ...criteria.map((c, i) => `${i + 1}. **${c.id}** ${c.text}`), ''].join('\n');
    const scenario = { schema_version: SCENARIO_SCHEMA, story_path: t.story_path, criteria, initial_world: {}, context: [], steps };
    files.push({ target: t.entry_path, text: answer.prompt.endsWith('\n') ? answer.prompt : answer.prompt + '\n' });
    files.push({ target: t.story_path, text: story });
    files.push({ target: t.test_path, text: stringifyJson(scenario, 2) + '\n' });
  }
  const blocking = diagnostics.filter(d => ['expectation-conflict', 'no-cases'].includes(d.code));
  if (blocking.length) return result(base, 'blocked', { diagnostics, operations });

  // Stage into a fresh folder, check the code again, then swap it in.
  if (signal?.aborted) return result(base, 'cancelled', { diagnostics: [diag('cancelled', 'Generation was cancelled. Nothing was staged.')] });
  const changed = pinCheck(root, plan, [...batch.modules, ...depIds]);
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

function replyProblem(reply, targets, limits) {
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
    if (!Array.isArray(m.cases) || !m.cases.length || m.cases.length > limits.max_cases) {
      return diag('reply-invalid', `The reply for ${t.module.id} needs 1 to ${limits.max_cases} cases.`);
    }
    const names = new Set();
    for (const c of m.cases) {
      if (!plainObject(c) || !KEBAB.test(c.name ?? '') || names.has(c.name)) return diag('reply-invalid', `A case for ${t.module.id} has a missing, duplicate or non-kebab-case name.`);
      names.add(c.name);
      if (!t.module.exports.some(x => x.name === c.operation)) return diag('reply-invalid', `Case ${c.name} names ${c.operation}, which ${t.module.id} does not export.`);
      if (!plainObject(c.input) || hasReference(c.input)) return diag('reply-invalid', `Case ${c.name} needs a literal object input.`);
      if (typeof c.summary !== 'string' || !c.summary.trim()) return diag('reply-invalid', `Case ${c.name} needs a summary.`);
      if (['expected', 'expected_error', 'checks'].some(key => Object.hasOwn(c, key))) {
        return diag('reply-invalid', `Case ${c.name} carries an expected value. Expected values come from evidence, not the provider.`);
      }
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

