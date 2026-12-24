// Prompt: prompts/cli/case-capture.prompt.md

// captureCases (#4262): run the original code of one migration batch on this machine, from a clean
// state each time, and freeze what it did as a pdd.case-inventory.v1 record before any prompt is
// written. It reuses the #4138 executor, so the same pins, isolation and resource bindings apply.

import { createHash } from 'node:crypto';
import { isDeepStrictEqual } from 'node:util';
import { stringifyJson } from './module-host.mjs';
import { CASES_SCHEMA, CASE_ORIGINS, PLAN_SCHEMA, checkCaseInventory, inventoryId } from './migration-batch.mjs';
import { createCodeExecutor, paramNames, resolveHybrid } from './hybrid-host.mjs';

export const CAPTURE_SCHEMA = 'pdd.case-capture.v1';
export const DEFAULT_RUNS = 2;
// How far ahead the clock of each further run is. Year, month, day, weekday, hour and minute all change.
export const CLOCK_SHIFT_MS = ((400 * 24 + 5) * 60 + 7) * 60_000 + 11_000;

const KEBAB = /^[a-z0-9]+(?:-[a-z0-9]+)*$/;
const sha256 = text => createHash('sha256').update(text).digest('hex');
const byString = (a, b) => (a > b) - (a < b);
const plainObject = value => value !== null && typeof value === 'object' &&
  [null, Object.prototype].includes(Object.getPrototypeOf(value));

function diag(code, message, extra = {}) {
  return { code, message, ...extra };
}

/**
 * The bindings of `resolveHybrid`, plus one original-code route for each function the batch's own
 * modules export. These routes exist only for capture. Their pins cover the batch's files and every
 * file of the code it calls, so the original code runs exactly as it is on disk.
 */
export function resolveCapture({ root, plan, batch: batchId, resources = {}, results = {} }) {
  // Result rules apply to the batch's own operations here; the code it calls runs inside the same process.
  const hybrid = resolveHybrid({ root, plan, batch: batchId, resources });
  const batch = (plan?.batches ?? []).find(item => item.id === batchId);
  // A blocked batch gets no original-code routes either: nothing of it may run.
  if (!batch || plan.schema_version !== PLAN_SCHEMA || hybrid.diagnostics.some(item => item.code === 'batch-blocked')) return { ...hybrid, original: [] };
  const deps = Object.values(hybrid.routes);
  const pins = new Map();
  for (const id of batch.modules) for (const file of plan.modules.find(m => m.id === id)?.files ?? []) pins.set(file.path, file);
  for (const route of deps) for (const pin of route.pins) pins.set(pin.path, pin);
  const adapters = Object.assign({}, ...deps.map(route => route.adapters));
  const used = [...new Set(deps.flatMap(route => route.resources))].sort(byString);
  const blocked = new Set(deps.flatMap(route => route.blocked ?? []));
  // A prompt dependency has no code to run, so the original code cannot be captured as a whole.
  if ((batch.contract_refs ?? []).some(ref => ref.route === 'prompt')) blocked.add('prompt-dependency');
  const domain = new Set();
  for (const id of [...batch.modules, ...(batch.contract_refs ?? []).map(ref => ref.module)]) {
    for (const code of plan.modules.find(m => m.id === id)?.domain_errors ?? []) domain.add(code);
  }
  const pinned = [...pins.values()].sort((a, b) => byString(a.path, b.path));
  const resourceDigests = used.map(name => hybrid.resources.find(meta => meta.resource === name)?.digest ?? null);
  const routes = {};
  const watch = watchedCalls(plan, batch);
  for (const id of batch.modules) {
    const module = plan.modules.find(m => m.id === id);
    for (const exported of module?.exports?.filter(item => item.kind === 'function') ?? []) {
      const key = `${id}#${exported.name}`;
      const rule = plainObject(results) ? results[key] : undefined;
      const undefined_result = plainObject(rule) && Object.keys(rule).length === 1 && rule.undefined === 'null' ? 'null' : undefined;
      routes[key] = {
        route: 'code', original: true, module: id, operation: exported.name, file: module.files[0].path,
        params: paramNames(exported.signature), domain_errors: [...domain].sort(byString),
        contract_digest: module.contract_digest, pins: pinned, adapters, resources: used, watch,
        evidence_key: sha256(stringifyJson({ pins: pinned.map(pin => [pin.path, pin.sha256]), build: (plan.build_inputs ?? []).map(input => [input.path, input.sha256]), resources: resourceDigests, undefined_result: undefined_result ?? null })),
        ...(undefined_result ? { undefined_result } : {}),
        ...(blocked.size ? { blocked: [...blocked].sort(byString) } : {}),
      };
    }
  }
  return { ...hybrid, routes: { ...hybrid.routes, ...routes }, original: Object.keys(routes).sort(byString) };
}

// The calls to record: each import of the batch's files that loads code outside the batch, and the functions it takes.
function watchedCalls(plan, batch) {
  const imports = {};
  const modules = {};
  for (const edge of plan.edges ?? []) {
    if (!edge.required || !batch.modules.includes(edge.from) || batch.modules.includes(edge.to)) continue;
    const exported = plan.modules.find(m => m.id === edge.to)?.exports ?? [];
    (imports[edge.path] ??= {})[edge.specifier] = edge.to;
    const { functions } = modules[edge.to] ??= { functions: {}, hasDefault: exported.some(item => item.name === 'default') };
    for (const item of exported) {
      if (item.kind === 'function' && (edge.names.includes(item.name) || edge.names.includes('*'))) functions[item.name] = paramNames(item.signature);
    }
  }
  return { imports, modules };
}

// The calls of one step as every run saw them. A value that differs, such as a time, is left out, and so are values that
// come from a real database. Undefined when the runs made other calls or a call could be missed.
function callsOf(runs, open) {
  const [first] = runs;
  const names = list => list?.map(({ module, operation }) => ({ module, operation }));
  if (!first || !runs.every(list => isDeepStrictEqual(names(list), names(first)))) return undefined;
  return first.map((call, i) => (open && runs.every(list => isDeepStrictEqual(list[i], call)) ? call : names([call])[0]));
}

// One run of a case: a fresh scenario, its steps in order, what each step returned and touched,
// and the tables of each resource before the first step and after the last. All steps share one process.
async function runCase(executor, spec, names, used, clockShiftMs) {
  const scenario = await executor.openScenario({ keepProcess: true, clockShiftMs });
  const steps = [];
  const calls = [];
  let start;
  let end;
  try {
    start = await scenario.snapshot(used);
    for (const step of spec.steps) {
      const before = scenario.receipts.length;
      const { outcome, calls: made } = await scenario.call({ path: spec.module, operation: step.operation, input: step.input, call_id: step.step_id });
      const receipts = scenario.receipts.slice(before).map(({ call_id: _id, binding_id, ...rest }) => ({ resource: names.get(binding_id) ?? binding_id, ...rest }));
      steps.push({ step_id: step.step_id, outcome, receipts });
      calls.push(made);
      if (outcome.status !== 'returned' && outcome.status !== 'domain-error') break;
    }
    end = await scenario.snapshot(used);
  } finally {
    scenario.close();
  }
  return { seen: { steps, start, end }, calls };
}

const wholeOutcome = outcome => outcome.status === 'returned'
  ? { status: 'returned', result: outcome.result } : { status: 'domain-error', error: { code: outcome.error.code } };

// Each successful resource call in order: its parameters and what it gave back. A local database's
// rows are kept only as a digest; a simulation's rows are declared test data.
function traceOf(receipts, modes) {
  return receipts.filter(r => r.ok).map(r => ({ resource: r.resource, access: r.access, args: r.args,
    result: modes.get(r.resource) === 'simulation' ? r.result : { sha256: sha256(stringifyJson(r.result ?? null)) } }));
}

// A resource's state: a digest of its tables, and the tables themselves for a simulation.
function stateOf(meta, state) {
  return { state_digest: sha256(stringifyJson(state.tables)), ...(meta.mode === 'simulation' ? { tables: state.tables } : {}) };
}

function effectsOf(receipts, resources) {
  return resources.flatMap(resource => ['read', 'write'].map(access => ({
    resource, access, count: receipts.filter(r => r.resource === resource && r.access === access && r.ok).length,
  })));
}

function specProblem(spec, { batch, original, sets, seen }) {
  if (!plainObject(spec) || !KEBAB.test(spec.case_id ?? '') || seen.has(spec.case_id)) return 'A case has a missing, duplicate or non-kebab-case case_id.';
  if (!batch.modules.includes(spec.module)) return `Case ${spec.case_id} names ${spec.module}, which is not in ${batch.id}.`;
  if (!CASE_ORIGINS.includes(spec.origin) || typeof spec.ref !== 'string' || typeof spec.summary !== 'string' || !spec.summary.trim() || typeof spec.held_out !== 'boolean') {
    return `Case ${spec.case_id} needs an origin, ref, summary and held_out flag.`;
  }
  if (!Object.hasOwn(sets, spec.resource_set ?? 'default')) return `Case ${spec.case_id} names resource set ${spec.resource_set}, which was not given.`;
  if (spec.initial_world !== undefined && !plainObject(spec.initial_world)) return `Case ${spec.case_id} has an initial_world that is not an object.`;
  if (!Array.isArray(spec.steps) || !spec.steps.length) return `Case ${spec.case_id} has no steps.`;
  const ids = new Set();
  for (const step of spec.steps) {
    if (!plainObject(step) || !KEBAB.test(step.step_id ?? '') || ids.has(step.step_id)) return `A step of case ${spec.case_id} has a missing or duplicate step_id.`;
    ids.add(step.step_id);
    if (!original.includes(`${spec.module}#${step.operation}`)) return `Step ${step.step_id} of case ${spec.case_id} names ${step.operation}, which ${spec.module} does not export as a function.`;
    if (step.expect !== undefined && !(plainObject(step.expect) && ['returned', 'domain-error'].includes(step.expect.status))) {
      return `Step ${step.step_id} of case ${spec.case_id} has an expect that is not a whole outcome.`;
    }
  }
  return null;
}

/**
 * Captures and freezes cases for one batch.
 *
 * @param {object} options
 * @param {string} options.root repository root
 * @param {object} options.plan a pdd.migration-plan.v1 record
 * @param {string} options.batch batch ID from the plan
 * @param {object[]} options.cases case specs: `{ case_id, module, origin, ref, summary, held_out, resource_set?, initial_world?, steps: [{ step_id, operation, input, expect? }] }`
 * @param {Record<string, object>} [options.resourceSets] named resource settings; each case runs against one, `default` when unnamed
 * @param {object} [options.results] result rules, as for `resolveHybrid`
 * @param {number} [options.runs] identical runs needed per case, at least 2
 */
export async function captureCases({ root, plan, batch: batchId, cases: specs, resourceSets = { default: {} }, results = {}, runs = DEFAULT_RUNS, limits, onSpawn }) {
  const out = { schema: CAPTURE_SCHEMA, ok: false, plan_id: plan?.plan_id ?? null, batch: batchId, inventory: null, diagnostics: [] };
  const batch = (plan?.batches ?? []).find(item => item.id === batchId);
  if (!plan || plan.schema_version !== PLAN_SCHEMA || !batch) {
    return { ...out, diagnostics: [diag(plan?.schema_version === PLAN_SCHEMA ? 'unknown-batch' : 'plan-invalid', `${batchId} is not a batch of a ${PLAN_SCHEMA} plan.`)] };
  }
  if (!Number.isInteger(runs) || runs < 2) return { ...out, diagnostics: [diag('runs-invalid', 'Each case needs at least 2 runs to show it is stable.')] };
  if (!Array.isArray(specs) || !specs.length) return { ...out, diagnostics: [diag('cases-required', `No cases were given for ${batchId}.`)] };

  // One set of bindings per resource set. A blocked batch or a binding that fails stops capture
  // before any code runs.
  const bindings = new Map();
  for (const name of Object.keys(resourceSets).sort(byString)) {
    bindings.set(name, resolveCapture({ root, plan, batch: batchId, resources: resourceSets[name], results }));
  }
  const refused = new Map();
  for (const capture of bindings.values()) for (const item of capture.ok ? [] : capture.diagnostics) refused.set(stringifyJson(item), item);
  if (refused.size) return { ...out, diagnostics: [...refused.values()] };
  const stopped = [...bindings.values()].flatMap(capture => capture.original.flatMap(key => capture.routes[key].blocked ?? []));
  if (stopped.length) {
    const reasons = [...new Set(stopped)].sort(byString);
    return { ...out, diagnostics: [diag('capture-blocked', `${batchId} cannot run as original code (${reasons.join(', ')}), so nothing was run.`, { reasons })] };
  }
  const original = bindings.get(Object.keys(resourceSets).sort(byString)[0])?.original ?? [];
  const unknownRules = Object.keys(plainObject(results) ? results : {}).filter(key => !original.includes(key)).sort(byString);
  if (unknownRules.length) {
    return { ...out, diagnostics: unknownRules.map(key => diag('result-rule-invalid', `${key} is not an operation of ${batchId}, so its result rule cannot apply.`, { operation: key })) };
  }

  // One executor per resource set, made only now that nothing blocks the run.
  const captures = new Map([...bindings].map(([name, capture]) => [name, {
    capture, executor: createCodeExecutor({ root, hybrid: capture, resources: resourceSets[name], limits, onSpawn, trace: true }),
    names: new Map(capture.resources.map(meta => [meta.binding_id, meta.resource])),
  }]));

  const diagnostics = [];
  const frozen = [];
  const sources = new Map();
  const seen = new Set();
  for (const spec of specs) {
    const problem = specProblem(spec, { batch, original, sets: resourceSets, seen });
    if (problem) { diagnostics.push(diag('case-invalid', problem, { case: spec?.case_id })); continue; }
    seen.add(spec.case_id);
    const { capture, executor, names } = captures.get(spec.resource_set ?? 'default');
    const route = capture.routes[`${spec.module}#${spec.steps[0].operation}`];
    const used = route.resources;
    const observed = [];
    const called = [];
    for (let run = 0; run < runs; run += 1) {
      const { seen: result, calls } = await runCase(executor, spec, names, used, run * CLOCK_SHIFT_MS);
      observed.push(result);
      called.push(calls);
    }

    const failed = observed.flatMap(seen => seen.steps).find(step => step.outcome.status !== 'returned' && step.outcome.status !== 'domain-error');
    if (failed) {
      diagnostics.push(diag('capture-failed', `Case ${spec.case_id} step ${failed.step_id} did not finish: ${failed.outcome.status} ${failed.outcome.error?.code ?? ''}. ${failed.outcome.error?.reason ?? ''}`.trim(),
        { case: spec.case_id, step: failed.step_id, status: failed.outcome.status, error: failed.outcome.error?.code ?? null }));
      continue;
    }
    if (!observed.every(seen => isDeepStrictEqual(seen, observed[0]))) {
      // The runs differ in their clock. When a run at the first run's time agrees with it, the clock is the reason.
      const clock = isDeepStrictEqual((await runCase(executor, spec, names, used, 0)).seen, observed[0]);
      const reason = clock ? 'gives a different result on another date or at another time' : 'gave different results from the same clean state';
      diagnostics.push(diag('unstable-case', `Case ${spec.case_id} ${reason}. Make it deterministic or review a comparison rule before freezing it.`,
        { case: spec.case_id, ...(clock ? { cause: 'clock' } : {}) }));
      continue;
    }
    const { steps, start, end } = observed[0];
    let conflict = false;
    for (const [index, step] of spec.steps.entries()) {
      if (step.expect === undefined) continue;
      const seenOutcome = wholeOutcome(steps[index].outcome);
      if (!isDeepStrictEqual(seenOutcome, step.expect)) {
        conflict = true;
        diagnostics.push(diag('observation-conflict', `Case ${spec.case_id} step ${step.step_id}: the original code disagrees with the approved expectation. The approved value is kept; review the difference.`,
          { case: spec.case_id, step: step.step_id, expected: step.expect, observed: seenOutcome }));
      }
    }
    if (conflict) continue;

    for (const pin of route.pins) sources.set(pin.path, pin.sha256);
    for (const input of capture.build_inputs) sources.set(input.path, input.sha256);
    const metas = used.map(name => capture.resources.find(meta => meta.resource === name));
    const modes = new Map(metas.map(meta => [meta.resource, meta.mode]));
    const open = metas.every(meta => meta.mode === 'simulation');
    const calls = spec.steps.map((_step, index) => callsOf(called.map(run => run[index]), open));
    frozen.push({
      case_id: spec.case_id, module: spec.module, origin: spec.origin, ref: spec.ref, summary: spec.summary, held_out: spec.held_out,
      initial_world: spec.initial_world ?? {},
      resources: metas.map(meta => ({ resource: meta.resource, mode: meta.mode, digest: meta.digest, ...stateOf(meta, start[meta.resource]) })),
      ...(used.length ? { final_resources: metas.map(meta => ({ resource: meta.resource, mode: meta.mode, ...stateOf(meta, end[meta.resource]) })) } : {}),
      runs,
      steps: spec.steps.map((step, index) => ({ step_id: step.step_id, operation: step.operation, input: step.input, outcome: wholeOutcome(steps[index].outcome),
        ...(used.length ? { effects: effectsOf(steps[index].receipts, used), trace: traceOf(steps[index].receipts, modes) } : {}),
        ...(calls[index] ? { calls: calls[index] } : {}) })),
    });
  }
  if (diagnostics.length) return { ...out, diagnostics };

  const body = {
    schema: CASES_SCHEMA, plan_id: plan.plan_id, batch: batch.id, batch_key: batch.key,
    sources: [...sources].sort(([a], [b]) => byString(a, b)).map(([path, sha]) => ({ path, sha256: sha })),
    rules: Object.keys(plainObject(results) ? results : {}).length ? { results } : {},
    cases: frozen,
  };
  const inventory = { ...body, inventory_id: inventoryId(body) };
  const problems = checkCaseInventory(inventory, { plan, batch });
  if (problems.length) return { ...out, diagnostics: problems };
  return { ...out, ok: true, inventory };
}
