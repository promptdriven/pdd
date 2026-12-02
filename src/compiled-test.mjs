// Prompt: prompts/cli/compiled-test.prompt.md

import { spawnSync } from 'node:child_process';
import { mkdirSync, writeFileSync, lstatSync, statSync, realpathSync } from 'node:fs';
import { join, resolve, relative, sep, dirname } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import {
  findTests, selectTests, readPrompt, scenarioShapeRefusal, storyCriteria,
  checkInput, createStrictSourceAccess, preflight, parseScenarioJson, stringifyScenarioJson,
} from './runtime-seam.mjs';
import { compileScenarioText } from './scenario-compile.mjs';
import { formatGitRequiredError, plural } from './shared/cli-format.mjs';
import { classifyTargetedScenarioCriteria } from './core/test-ergonomics.mjs';
import { loadCodeConfig, resolveCodeBinding } from './core/code-binding.mjs';
import { checkSupportError, evaluateCodeCheck, resolveStepInputRefs } from './core/code-checks.mjs';
import {
  buildHttpRequest, createHttpSession, createMcpSession, parseHttpRouteTitle, runCliStep,
} from './core/code-transports.mjs';

export { runCliStep };

const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const unrun = (step, reason) => ({ step_id: step?.step_id, status: 'not run', reason });
const missingCommand = entry =>
  `CLI implementation command is missing or unsupported. ${entry} has no Runtime interface, so add "code": {"commands": {"${entry}": "COMMAND"}} to pdd.json (whitespace-separated argv, no shell).`;

const PLAIN_CLI_INPUT_SCHEMA = {
  type: 'object',
  properties: { argv: { type: 'array', items: { type: 'string' } }, stdin: { type: 'string' } },
  required: ['argv'],
  additionalProperties: false,
};
const PLAIN_HTTP_INPUT_SCHEMA = {
  type: 'object',
  properties: {
    method: { type: 'string' },
    path: { type: 'string' },
    query: { type: 'object' },
    headers: { type: 'object' },
    params: { type: 'object' },
    body: {},
  },
  additionalProperties: false,
};
const CLI_RESULT_PATHS = new Set(['', '/stdout', '/stderr', '/exit_code']);

function isValidCliInput(input) {
  return object(input)
    && Array.isArray(input.argv)
    && input.argv.every(x => typeof x === 'string')
    && (input.stdin === undefined || typeof input.stdin === 'string')
    && Object.keys(input).every(k => k === 'argv' || k === 'stdin');
}

function hasWorldOrCallsCheck(checks) {
  return checks.some(c =>
    c.target === 'world' || c.target === 'calls'
    || c.ref_target === 'world' || c.ref_target === 'calls'
    || (object(c.value) && (c.value.ref_target === 'world' || c.value.ref_target === 'calls')),
  );
}

function validateStepPlan(step, doc, found, root, ctx) {
  if (!object(doc.initial_world) || (doc.simulation !== undefined && !object(doc.simulation))) {
    return { unrun: unrun(step, 'Scenario world and port simulation are not supported.') };
  }

  let prompt;
  try {
    prompt = readPrompt(root, found.visible, step.entry_path, found.workspace);
  } catch {
    return { unrun: unrun(step, 'Entry prompt is unavailable.') };
  }

  const plain = prompt.error === 'interface-missing' && prompt.interface === undefined;
  let iface = null;
  let entry = null;
  let isCliConvention = false;
  let isHttpRoute = false;

  if (!plain) {
    iface = prompt.interface;
    if (!object(iface) || !Array.isArray(iface.entries) || !iface.entries.every(object)
      || !['resources', 'calls'].every(key => iface[key] === undefined || Array.isArray(iface[key]))
      || !Array.isArray(iface.conventions) || !iface.conventions.every(object)) {
      return { unrun: unrun(step, 'Entry interface is malformed.') };
    }
    const index = iface.entries.findIndex(item => item.operation === step.operation);
    if (index < 0) return { unrun: unrun(step, 'Entry is unavailable.') };
    entry = iface.entries[index];
    if (!object(entry.input_schema) || !object(entry.result_schema)) {
      return { unrun: unrun(step, 'Entry schemas are missing or malformed.') };
    }
    isCliConvention = ['input_schema', 'result_schema'].every(key =>
      iface.conventions.some(c => c.path === `/entries/${index}/${key}` && c.convention === 'cli'),
    );
    isHttpRoute = Boolean(parseHttpRouteTitle(entry.input_schema.title));
  }

  const resolvedBinding = resolveCodeBinding({
    entryPath: step.entry_path,
    entry,
    codeConfig: ctx.codeConfig,
  });
  const binding = resolvedBinding.binding;
  const portsMode = ctx.portsMode ?? binding?.ports ?? 'sim';

  if (portsMode !== 'real') {
    if (step.simulation_overrides !== undefined && (!object(step.simulation_overrides) || Object.keys(step.simulation_overrides).length)) {
      return { unrun: unrun(step, 'Step simulation overrides are not supported.') };
    }
    if (Object.keys(doc.initial_world).length || (doc.simulation !== undefined && Object.keys(doc.simulation).length)) {
      return { unrun: unrun(step, 'Scenario world and port simulation are not supported.') };
    }
    if (!plain && (iface.resources?.length || iface.calls?.length)) {
      return { unrun: unrun(step, 'Entry resources or calls cannot be supplied to code.') };
    }
  } else if (step.simulation_overrides !== undefined && !object(step.simulation_overrides) && !Array.isArray(step.simulation_overrides)) {
    return { unrun: unrun(step, 'Step simulation overrides are malformed.') };
  }

  if (!Array.isArray(step.checks) || !step.checks.length) {
    return { unrun: unrun(step, 'A check is unsupported.') };
  }
  for (const check of step.checks) {
    const err = checkSupportError(check);
    if (err) return { unrun: unrun(step, err) };
  }
  if (portsMode !== 'real' && hasWorldOrCallsCheck(step.checks)) {
    return { unrun: unrun(step, 'World and calls checks require a port simulator or --ports real.') };
  }

  // Determine target kind and check interface/config compatibility.
  let kind = binding?.kind ?? null;
  if (kind === 'door') {
    return { unrun: unrun(step, 'Door target execution requires a scenario kernel door runtime.') };
  }
  if (!plain && isCliConvention && kind && kind !== 'cli') {
    return { unrun: unrun(step, 'CLI implementation command is missing or unsupported.') };
  }
  if (!kind) {
    if (!plain) {
      if (resolvedBinding.error) {
        return { unrun: unrun(step, `CLI implementation command is missing or unsupported: ${resolvedBinding.error}`) };
      }
      if (!isCliConvention && !isHttpRoute) {
        return { unrun: unrun(step, 'Entry is not a CLI.') };
      }
      return { unrun: unrun(step, isCliConvention ? 'CLI implementation command is missing or unsupported.' : `Target binding is missing for ${step.entry_path}.`) };
    }
    // Plain-Markdown prompt without explicit binding: validate CLI step shape before reporting missing pdd.json command (#3641).
    if (!isValidCliInput(step.input)) return { unrun: unrun(step, 'CLI input is unsupported.') };
    if (step.checks.some(c => c.target === 'result' && !CLI_RESULT_PATHS.has(c.path))) {
      return { unrun: unrun(step, 'A check is unsupported.') };
    }
    if (resolvedBinding.error) {
      return { unrun: unrun(step, `CLI implementation command is missing or unsupported: ${resolvedBinding.error}`) };
    }
    return { unrun: unrun(step, missingCommand(step.entry_path)) };
  }

  const inputSchema = entry?.input_schema ?? (kind === 'http' ? PLAIN_HTTP_INPUT_SCHEMA : PLAIN_CLI_INPUT_SCHEMA);

  if (kind === 'cli') {
    if (Object.hasOwn(step, 'expected_error')) {
      return { unrun: unrun(step, 'Expected-error steps are unsupported.') };
    }
    if (step.checks.some(c => c.target === 'result' && !CLI_RESULT_PATHS.has(c.path))) {
      return { unrun: unrun(step, 'A check is unsupported.') };
    }
  }

  return {
    plan: {
      kind,
      binding,
      portsMode,
      plain,
      entry,
      inputSchema,
    },
  };
}

function validateResolvedInput(step, plan, resolvedInput) {
  if (plan.kind === 'cli') {
    if (!plan.plain) {
      const admission = checkInput(resolvedInput, plan.entry.input_schema, 0);
      if (admission.refusals.length || admission.warnings.length) {
        return 'CLI input schema cannot admit this input.';
      }
    }
    if (!isValidCliInput(resolvedInput)) return 'CLI input is unsupported.';
    return null;
  }
  if (plan.kind === 'http') {
    const req = buildHttpRequest(resolvedInput, { entry: plan.entry, baseUrl: 'http://127.0.0.1', defaultHeaders: plan.binding.headers });
    if (!req.ok) return req.reason;
    return null;
  }
  if (plan.kind === 'mcp') {
    if (!object(resolvedInput)) return 'MCP step input must be an object.';
    return null;
  }
  return `Unsupported target kind "${plan.kind}".`;
}

function gradeStepChecks(step, observation) {
  const checks = step.checks.map(check => evaluateCodeCheck(check, observation));
  const expectedError = Object.hasOwn(step, 'expected_error');
  const unexpectedSuccess = expectedError && !observation.hasError;
  const unexpectedError = !expectedError && observation.hasError;

  const hasFailed = unexpectedSuccess || unexpectedError || checks.some(c => c.status === 'failed');
  const unrunChecks = checks.filter(c => c.status === 'not run');
  if (hasFailed) {
    return {
      step_id: step.step_id,
      status: 'failed',
      ...(unexpectedError && observation.error ? { error: observation.error } : {}),
      checks,
    };
  }
  if (unrunChecks.length) {
    const reasons = [...new Set(unrunChecks.map(c => c.reason).filter(Boolean))];
    return {
      step_id: step.step_id,
      status: 'not run',
      reason: reasons.join('; ') || 'One or more checks could not run.',
      checks,
    };
  }
  return {
    step_id: step.step_id,
    status: 'passed',
    checks,
  };
}

function prepareSelection({ root, words, implementationRoot = null }, { spawn = spawnSync, preflightFn = preflight } = {}) {
  const cwd = root;
  const fail = error => ({ error, exit: 2, report: null, runs: [] });
  const top = spawn('git', ['rev-parse', '--show-toplevel'], { cwd: root, encoding: 'utf8' });
  if (top.status !== 0 || !top.stdout?.trim()) return fail(formatGitRequiredError('pdd test --target code'));
  root = top.stdout.trim();
  const found = findTests({ root, excludeFixtureProjects: words.length === 0 });
  const directories = new Set();
  const normalized = words.map(word => {
    const path = resolve(realpathSync(cwd), word);
    const rel = relative(realpathSync(root), path).split(sep).join('/');
    const inside = rel !== '..' && !rel.startsWith('../');
    let directory = false;
    try { directory = inside && statSync(path).isDirectory(); } catch {}
    if (directory) directories.add(rel || '.');
    return word.includes('/') || found.visible.has(rel) || directory ? (rel || '.') : word;
  });
  const missing = (found.untested ?? []).filter(item =>
    !words.length || [...directories].some(dir => dir === '.' || item.storyPath.startsWith(dir.replace(/\/$/, '') + '/')),
  );
  const selection = selectTests(found, normalized);
  selection.unknown = selection.unknown.filter(word =>
    !directories.has(word) || !missing.some(item => word === '.' || item.storyPath.startsWith(word.replace(/\/$/, '') + '/')),
  );
  if (selection.unknown.length || selection.untested.length || (!selection.selected.length && !missing.length)) {
    const missingNames = [...selection.unknown, ...selection.untested].join(', ');
    return fail(missingNames ? `No selected Story tests: ${missingNames}` : 'No Story tests found in this repository.');
  }

  const git = spawn('git', ['rev-parse', 'HEAD'], { cwd: root, encoding: 'utf8' });
  const commit = git.status === 0 ? git.stdout.trim() : null;
  const state = spawn('git', ['status', '--porcelain', '--untracked-files=normal'], { cwd: root, encoding: 'utf8' });
  const dirty = state.status === 0 ? Boolean(state.stdout.trim()) : null;
  const source = createStrictSourceAccess(root, found.workspace).sourceFilePort(found.visible);
  const codeConfig = loadCodeConfig(source, found.visible);
  const runIn = implementationRoot ?? root;

  const explicitScenarioPaths = new Set(
    normalized
      .map(w => (typeof w === 'string' ? w.replace(/^\.\//, '') : ''))
      .filter(w => w.endsWith('.json') && selection.selected.some(t => t.path === w)),
  );
  const selectedByStory = new Map();
  for (const test of selection.selected) {
    if (test.storyPath) {
      if (!selectedByStory.has(test.storyPath)) selectedByStory.set(test.storyPath, []);
      selectedByStory.get(test.storyPath).push(test);
    }
  }

  // Batch one preflight pass covering all selected tests plus siblings for explicitly targeted slices (O(K), not O(K^2)).
  const preflightPool = [];
  const preflightSeen = new Set();
  const addToPreflightPool = candidate => {
    if (!candidate || typeof candidate.path !== 'string' || preflightSeen.has(candidate.path)) return;
    preflightSeen.add(candidate.path);
    preflightPool.push(candidate);
  };
  const explicitStories = new Set();
  for (const test of selection.selected) {
    addToPreflightPool(test);
    if (explicitScenarioPaths.has(test.path) && test.storyPath) explicitStories.add(test.storyPath);
  }
  if (explicitStories.size) {
    for (const candidate of found.tests ?? []) {
      if (candidate.storyPath && explicitStories.has(candidate.storyPath)) addToPreflightPool(candidate);
    }
  }

  const preflightByPath = new Map();
  if (preflightPool.length) {
    try {
      const batched = preflightFn({ root, found, selected: preflightPool, allowMissingInterfaces: true });
      for (let i = 0; i < preflightPool.length; i++) {
        preflightByPath.set(preflightPool[i].path, { ok: true, row: batched.rows[i] });
      }
    } catch {
      for (const candidate of preflightPool) {
        try {
          const single = preflightFn({ root, found, selected: [candidate], allowMissingInterfaces: true });
          preflightByPath.set(candidate.path, { ok: true, row: single.rows[0] });
        } catch (err) {
          preflightByPath.set(candidate.path, { ok: false, error: err });
        }
      }
    }
  }
  const admissionFor = candidate => {
    const cached = preflightByPath.get(candidate.path);
    if (cached) {
      if (!cached.ok) throw cached.error;
      return cached.row;
    }
    const row = preflightFn({ root, found, selected: [candidate], allowMissingInterfaces: true }).rows[0];
    preflightByPath.set(candidate.path, { ok: true, row });
    return row;
  };

  const storySourceCache = new Map();
  const readStorySource = storyPath => {
    if (!storySourceCache.has(storyPath)) {
      const content = source.read({ path: storyPath }).content;
      storySourceCache.set(storyPath, { content, list: storyCriteria(content) });
    }
    return storySourceCache.get(storyPath);
  };

  const compiledCache = new Map();
  const compileCandidate = candidate => {
    if (compiledCache.has(candidate.path)) return compiledCache.get(candidate.path);
    const raw = source.read({ path: candidate.path }).content;
    const { content: storySource, list: storyList } = readStorySource(candidate.storyPath);
    const compiled = compileScenarioText(raw, { path: candidate.path, storyPath: candidate.storyPath, storySource });
    const parsedDoc = compiled.refusal ? null : parseScenarioJson(compiled.text);
    const result = { compiled, parsedDoc, storyList };
    compiledCache.set(candidate.path, result);
    return result;
  };

  const checkedTextsCache = new Map();
  const checkedCriterionTextsFor = candidate => {
    if (checkedTextsCache.has(candidate.path)) return checkedTextsCache.get(candidate.path);
    let checkedTexts = new Set();
    try {
      if (!candidate.error && !scenarioShapeRefusal(candidate.doc, candidate.path)) {
        const admission = admissionFor(candidate);
        if (!admission.refusals.length && !admission.native_only?.length) {
          const { compiled, parsedDoc, storyList } = compileCandidate(candidate);
          if (!compiled.refusal && parsedDoc
            && isDeepStrictEqual(compiled.doc, candidate.doc)
            && storyList.length
            && isDeepStrictEqual([...storyList].sort(), parsedDoc.criteria.map(c => c.text).sort())) {
            const notCheckedIds = new Set((admission.not_checked ?? []).map(item => item.criterion_id));
            for (const criterion of parsedDoc.criteria) {
              if (!notCheckedIds.has(criterion.id)) checkedTexts.add(criterion.text);
            }
          }
        }
      }
    } catch {
      checkedTexts = new Set();
    }
    checkedTextsCache.set(candidate.path, checkedTexts);
    return checkedTexts;
  };

  const siblingCoveredCache = new Map();
  const siblingCheckedIdsFor = (test, doc, pool) => {
    const key = `${test.path}\0${pool === found.tests ? 'all' : 'sel'}`;
    if (siblingCoveredCache.has(key)) return siblingCoveredCache.get(key);
    const idByText = new Map(doc.criteria.map(c => [c.text, c.id]));
    const coveredIds = new Set();
    for (const sib of pool) {
      if (sib.path === test.path || sib.storyPath !== test.storyPath) continue;
      for (const text of checkedCriterionTextsFor(sib)) {
        const matchedId = idByText.get(text);
        if (matchedId) coveredIds.add(matchedId);
      }
    }
    siblingCoveredCache.set(key, coveredIds);
    return coveredIds;
  };

  const preparedTests = [];
  for (const test of selection.selected) {
    const story = test.storyPath ?? test.path;
    let refusal = test.error || scenarioShapeRefusal(test.doc, test.path);
    let doc = null;
    let admission = null;
    let nativeOnlyReason = null;
    try {
      admission = admissionFor(test);
      if (admission.native_only?.length) {
        nativeOnlyReason = `Native-only interface: ${admission.native_only.map(item => item.reason).join('; ')}`;
      } else {
        if (admission.refusals.length) refusal = true;
        const { compiled, parsedDoc, storyList } = compileCandidate(test);
        if (compiled.refusal || !parsedDoc) refusal = true;
        else {
          doc = parsedDoc;
          if (!isDeepStrictEqual(compiled.doc, test.doc) || !storyList.length || !isDeepStrictEqual([...storyList].sort(), doc.criteria.map(c => c.text).sort())) {
            refusal = true;
          }
          for (const step of doc.steps) source.read({ path: step.entry_path });
        }
      }
    } catch {
      refusal = true;
    }
    let siblingCoverageValid = false;
    if (!nativeOnlyReason && !refusal && admission?.not_checked?.length) {
      const notCheckedIds = new Set(admission.not_checked.map(item => item.criterion_id));
      const storyCriteriaIds = doc.criteria.map(c => c.id);
      const ownCheckedIds = storyCriteriaIds.filter(id => !notCheckedIds.has(id));
      if (explicitScenarioPaths.has(test.path)) {
        const siblingIds = siblingCheckedIdsFor(test, doc, found.tests);
        const cls = classifyTargetedScenarioCriteria({
          explicit_scenario_paths: [...explicitScenarioPaths],
          target_test_path: test.path,
          story_criteria_ids: storyCriteriaIds,
          own_checked_ids: ownCheckedIds,
          sibling_checked_ids: [...siblingIds],
        });
        siblingCoverageValid = cls.can_pass_as_targeted_slice;
      } else {
        const selectedSiblings = selectedByStory.get(test.storyPath) ?? [];
        if (selectedSiblings.length > 1) {
          const siblingIds = siblingCheckedIdsFor(test, doc, selectedSiblings);
          siblingCoverageValid = ownCheckedIds.length > 0 && storyCriteriaIds.every(id => !notCheckedIds.has(id) || siblingIds.has(id));
        }
      }
      if (!siblingCoverageValid) refusal = true;
    }
    preparedTests.push({ test, story, doc, refusal, nativeOnlyReason, siblingCoverageValid });
  }

  return {
    error: null,
    root,
    runIn,
    commit,
    dirty,
    found,
    selection,
    missing,
    codeConfig,
    preparedTests,
  };
}

function finalizeReport(prep, groups, runs, portsMode) {
  const stories = [...groups].map(([story, entries]) => {
    const steps = entries.map(entry => (entry.scenario ? { ...entry.step, scenario: entry.scenario } : entry.step));
    return {
      story,
      status: steps.some(s => s.status === 'failed') ? 'failed'
        : steps.every(s => s.status === 'passed') ? 'passed' : 'not run',
      steps,
    };
  });
  const report = {
    target: 'code',
    commit: prep.commit,
    dirty: prep.dirty,
    ai_calls: 0,
    ...(portsMode === 'real' ? { ports: 'real' } : {}),
    stories,
  };
  const allPassed = stories.length > 0 && stories.every(row => row.status === 'passed');
  const noneRan = stories.length > 0 && stories.every(row =>
    row.steps.length > 0 && row.steps.every(step =>
      step.status === 'not run' && !(step.checks?.some(check => check.status === 'passed' || check.status === 'failed')),
    ),
  );
  return {
    exit: allPassed ? 0 : (noneRan ? 5 : 1),
    report,
    runs,
    error: null,
    root: prep.root,
    groups,
    found: prep.found,
    selected: prep.selection.selected,
  };
}

function sessionKeyFor(plan, cwd) {
  return JSON.stringify([plan.kind, plan.binding.command, plan.binding.url, plan.binding.ready, plan.binding.env, cwd]);
}

function recordRunEntry(runs, where, step, plan, input) {
  if (plan.kind !== 'cli' && plan.kind !== 'http') return;
  runs.push({
    ...where,
    step_id: step.step_id,
    entry_path: step.entry_path,
    operation: step.operation,
    kind: plan.kind,
    binding: plan.binding,
    words: plan.binding.command ?? [],
    input,
    input_schema: plan.inputSchema,
  });
}

// Synchronous report for dry selection and CLI-only callers.
export function codeTestReport({ root, words, implementationRoot = null, dry = false, ports = null }, { spawn = spawnSync, preflight: preflightFn = preflight } = {}) {
  const prep = prepareSelection({ root, words, implementationRoot }, { spawn, preflightFn });
  if (prep.error) return prep;

  const runs = [];
  const groups = new Map();
  for (const item of prep.missing) {
    groups.set(item.storyPath, [{ scenario: null, step: unrun({ step_id: item.storyPath }, item.line) }]);
  }
  const ctx = { codeConfig: prep.codeConfig, portsMode: ports };

  for (const item of prep.preparedTests) {
    const { test, story, doc, refusal, nativeOnlyReason, siblingCoverageValid } = item;
    const steps = groups.get(story) ?? [];
    if (nativeOnlyReason) {
      steps.push({ scenario: test.path, step: unrun({ step_id: test.path }, nativeOnlyReason) });
      groups.set(story, steps);
      continue;
    }
    if (refusal) {
      steps.push({ scenario: test.path, step: unrun({ step_id: test.path }, 'Scenario is invalid or unavailable.') });
      groups.set(story, steps);
      continue;
    }
    const covered = new Set(doc.steps.flatMap(step => step.checks.map(check => check.criterion_id)));
    if (!siblingCoverageValid && doc.criteria.some(criterion => !covered.has(criterion.id))) {
      steps.push({ scenario: test.path, step: unrun({ step_id: test.path }, 'A Story criterion has no check.') });
    }

    const priorResults = new Map();
    for (const step of doc.steps) {
      const validated = validateStepPlan(step, doc, prep.found, prep.root, ctx);
      if (validated.unrun) {
        steps.push({ scenario: test.path, step: validated.unrun });
        continue;
      }
      const { plan } = validated;
      const inputCheck = dry ? { ok: true, value: step.input } : resolveStepInputRefs(step.input, priorResults);
      if (!inputCheck.ok) {
        steps.push({ scenario: test.path, step: unrun(step, inputCheck.reason) });
        continue;
      }
      const inputErr = validateResolvedInput(step, plan, inputCheck.value);
      if (inputErr) {
        steps.push({ scenario: test.path, step: unrun(step, inputErr) });
        continue;
      }
      recordRunEntry(runs, { story, scenario: test.path }, step, plan, inputCheck.value);
      if (dry) {
        steps.push({ scenario: test.path, step: unrun(step, 'Selection only.') });
        continue;
      }
      if (plan.kind !== 'cli') {
        steps.push({ scenario: test.path, step: unrun(step, `Target kind "${plan.kind}" requires async executeCodeTestReport.`) });
        continue;
      }
      const actual = runCliStep({
        words: plan.binding.command,
        input: inputCheck.value,
        cwd: prep.runIn,
        env: Object.keys(plan.binding.env).length ? { ...process.env, ...plan.binding.env } : undefined,
        ...(plan.binding.timeout_ms ? { timeoutMs: plan.binding.timeout_ms } : {}),
      }, { spawn });
      if (actual.not_run) {
        steps.push({ scenario: test.path, step: unrun(step, actual.not_run) });
        continue;
      }
      priorResults.set(step.step_id, { result: actual });
      const graded = gradeStepChecks(step, {
        result: actual,
        error: null,
        hasError: false,
        input: inputCheck.value,
        world: undefined,
        calls: undefined,
        worldAvailable: false,
        callsAvailable: false,
      });
      steps.push({ scenario: test.path, step: graded });
    }
    groups.set(story, steps);
  }
  return finalizeReport(prep, groups, runs, ports);
}

// Full async execution pipeline supporting cli, http, mcp, --ports real, and exact-BigInt in-memory reports.
export async function executeCodeTestReport(
  { root, words, implementationRoot = null, dry = false, ports = null },
  { spawn = spawnSync, asyncSpawn = undefined, preflight: preflightFn = preflight } = {},
) {
  const prep = prepareSelection({ root, words, implementationRoot }, { spawn, preflightFn });
  if (prep.error) return prep;

  const runs = [];
  const groups = new Map();
  for (const item of prep.missing) {
    groups.set(item.storyPath, [{ scenario: null, step: unrun({ step_id: item.storyPath }, item.line) }]);
  }
  const ctx = { codeConfig: prep.codeConfig, portsMode: ports };

  for (const item of prep.preparedTests) {
    const { test, story, doc, refusal, nativeOnlyReason, siblingCoverageValid } = item;
    const steps = groups.get(story) ?? [];
    if (nativeOnlyReason) {
      steps.push({ scenario: test.path, step: unrun({ step_id: test.path }, nativeOnlyReason) });
      groups.set(story, steps);
      continue;
    }
    if (refusal) {
      steps.push({ scenario: test.path, step: unrun({ step_id: test.path }, 'Scenario is invalid or unavailable.') });
      groups.set(story, steps);
      continue;
    }
    const covered = new Set(doc.steps.flatMap(step => step.checks.map(check => check.criterion_id)));
    if (!siblingCoverageValid && doc.criteria.some(criterion => !covered.has(criterion.id))) {
      steps.push({ scenario: test.path, step: unrun({ step_id: test.path }, 'A Story criterion has no check.') });
    }

    const sessions = new Map();
    const priorResults = new Map();
    try {
      for (const step of doc.steps) {
        const validated = validateStepPlan(step, doc, prep.found, prep.root, ctx);
        if (validated.unrun) {
          steps.push({ scenario: test.path, step: validated.unrun });
          continue;
        }
        const { plan } = validated;
        const inputCheck = dry ? { ok: true, value: step.input } : resolveStepInputRefs(step.input, priorResults);
        if (!inputCheck.ok) {
          steps.push({ scenario: test.path, step: unrun(step, inputCheck.reason) });
          continue;
        }
        const inputErr = validateResolvedInput(step, plan, inputCheck.value);
        if (inputErr) {
          steps.push({ scenario: test.path, step: unrun(step, inputErr) });
          continue;
        }
        recordRunEntry(runs, { story, scenario: test.path }, step, plan, inputCheck.value);
        if (dry) {
          steps.push({ scenario: test.path, step: unrun(step, 'Selection only.') });
          continue;
        }

        let outcome;
        if (plan.kind === 'cli') {
          const actual = runCliStep({
            words: plan.binding.command,
            input: inputCheck.value,
            cwd: prep.runIn,
            env: Object.keys(plan.binding.env).length ? { ...process.env, ...plan.binding.env } : undefined,
            ...(plan.binding.timeout_ms ? { timeoutMs: plan.binding.timeout_ms } : {}),
          }, { spawn });
          outcome = actual.not_run ? { not_run: actual.not_run } : { result: actual };
        } else if (plan.kind === 'http' || plan.kind === 'mcp') {
          const sKey = sessionKeyFor(plan, prep.runIn);
          let session = sessions.get(sKey);
          if (!session) {
            const factory = plan.kind === 'http' ? createHttpSession : createMcpSession;
            session = await factory(plan.binding, {
              cwd: prep.runIn,
              ...(asyncSpawn ? { spawn: asyncSpawn } : {}),
            });
            sessions.set(sKey, session);
          }
          if (!session.ok) {
            outcome = { not_run: session.not_run };
          } else {
            outcome = await session.invoke(
              { ...step, input: inputCheck.value },
              { entry: plan.entry },
            );
          }
        } else {
          outcome = { not_run: `Unsupported target kind "${plan.kind}".` };
        }

        if (outcome.not_run) {
          priorResults.set(step.step_id, { not_run: true });
          steps.push({ scenario: test.path, step: unrun(step, outcome.not_run) });
          continue;
        }

        const hasError = outcome.error !== undefined && outcome.error !== null;
        priorResults.set(step.step_id, hasError ? { error: outcome.error } : { result: outcome.result });
        const graded = gradeStepChecks(step, {
          result: hasError ? undefined : outcome.result,
          error: hasError ? outcome.error : null,
          hasError,
          input: inputCheck.value,
          world: undefined,
          calls: undefined,
          worldAvailable: false,
          callsAvailable: false,
        });
        steps.push({ scenario: test.path, step: graded });
      }
    } finally {
      for (const session of sessions.values()) {
        if (session?.ok && typeof session.close === 'function') {
          await session.close();
        }
      }
    }
    groups.set(story, steps);
  }
  return finalizeReport(prep, groups, runs, ports);
}

export function writeLocalReport(root, parts, text, stderr) {
  const paths = [join(root, '.pdd')];
  let dir = join(root, '.pdd');
  for (const part of parts) {
    dir = join(dir, part);
    paths.push(dir);
  }
  for (const path of [join(root, '.pdd', '.gitignore'), ...paths]) {
    try {
      if (lstatSync(path).isSymbolicLink()) {
        stderr.write('Code test result path is a symbolic link.\n');
        return false;
      }
    } catch (error) {
      if (error.code !== 'ENOENT') throw error;
    }
  }
  mkdirSync(dirname(dir), { recursive: true });
  try {
    writeFileSync(join(root, '.pdd', '.gitignore'), '*\n', { flag: 'wx' });
  } catch (error) {
    if (error.code !== 'EEXIST') throw error;
  }
  writeFileSync(dir, text);
  return true;
}

export async function runCompiledTest({ root, words, json, verbose = false, ports = null }, { stdout, stderr, spawn = spawnSync } = {}) {
  const result = await executeCodeTestReport({ root, words, ports }, { spawn });
  if (result.error) {
    stderr.write(`${result.error}\n`);
    return 2;
  }
  const { report, groups } = result;
  const { commit, dirty, stories } = report;
  root = result.root;
  if (!writeLocalReport(root, ['code-test', 'latest.json'], stringifyScenarioJson(report, 2) + '\n', stderr)) return 1;
  if (json) {
    stdout.write(stringifyScenarioJson(report) + '\n');
  } else {
    const commitLabel = commit ? (verbose ? commit : commit.slice(0, 7)) : 'no commits';
    let anyNotRun = false;
    for (const row of stories) {
      stdout.write(`${row.status.toUpperCase()}  ${row.story}  ${commitLabel}  ${dirty === null ? 'dirty unknown' : dirty ? 'dirty' : 'clean'}\n`);
      const entries = groups.get(row.story) ?? [];
      const skippedByReason = new Map();
      const checkDetails = [];
      for (const { scenario, step } of entries) {
        if (step.status === 'not run') anyNotRun = true;
        if (step.reason && !step.checks?.length) {
          if (verbose) {
            checkDetails.push(`  ${step.step_id}: not run: ${step.reason}\n`);
          } else {
            if (!skippedByReason.has(step.reason)) skippedByReason.set(step.reason, []);
            skippedByReason.get(step.reason).push(step.step_id);
          }
          continue;
        }
        for (const check of step.checks ?? []) {
          const targetPrefix = check.target && check.target !== 'result' ? `${check.target}:` : '';
          if (check.status === 'failed') {
            checkDetails.push(`  ${scenario} · step ${step.step_id} · ${check.criterion_id} ${targetPrefix}${check.path}: expected ${stringifyScenarioJson(check.expected)}, actual ${stringifyScenarioJson(check.actual)}\n`);
          } else if (check.status === 'not run') {
            anyNotRun = true;
            checkDetails.push(`  ${scenario} · step ${step.step_id} · ${check.criterion_id} ${targetPrefix}${check.path}: not run: ${check.reason}\n`);
          }
        }
      }
      for (const [reason, stepIds] of skippedByReason) {
        if (stepIds.length === 1) stdout.write(`  ${stepIds[0]}: not run: ${reason}\n`);
        else stdout.write(`  ${plural(stepIds.length, 'step')} not run: ${reason}\n`);
      }
      for (const line of checkDetails) stdout.write(line);
    }
    if (anyNotRun) {
      stdout.write('Hint: --target code is for stateless CLI prompts; use pdd prove or pdd test for UI/stateful Stories.\n');
    }
    if (!commit && result.exit === 0 && stderr) {
      stderr.write('Note: this repository has no commits yet; commit hash is omitted from the report.\n');
    }
  }
  return result.exit;
}
