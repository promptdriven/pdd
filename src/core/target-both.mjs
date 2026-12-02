// Prompt: prompts/cli/target-both.prompt.md

import { isDeepStrictEqual } from 'node:util';
import { exactValue, parseScenarioJson, stringifyScenarioJson } from '../runtime-seam.mjs';
import { executeCodeTestReport, writeLocalReport } from '../compiled-test.mjs';
import { plural } from '../shared/cli-format.mjs';

const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const capture = () => ({ text: '', write(value) { this.text += String(value); return true; } });
const RAN = new Set(['passed', 'failed']);
const checkKey = (stepId, check) => JSON.stringify([
  stepId,
  check.criterion_id,
  check.target ?? 'result',
  check.path,
  ...(check.json_path !== undefined ? [check.json_path] : []),
]);
const same = (a, b) => isDeepStrictEqual(exactValue(a), exactValue(b));

function parseJson(text) {
  const trimmed = text.trim();
  if (!trimmed) return null;
  try { return parseScenarioJson(trimmed); } catch {}
  const last = trimmed.split('\n').filter(Boolean).at(-1);
  if (!last) return null;
  try { return parseScenarioJson(last); } catch { return null; }
}

function interpreterJitRefusal(row) {
  if (row.jit_local === true) {
    return 'The interpreter row used local JIT compilation (jit_local: true) instead of the interpreter.';
  }
  if (row.execution_kind !== undefined && row.execution_kind !== 'interpreter') {
    return `The interpreter row reported execution_kind "${String(row.execution_kind)}" instead of "interpreter".`;
  }
  return null;
}

// One interpreter row per scenario test: which checks failed (with exact BigInt actual values),
// any explicit measured actuals on passed checks, and structural JIT/execution_kind guards.
function interpreterTests(report) {
  const tests = new Map();
  for (const row of Array.isArray(report?.rows) ? report.rows : []) {
    if (!object(row) || typeof row.test !== 'string') continue;
    const jitRefusal = interpreterJitRefusal(row);
    const failed = new Map();
    for (const check of Array.isArray(row.failed_checks) ? row.failed_checks : []) {
      if (!object(check) || typeof check.step_id !== 'string') continue;
      const key = checkKey(check.step_id, check);
      if (!failed.has(key)) failed.set(key, []);
      failed.get(key).push(check);
    }
    const passedActuals = new Map();
    const recordMeasured = (stepId, check) => {
      if (!object(check) || typeof stepId !== 'string' || !Object.hasOwn(check, 'actual')) return;
      const key = checkKey(stepId, check);
      if (!passedActuals.has(key)) passedActuals.set(key, []);
      passedActuals.get(key).push(check.actual);
    };
    if (Array.isArray(row.passed_checks)) {
      for (const check of row.passed_checks) recordMeasured(check?.step_id, check);
    }
    if (Array.isArray(row.steps)) {
      for (const step of row.steps) {
        if (!object(step) || typeof step.step_id !== 'string') continue;
        for (const check of Array.isArray(step.checks) ? step.checks : []) {
          if (check?.passed === true || check?.status === 'passed') recordMeasured(step.step_id, check);
        }
      }
    }
    // pdd test --json prints `reason` as {code, message}; older rows may carry a string.
    const reason = [row.why, row.reason, row.reason?.message, row.note?.message].find(text => typeof text === 'string' && text) ?? null;
    const listed = Array.isArray(row.failed_checks) ? row.failed_checks.length : 0;
    const named = [...failed.values()].reduce((sum, list) => sum + list.length, 0);
    const checksGiven = row.checks !== undefined && row.checks !== null;
    const validCounts = Number.isSafeInteger(row.checks?.passed) && Number.isSafeInteger(row.checks?.total)
      && row.checks.passed >= 0 && row.checks.total >= row.checks.passed;
    const checksPassed = validCounts ? row.checks.passed : null;
    const countsMatch = !checksGiven || (validCounts && row.checks.total - row.checks.passed === named);
    tests.set(row.test, {
      state: jitRefusal ? 'refused' : (typeof row.state === 'string' ? row.state : 'unknown'),
      jitRefusal,
      failed,
      passedActuals,
      reason,
      cached: row.cached === true,
      checksPassed,
      complete: named > 0 && named === listed && countsMatch,
      namesEvery: true,
    });
  }
  return tests;
}

function interpreterCheck(test, stepId, check, seen) {
  if (!test) return { status: 'not run', reason: 'The interpreter did not report this scenario.' };
  if (test.jitRefusal) return { status: 'not run', reason: test.jitRefusal };
  if (!RAN.has(test.state)) {
    return { status: 'not run', reason: `The interpreter reported ${test.state}${test.reason ? `: ${test.reason.replace(/\.$/, '')}` : ''}.` };
  }
  const key = checkKey(stepId, check);
  const failedList = test.failed.get(key) ?? [];
  const passedList = test.passedActuals.get(key) ?? [];
  const index = seen.get(key) ?? 0;
  seen.set(key, index + 1);
  if (test.state === 'failed' && index < failedList.length) {
    return { status: 'failed', actual: failedList[index].actual };
  }
  if (test.state === 'failed' && !test.namesEvery) {
    return { status: 'not run', reason: `The interpreter reported failed but did not name every failed check${test.reason ? `: ${test.reason.replace(/\.$/, '')}` : ''}.` };
  }
  if (index < passedList.length) {
    return { status: 'passed', actual: passedList[index] };
  }
  const op = check.op ?? 'equals';
  // Only an `equals` check mathematically implies actual === expected when passed; never fabricate actual for other operators.
  if (op === 'equals') return { status: 'passed', actual: check.expected };
  return { status: 'passed' };
}

const groupOf = (code, interpreter) => {
  if (code.status === 'not run' || interpreter.status === 'not run') return 'not compared';
  if (code.status !== interpreter.status) return 'disagree';
  if (code.status === 'failed' && !same(code.actual, interpreter.actual)) return 'disagree';
  return 'agree';
};

// A failed row names every failure only when each failed check points at a check of a code step (or a step the code did not run)
// and any reported checks.{passed,total} covers every ran code check not named as failed.
function markUnnamedFailures(tests, codeReport) {
  const codeSteps = new Map();
  for (const story of Array.isArray(codeReport?.stories) ? codeReport.stories : []) {
    for (const step of Array.isArray(story.steps) ? story.steps : []) {
      if (typeof step.scenario !== 'string') continue;
      const keys = new Map();
      const stepChecks = Array.isArray(step.checks) ? step.checks : [];
      let ranCheckCount = 0;
      for (const check of stepChecks) {
        const key = checkKey(step.step_id, check);
        keys.set(key, (keys.get(key) ?? 0) + 1);
        if (check.status !== 'not run') ranCheckCount++;
      }
      const stepRan = step.status !== 'not run' || ranCheckCount > 0;
      if (!codeSteps.has(step.scenario)) codeSteps.set(step.scenario, new Map());
      codeSteps.get(step.scenario).set(step.step_id, { ran: stepRan, keys, checkCount: stepRan ? ranCheckCount : 0 });
    }
  }
  for (const [scenario, test] of tests) {
    if (test.state !== 'failed') continue;
    const steps = codeSteps.get(scenario) ?? new Map();
    let failedOnRanSteps = 0;
    const matched = [...test.failed].every(([key, list]) => {
      const step = steps.get(list[0].step_id);
      if (!step) return false;
      if (!step.ran) return true;
      if ((step.keys.get(key) ?? 0) < list.length) return false;
      failedOnRanSteps += list.length;
      return true;
    });
    const ranChecks = [...steps.values()].reduce((sum, step) => sum + (step.ran ? step.checkCount : 0), 0);
    const coversRan = test.checksPassed === null || test.checksPassed >= ranChecks - failedOnRanSteps;
    test.namesEvery = test.complete && matched && coversRan;
  }
}

export function compareTargets(codeReport, interpreterReport) {
  const tests = interpreterTests(interpreterReport);
  const used = new Set();
  markUnnamedFailures(tests, codeReport);
  const stories = (Array.isArray(codeReport?.stories) ? codeReport.stories : []).map(story => {
    const checks = [];
    const notCompared = [];
    const states = new Map();
    for (const step of Array.isArray(story.steps) ? story.steps : []) {
      const scenario = typeof step.scenario === 'string' ? step.scenario : null;
      const test = scenario ? tests.get(scenario) : null;
      if (scenario) {
        used.add(scenario);
        states.set(scenario, test?.state ?? 'not reported');
      }
      const stepChecks = Array.isArray(step.checks) ? step.checks : [];
      if (step.status === 'not run' && !stepChecks.length) {
        notCompared.push({ scenario, step_id: step.step_id, side: 'code', reason: step.reason ?? 'not run' });
        continue;
      }
      const seen = new Map();
      for (const check of stepChecks) {
        const target = check.target ?? 'result';
        const op = check.op ?? 'equals';
        const code = check.status === 'not run'
          ? { status: 'not run', reason: check.reason ?? step.reason ?? 'not run' }
          : { status: check.status, ...(Object.hasOwn(check, 'actual') ? { actual: check.actual } : {}) };
        const interpreter = interpreterCheck(test, step.step_id, check, seen);
        const group = groupOf(code, interpreter);
        checks.push({
          scenario,
          step_id: step.step_id,
          criterion_id: check.criterion_id,
          target,
          path: check.path,
          ...(check.json_path !== undefined ? { json_path: check.json_path } : {}),
          ...(op !== 'equals' ? { op } : {}),
          expected: check.expected,
          group,
          code,
          interpreter,
        });
        if (group === 'not compared') {
          const codeUnrun = code.status === 'not run';
          notCompared.push({
            scenario,
            step_id: step.step_id,
            criterion_id: check.criterion_id,
            ...(target !== 'result' ? { target } : {}),
            path: check.path,
            side: codeUnrun ? 'code' : 'interpreter',
            reason: codeUnrun ? code.reason : interpreter.reason,
          });
        }
      }
    }
    const disagree = checks.filter(check => check.group === 'disagree');
    const status = disagree.length ? 'disagree' : notCompared.length || !checks.length ? 'not compared' : 'agree';
    return {
      story: story.story,
      status,
      code_status: story.status,
      interpreter_status: [...new Set(states.values())].join(', ') || 'not reported',
      differing_steps: [...new Set(disagree.map(check => `${check.scenario} · ${check.step_id}`))],
      differing_criteria: [...new Set(disagree.map(check => check.criterion_id))],
      checks,
      not_compared: notCompared,
    };
  });
  const extra = [...tests.keys()].filter(test => !used.has(test));
  if (extra.length) {
    stories.push({
      story: null,
      status: 'not compared',
      code_status: 'not run',
      interpreter_status: 'reported',
      differing_steps: [],
      differing_criteria: [],
      checks: [],
      not_compared: extra.map(scenario => ({ scenario, step_id: null, side: 'code', reason: 'Code did not select this scenario.' })),
    });
  }
  const all = stories.flatMap(story => story.checks);
  const count = group => all.filter(check => check.group === group).length;
  return {
    stories,
    summary: {
      compared: count('agree') + count('disagree'),
      agree: count('agree'),
      disagree: count('disagree'),
      not_compared: stories.reduce((sum, story) => sum + story.not_compared.length, 0),
    },
  };
}

const show = value => {
  const text = stringifyScenarioJson(value);
  return text === undefined ? 'missing' : text.length > 200 ? `${text.slice(0, 200)}…` : text;
};

function formatNotComparedItem(item) {
  const targetPrefix = item.target && item.target !== 'result' ? `${item.target}:` : '';
  const where = [
    item.scenario,
    item.step_id !== null && item.step_id !== item.scenario ? `step ${item.step_id}` : null,
    item.criterion_id ? `${item.criterion_id} ${targetPrefix}${item.path}` : null,
  ].filter(Boolean).join(' · ');
  return `  ${where}: not compared: ${item.side} not run: ${item.reason}`;
}

function textReport(report, { verbose = false } = {}) {
  const { summary } = report;
  const calls = report.interpreter.calls === null ? 'interpreter calls unknown' : plural(report.interpreter.calls, 'interpreter call');
  const lines = [`Target both: ${plural(summary.compared, 'check')} compared · ${summary.disagree} disagree · ${summary.agree} agree · ${summary.not_compared} not compared · ${calls}`];
  for (const story of report.stories) {
    lines.push(`${story.status.toUpperCase().padEnd(12)}  ${story.story ?? '(interpreter only)'}  (interpreter ${story.interpreter_status}, code ${story.code_status})`);
    for (const check of story.checks.filter(check => check.group === 'disagree')) {
      const op = check.op ?? 'equals';
      const targetPrefix = check.target && check.target !== 'result' ? `${check.target}:` : '';
      const side = value => {
        if (value.status !== 'passed') return show(value.actual);
        if (op === 'equals') return 'as expected';
        return Object.hasOwn(value, 'actual') && value.actual !== undefined ? `passed (${show(value.actual)})` : 'passed';
      };
      const expectedLabel = op === 'equals' ? `expected ${show(check.expected)}` : `expected (${op}) ${show(check.expected)}`;
      lines.push(`  ${check.scenario} · step ${check.step_id} · ${check.criterion_id} ${targetPrefix}${check.path}: ${expectedLabel}, interpreter ${side(check.interpreter)}, code ${side(check.code)}`);
    }
    if (verbose) {
      for (const item of story.not_compared) lines.push(formatNotComparedItem(item));
    } else {
      const grouped = new Map();
      for (const item of story.not_compared) {
        const key = `${item.side}\0${item.reason}`;
        if (!grouped.has(key)) grouped.set(key, { side: item.side, reason: item.reason, items: [] });
        grouped.get(key).items.push(item);
      }
      for (const group of grouped.values()) {
        if (group.items.length === 1) {
          lines.push(formatNotComparedItem(group.items[0]));
        } else {
          const unit = group.items.every(item => item.criterion_id) ? 'check' : 'step';
          lines.push(`  ${plural(group.items.length, unit)} not compared: ${group.side} not run: ${group.reason}`);
        }
      }
    }
  }
  if (report.interpreter.exit_code !== 0 && !report.interpreter.rows) {
    lines.push(`The interpreter run did not report results (exit ${report.interpreter.exit_code}); its messages are above.`);
  }
  return lines.join('\n') + '\n';
}

const INTERPRETER_OPTIONS = ['--fresh', '--max-calls', '--timeout'];

export async function runTargetBoth({ root, words = [], options = {}, json = false, verbose = false }, { stdout, stderr, env = process.env, check, codeTest, spawn } = {}) {
  const portsMode = options['--ports'] ?? null;
  let codeReport;

  if (codeTest) {
    const codeOut = capture();
    const codeExit = await codeTest({ root, words, json: true, ...(portsMode ? { ports: portsMode } : {}) }, { stdout: codeOut, stderr });
    if (codeExit === 2) return 2;
    codeReport = parseJson(codeOut.text);
  } else {
    const codeResult = await executeCodeTestReport({ root, words, ports: portsMode }, { ...(spawn ? { spawn } : {}) });
    if (codeResult.error) {
      stderr.write(`${codeResult.error}\n`);
      return 2;
    }
    if (!writeLocalReport(codeResult.root, ['code-test', 'latest.json'], stringifyScenarioJson(codeResult.report, 2) + '\n', stderr)) {
      return 1;
    }
    codeReport = codeResult.report;
  }

  if (!object(codeReport) || !Array.isArray(codeReport.stories)) {
    stderr.write('The code run did not produce a report.\n');
    return 3;
  }

  // Only after the free local run: the interpreter run may cost AI calls.
  // Always enforce --no-jit so the interpreter side never compares compiled code against local JIT output.
  const runCheck = check ?? (await import('../runtime-seam.mjs')).check;
  const interpreterOptions = Object.fromEntries(INTERPRETER_OPTIONS.filter(key => options[key] !== undefined).map(key => [key, options[key]]));
  const interpreterOut = capture();
  const interpreterExit = await runCheck(
    { words: [...words], options: { ...interpreterOptions, '--json': true, '--no-jit': true }, cwd: root },
    { stdout: interpreterOut, stderr, env },
  );
  const interpreterReport = parseJson(interpreterOut.text);
  const rows = object(interpreterReport) && Array.isArray(interpreterReport.rows) ? interpreterReport.rows : null;

  const compared = compareTargets(codeReport, rows ? interpreterReport : null);
  const calls = rows && rows.every(row => typeof row.calls === 'number') ? rows.reduce((sum, row) => sum + row.calls, 0) : rows ? null : 0;
  const report = {
    target: 'both',
    commit: codeReport.commit ?? null,
    dirty: codeReport.dirty ?? null,
    summary: compared.summary,
    interpreter: { exit_code: interpreterExit, batch: interpreterReport?.batch ?? null, calls, rows: rows ? rows.length : null },
    stories: compared.stories,
  };
  stdout.write(json ? stringifyScenarioJson(report) + '\n' : textReport(report, { verbose }));
  if (!rows?.length && ![0, 1].includes(interpreterExit)) return interpreterExit;
  const passed = report.commit
    && compared.summary.disagree === 0
    && compared.summary.not_compared === 0
    && compared.summary.compared > 0
    && compared.stories.every(story => story.code_status === 'passed' && story.interpreter_status === 'passed');
  return passed ? 0 : 1;
}
