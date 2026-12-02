// Prompt: prompts/cli/blind-build.prompt.md

import { spawn as nodeSpawn, spawnSync } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { closeSync, existsSync, mkdirSync, openSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { tmpdir as osTmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import { executeCodeTestReport, runCliStep, writeLocalReport } from '../compiled-test.mjs';
import { captureSource, checkInput, exactValue, parseScenarioJson, stringifyScenarioJson } from '../runtime-seam.mjs';
import { agentCommand, executableMissing, jobEnvironment } from '../shared/agent-process.mjs';
import { formatGitRequiredError, plural, pluralWord } from '../shared/cli-format.mjs';
import { loadAgentDefinitions } from '../agent-config.mjs';
import { buildHttpRequest, createHttpSession, isTransportOrHarnessError } from './code-transports.mjs';

const EXCLUDED = ['user_stories/', 'tests/', 'selected scenarios', 'code', 'chat'];
const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const sha256 = text => createHash('sha256').update(text).digest('hex');
const pretty = value => stringifyScenarioJson(value, 2) + '\n';
const inputKey = (entry, operation, input) => stringifyScenarioJson([entry, operation, input]);
const readJsonFile = path => {
  let text;
  try { text = readFileSync(path, 'utf8'); } catch { return { value: null, reason: `${path.split('/').pop()} is missing` }; }
  try { return { value: parseScenarioJson(text), reason: null }; } catch { return { value: null, reason: `${path.split('/').pop()} is not valid JSON` }; }
};
const isCode = text => /(?:Generated from|Prompt:)\s+\S+\.prompt\.md/.test(text.split('\n').slice(0, 2).join('\n'));

export function isHarnessOrInfraFailure(result) {
  return isTransportOrHarnessError(result);
}

// The prompt packet: the prompts and declared dependencies that captureSource selects, never Stories, cases or code.
function packetFiles(root, selected, found, ports) {
  const capture = ports.captureSource ?? captureSource;
  const captured = capture(root, { selected, found });
  const skip = new Set(selected.flatMap(test => [test.path, test.storyPath].filter(Boolean)));
  const paths = (Array.isArray(captured.files) ? captured.files : Object.keys(captured.files ?? {})).map(file => file.path ?? file);
  const files = [];
  for (const path of [...new Set(paths)].sort()) {
    if (skip.has(path) || path.startsWith('user_stories/') || path.startsWith('tests/') || path === 'pdd-bindings.json') continue;
    let content;
    try { content = readFileSync(join(root, path), 'utf8'); } catch { continue; }
    if (isCode(content)) continue;
    files.push({ path, sha256: sha256(content), bytes: Buffer.byteLength(content), content });
  }
  return files;
}

function entriesOf(runs) {
  const entries = new Map();
  for (const run of runs) {
    const key = `${run.entry_path}\0${run.operation}`;
    if (!entries.has(key)) {
      const kind = run.kind ?? 'cli';
      const words = run.words ?? [];
      entries.set(key, {
        entry_path: run.entry_path,
        operation: run.operation,
        kind,
        binding: run.binding ?? { kind, command: words, url: null, ready: null, headers: {}, env: {} },
        command: words.length ? words.join(' ') : (run.binding?.url ?? ''),
        words,
        input_schema: run.input_schema,
      });
    }
  }
  return [...entries.values()];
}

const progressRule = `Keep pdd-progress.json in this folder up to date after each step, as a JSON object {"status", "done", "doing", "stuck_on"}: status is "working", "done" or "stuck"; done lists the finished steps in words; doing is the current step; stuck_on names what blocks you (an error message, a failing command, a prompt sentence you cannot read one way) or is null. Set status to "done" when you finish.`;

// Each entry with its input schema: a collected input that the schema does not admit is dropped, so the agents must see it.
const entryLines = entries => entries.map(entry => {
  const kindSuffix = entry.kind === 'http'
    ? ` [http${entry.binding?.ready ? `, ready ${entry.binding.ready}` : ''}]`
    : '';
  return `- ${entry.entry_path} (operation ${entry.operation})${kindSuffix}: ${entry.command}; input schema: ${stringifyScenarioJson(entry.input_schema)}`;
});
const inputRule = 'Every input must match its entry\'s input schema exactly: use only the fields the schema lists (for example leave out "stdin" when the schema has no stdin). An input that the schema does not admit is dropped and never run.';

export function builderBrief({ folder, entries, checkpoint = null }) {
  const hasHttp = entries.some(entry => entry.kind === 'http');
  const buildInstruction = hasHttp
    ? 'Write the implementation in this folder so each command runs from this folder (serving HTTP on PORT / {port} on 127.0.0.1 for HTTP entries, or reading arguments and stdin for CLI entries as the prompt describes).'
    : 'Write the implementation in this folder so each command runs from this folder with the arguments and stdin that the prompt describes.';
  const lines = [
    `You are building a module from its prompts only. Your folder is ${folder}.`,
    'Read only the files in this folder. Do not look for tests, cases, other code, Git history or any file outside this folder.',
    '',
    'Entry prompts and the command that must run from this folder:',
    ...entryLines(entries),
    '',
    buildInstruction,
    'Then write pdd-decisions.json: a JSON array of {"topic", "prompt_says", "choice", "example"}. List every choice the prompt did not decide, including small ones (number formats, signs, leading zeros, rounding, order of errors). prompt_says quotes the prompt words that left the choice open, or is "silent". example is one input where the choice shows: {"entry_path", "operation", "input"}.',
    inputRule,
    progressRule,
  ];
  if (checkpoint) lines.push('', 'continue from this checkpoint:', stringifyScenarioJson(checkpoint, 2));
  return lines.join('\n') + '\n';
}

// Questions that find a second reading in any domain; a prober that only follows its own instinct misses whole kinds.
const proberQuestions = [
  'Go through the prompt sentence by sentence. For each sentence ask:',
  '1. Which value is meant: when a name comes back later (a total, a list, a path, a name), is it the value before or after an earlier step changed it (rounding, trimming, sorting, normalizing, filtering)?',
  '2. Same value, different form: are inputs that mean the same thing but are written differently treated alike (case, extra spaces, 2 and 2.0, a relative and an absolute path, an empty string and a missing value)?',
  '3. Edges: exactly at a limit, just past it, empty, one item, very large.',
  '4. Rules that overlap: when two rules apply to one input, which one wins (for example, which error is reported first)?',
  '5. What the prompt never mentions: one argument too many or too few, repeated items, unusual characters.',
  '6. Parts that must agree: do the parts of one output agree with each other (parts that add up to a printed whole, a count that matches a list)? Could a reading make them disagree?',
  '7. Order and format: the order of output lines or items, spaces, the final newline, letter case.',
];

export function proberBrief({ folder, entries, checkpoint = null }) {
  const lines = [
    `You are reading prompts to find where they allow more than one reading. Your folder is ${folder}.`,
    'Do not write code. Read only the files in this folder.',
    '',
    'Entry prompts:',
    ...entryLines(entries),
    '',
    ...proberQuestions,
    '',
    'Write pdd-probes.json: a JSON array of {"topic", "readings", "inputs"}. readings lists the possible readings in words. inputs lists entry inputs {"entry_path", "operation", "input", "outcomes"}, where outcomes has one entry per reading, in the same order, saying in words what that reading gives for this input.',
    'Choose inputs whose outcomes differ between readings: if every reading gives the same outcome, the input cannot tell them apart, so choose another one. Outcomes describe each reading; do not say which reading is right.',
    inputRule,
    progressRule,
  ];
  if (checkpoint) lines.push('', 'continue from this checkpoint:', stringifyScenarioJson(checkpoint, 2));
  return lines.join('\n') + '\n';
}

// Runs one headless agent in its folder; stops the whole process group at the time limit.
export function nativeRunAgent({ agent, cwd, input, env, log, timeoutMs }) {
  return new Promise(resolve => {
    const { command, args } = agentCommand(agent);
    let fd, child, timedOut = false, killer = null, timer = null;
    try { fd = openSync(log, 'a'); } catch { fd = 'ignore'; }
    const finish = value => {
      if (timer) clearTimeout(timer);
      if (killer) clearTimeout(killer);
      if (typeof fd === 'number') try { closeSync(fd); } catch {}
      resolve(value);
    };
    try { child = nodeSpawn(command, args, { cwd, env, detached: true, stdio: ['pipe', fd, fd] }); }
    catch (error) { finish({ code: 127, timedOut: false, error: error.message }); return; }
    child.on('error', error => finish({ code: 127, timedOut, error: error.message }));
    child.on('exit', (code, signal) => finish({ code: code ?? (signal ? 128 : 1), timedOut, signal }));
    child.stdin.on('error', () => {});
    child.stdin.end(input);
    timer = setTimeout(() => {
      timedOut = true;
      try { process.kill(-child.pid, 'SIGTERM'); } catch {}
      killer = setTimeout(() => { try { process.kill(-child.pid, 'SIGKILL'); } catch {} }, 5000);
    }, timeoutMs);
  });
}

function tail(path, count = 20) {
  try { return readFileSync(path, 'utf8').split('\n').filter(line => line.length).slice(-count); } catch { return []; }
}

function checkpointOf(folder, log, reason) {
  const progress = readJsonFile(join(folder, 'pdd-progress.json'));
  return {
    progress: object(progress.value) ? progress.value : null,
    ...(object(progress.value) ? {} : { progress_reason: progress.reason ?? 'pdd-progress.json is not an object' }),
    log_tail: tail(log),
    reason,
  };
}

function outcomeOf(result, folder, log) {
  if (result.timedOut) return { finished: false, checkpoint: checkpointOf(folder, log, 'time limit') };
  if (result.code !== 0) return { finished: false, checkpoint: checkpointOf(folder, log, result.error ? `could not start: ${result.error}` : `exit ${result.code}`) };
  const progress = readJsonFile(join(folder, 'pdd-progress.json'));
  if (object(progress.value) && progress.value.status === 'stuck') return { finished: false, checkpoint: checkpointOf(folder, log, 'stuck') };
  return { finished: true, checkpoint: null };
}

// Admits one collected input for comparison across cli and http entries.
function admit(item, entries) {
  if (!object(item)) return { reason: 'not an object' };
  const entry = entries.find(e => e.entry_path === item.entry_path && e.operation === item.operation);
  if (!entry) {
    const cliOnly = entries.every(e => (e.kind ?? 'cli') === 'cli');
    return { reason: cliOnly ? 'not a runnable CLI entry' : 'not a runnable entry' };
  }
  const input = item.input;
  const kind = entry.kind ?? 'cli';
  if (kind === 'cli') {
    if (!object(input) || !Array.isArray(input.argv) || !input.argv.every(x => typeof x === 'string')
      || (input.stdin !== undefined && typeof input.stdin !== 'string')
      || Object.keys(input).some(k => !['argv', 'stdin'].includes(k))) {
      return { reason: 'CLI input is unsupported' };
    }
    let admission;
    try { admission = checkInput(input, entry.input_schema, 0); } catch { return { reason: 'input schema cannot admit this input' }; }
    if (admission.refusals?.length || admission.warnings?.length) return { reason: 'input schema cannot admit this input' };
    return { entry, input };
  }
  if (kind === 'http') {
    const req = buildHttpRequest(input, { baseUrl: 'http://127.0.0.1', defaultHeaders: entry.binding?.headers });
    if (!req.ok) return { reason: 'HTTP input is unsupported' };
    return { entry, input };
  }
  return { reason: `unsupported entry kind "${kind}"` };
}

function collectInputs({ runs, decisions, probes, entries }) {
  const inputs = new Map(), dropped = [];
  const add = (source, topic, item) => {
    const admitted = admit(item, entries);
    if (admitted.reason) { dropped.push({ source, topic, input: item?.input ?? item ?? null, reason: admitted.reason }); return; }
    const key = inputKey(admitted.entry.entry_path, admitted.entry.operation, admitted.input);
    if (!inputs.has(key)) inputs.set(key, { key, source, topic, entry: admitted.entry, input: admitted.input });
  };
  for (const run of runs) add('case', null, { entry_path: run.entry_path, operation: run.operation, input: run.input });
  for (const list of decisions) for (const decision of list ?? []) if (object(decision) && decision.example !== undefined) add('decision', decision.topic ?? null, decision.example);
  for (const probe of probes ?? []) if (object(probe)) for (const item of Array.isArray(probe.inputs) ? probe.inputs : []) add('probe', probe.topic ?? null, item);
  return { inputs: [...inputs.values()], dropped };
}

// A build's own folder path in its output (for example in an error message) is not a difference: it becomes BUILD.
// Also normalizes volatile HTTP transport headers (such as Date) so identical servers do not spuriously disagree.
function normalizeBuildOutput(result, folder) {
  if (isHarnessOrInfraFailure(result)) return result;
  let real = folder;
  try { real = realpathSync(folder); } catch {}
  const paths = [...new Set([real, folder])].sort((a, b) => b.length - a.length);
  const cleanText = text => typeof text === 'string' ? paths.reduce((value, path) => value.split(path).join('BUILD'), text) : text;
  const scrub = value => {
    if (typeof value === 'string') return cleanText(value);
    if (Array.isArray(value)) return value.map(scrub);
    if (object(value)) {
      const out = {};
      for (const [k, v] of Object.entries(value)) out[k] = scrub(v);
      return out;
    }
    return value;
  };
  if (Object.hasOwn(result, 'stdout') || Object.hasOwn(result, 'stderr')) {
    return { ...result, stdout: cleanText(result.stdout), stderr: cleanText(result.stderr) };
  }
  if (Object.hasOwn(result, 'status') && object(result.headers)) {
    const headers = {};
    for (const [k, v] of Object.entries(result.headers)) {
      if (k.toLowerCase() === 'date') continue;
      headers[k.toLowerCase()] = cleanText(v);
    }
    return { ...result, headers, body: scrub(result.body) };
  }
  return scrub(result);
}

function infraReasonOf(results) {
  const reasons = [];
  for (const r of results) {
    if (!isHarnessOrInfraFailure(r)) continue;
    if (typeof r.not_run === 'string') reasons.push(r.not_run);
    else if (typeof r.error?.code === 'string') reasons.push(`${r.error.code}${r.error.message ? `: ${r.error.message}` : ''}`);
    else if (typeof r.transport_error === 'string') reasons.push(r.transport_error);
    else if (typeof r.code === 'string') reasons.push(r.code);
    else reasons.push('harness/transport failure');
  }
  return [...new Set(reasons)].join('; ') || 'harness/transport failure';
}

export async function compareBuilds(builds, collected, ports = {}) {
  const differences = [];
  const inconclusive = [];
  const keys = new Map();
  let agreed = 0;
  const httpSessions = new Map();

  const invokeOnBuild = async (build, item) => {
    if (typeof ports.invokeStep === 'function') {
      return await ports.invokeStep({ build, entry: item.entry, input: item.input });
    }
    const kind = item.entry.kind ?? 'cli';
    if (kind === 'cli') {
      return runCliStep({ words: item.entry.words, input: item.input, cwd: build.folder }, ports);
    }
    if (kind === 'http') {
      const sKey = `${build.folder}\0${item.entry.entry_path}\0${item.entry.operation}`;
      let session = httpSessions.get(sKey);
      if (!session) {
        session = await createHttpSession(item.entry.binding, { cwd: build.folder });
        httpSessions.set(sKey, session);
      }
      if (!session.ok) return { not_run: session.not_run, transport_error: session.transport_error };
      const res = await session.invoke({ input: item.input });
      if (res.not_run) return res;
      return res.error ? { error: res.error, ...(res.result ? { result: res.result } : {}) } : res.result;
    }
    return { not_run: `Unsupported blind-build transport "${kind}".`, transport_error: 'transport-unsupported' };
  };

  try {
    for (const item of collected.inputs) {
      const rawResults = [];
      for (const build of builds) {
        rawResults.push(await invokeOnBuild(build, item));
      }
      const results = rawResults.map((res, index) => normalizeBuildOutput(res, builds[index].folder));

      // Never count harness, transport, or infrastructure errors as agreement between builds.
      if (results.some(isHarnessOrInfraFailure)) {
        keys.set(item.key, null);
        inconclusive.push({
          source: item.source,
          topic: item.topic,
          entry_path: item.entry.entry_path,
          operation: item.entry.operation,
          input: item.input,
          reason: infraReasonOf(results),
          results,
        });
        continue;
      }

      const same = results.every(result => isDeepStrictEqual(exactValue(result), exactValue(results[0])));
      keys.set(item.key, !same);
      if (same) agreed++;
      else {
        differences.push({
          source: item.source,
          topic: item.topic,
          entry_path: item.entry.entry_path,
          operation: item.entry.operation,
          input: item.input,
          results,
        });
      }
    }
  } finally {
    for (const session of httpSessions.values()) {
      if (session?.ok && typeof session.close === 'function') {
        await session.close();
      }
    }
  }

  return {
    comparison: {
      inputs: collected.inputs.length,
      agreed,
      differences,
      inconclusive,
      dropped: collected.dropped,
    },
    keys,
  };
}

const decisionList = folder => {
  const read = readJsonFile(join(folder, 'pdd-decisions.json'));
  if (read.reason) return { list: null, reason: read.reason };
  if (!Array.isArray(read.value)) return { list: null, reason: 'pdd-decisions.json is not an array' };
  return { list: read.value.filter(object), reason: null };
};
const probeList = folder => {
  const read = readJsonFile(join(folder, 'pdd-probes.json'));
  if (read.reason) return { list: null, reason: read.reason };
  if (!Array.isArray(read.value)) return { list: null, reason: 'pdd-probes.json is not an array' };
  return { list: read.value.filter(object), reason: null };
};
// An input separates the readings when the prober gave one outcome per reading and they are not all the same.
const separates = (input, readings) => object(input) && Array.isArray(input.outcomes) && Array.isArray(readings) && input.outcomes.length === readings.length
  && new Set(input.outcomes.map(outcome => stringifyScenarioJson(outcome))).size > 1;
const keyOf = item => object(item) && object(item.input) ? inputKey(item.entry_path, item.operation, item.input) : null;
const differs = (keys, key) => key && keys?.has(key) ? keys.get(key) : null;

function casesOf(stories) {
  const steps = stories.flatMap(story => story.steps);
  return { passed: steps.filter(step => step.status === 'passed').length, total: steps.length };
}

function summary(report) {
  const parts = [`Blind build: ${report.builds.map(build => build.cases ? `${build.cases.passed}/${build.cases.total}` : 'not finished').join(', ')} cases`];
  if (report.comparison) {
    const inc = report.comparison.inconclusive?.length ? `, ${report.comparison.inconclusive.length} inconclusive` : '';
    parts.push(`2 builds agree on ${report.comparison.agreed}/${report.comparison.inputs} ${pluralWord(report.comparison.inputs, 'input')}${inc}`);
  } else if (report.builds.length === 2) parts.push('builds not compared');
  else parts.push('1 build');
  const decisionCount = report.decisions.reduce((sum, row) => sum + (row.list?.length ?? 0), 0);
  const probeCount = report.probes?.list?.length ?? 0;
  parts.push(report.probes ? `${plural(decisionCount, 'decision')}, ${plural(probeCount, 'probe')}` : plural(decisionCount, 'decision'));
  return parts.join(' · ');
}

function textReport(report, paths) {
  const out = [summary(report)];
  const show = value => {
    const text = stringifyScenarioJson(value) ?? String(value);
    return text.length > 300 ? `${text.slice(0, 300)}…` : text;
  };
  // Without a progress file the last log line is often the only clue (a refused model, a missing login).
  const unfinished = (label, checkpoint, folder) => {
    const progress = checkpoint?.progress;
    out.push(`${label} not finished (${checkpoint?.reason}): doing ${progress?.doing ?? 'unknown'}; stuck on ${progress?.stuck_on ?? 'nothing reported'}`);
    if (!progress && checkpoint?.log_tail?.length) out.push(`  last log line: ${show(checkpoint.log_tail.at(-1))}`);
    out.push(`  folder ${folder}`);
  };
  for (const build of report.builds) if (!build.finished) unfinished(`build-${build.build}`, build.checkpoint, build.folder);
  if (report.probes?.checkpoint) unfinished('probe', report.probes.checkpoint, report.probes.folder);
  if (report.comparison_skipped) out.push(`Builds not compared: ${report.comparison_skipped}`);
  // Dropped inputs explain why a decision or probe was not compared.
  const dropped = report.comparison?.dropped ?? [];
  if (dropped.length) {
    const counts = new Map();
    for (const row of dropped) counts.set(row.reason, (counts.get(row.reason) ?? 0) + 1);
    out.push(`Dropped ${plural(dropped.length, 'input')}, never run: ${[...counts].map(([reason, count]) => `${reason} (${count})`).join('; ')}`);
  }
  for (const difference of report.comparison?.differences ?? []) {
    out.push(`Differs (${difference.source}${difference.topic ? `: ${difference.topic}` : ''}): ${difference.entry_path} ${show(difference.input)}`);
    difference.results.forEach((result, index) => out.push(`  build-${index + 1}: ${show(result)}`));
  }
  for (const item of report.comparison?.inconclusive ?? []) {
    out.push(`Inconclusive (${item.source}${item.topic ? `: ${item.topic}` : ''}): ${item.entry_path} ${show(item.input)} — ${item.reason}`);
    item.results.forEach((result, index) => out.push(`  build-${index + 1}: ${show(result)}`));
  }
  const groups = {
    'Builds disagree': [],
    'Reported, builds agree': [],
    'Reported, no input separates the readings': [],
    'Reported, not compared': [],
  };
  // Agreement on inputs that cannot tell the readings apart says nothing, so such a probe still needs a person.
  const group = item => item.differs === true ? 'Builds disagree'
    : item.separating_inputs === 0 ? 'Reported, no input separates the readings'
      : item.differs === false ? 'Reported, builds agree' : 'Reported, not compared';
  const place = (label, item) => groups[group(item)].push(`  ${label}: ${item.topic ?? '(no topic)'}${item.choice !== undefined ? ` — ${typeof item.choice === 'string' ? item.choice : show(item.choice)}` : ''}`);
  for (const row of report.decisions) {
    if (!row.list) out.push(`build-${row.build} decisions: ${row.reason}`);
    for (const item of row.list ?? []) place(`build-${row.build} decision`, item);
  }
  if (report.probes && !report.probes.list) out.push(`probes: ${report.probes.reason}`);
  for (const item of report.probes?.list ?? []) place('probe', item);
  for (const [label, lines] of Object.entries(groups)) if (lines.length) out.push(`${label}:`, ...lines);
  for (const build of report.builds) {
    for (const story of build.stories) {
      const skippedByReason = new Map();
      for (const step of story.steps) {
        if (step.status === 'not run') {
          const reason = step.reason ?? 'not run';
          if (!skippedByReason.has(reason)) skippedByReason.set(reason, []);
          skippedByReason.get(reason).push(step.step_id);
        }
        for (const check of step.checks ?? []) {
          if (check.status === 'failed') out.push(`build-${build.build} ${story.story} ${step.step_id} ${check.criterion_id} ${check.path}: expected ${show(check.expected)}, actual ${show(check.actual)}`);
        }
      }
      for (const [reason, stepIds] of skippedByReason) {
        if (stepIds.length === 1) out.push(`build-${build.build} ${story.story} ${stepIds[0]}: not run: ${reason}`);
        else out.push(`build-${build.build} ${story.story} (${plural(stepIds.length, 'step')}): not run: ${reason}`);
      }
    }
  }
  out.push(`Manifest: ${paths.manifest}`, `Report: ${paths.report}`);
  return out.join('\n') + '\n';
}

function defaultId(now) {
  return `${new Date(now()).toISOString().replace(/[-:]/g, '').replace(/\.\d+Z$/, 'Z')}-${randomBytes(3).toString('hex')}`;
}

export async function runBlindBuild({ root, words = [], builds = 1, agent = null, timeout = 30, resume = null, json = false }, ports = {}) {
  const { stdout, stderr } = ports;
  const spawn = ports.spawn ?? spawnSync, env = ports.env ?? process.env, now = ports.now ?? Date.now;
  const runAgent = ports.runAgent ?? nativeRunAgent;
  const timeoutMs = timeout * 60000;
  if (![1, 2].includes(builds)) { stderr.write('--builds must be 1 or 2.\n'); return 2; }

  // Resume reads the saved run; a fresh run picks the agent first so a bad name costs nothing.
  let state = null;
  const gitTop = spawn('git', ['rev-parse', '--show-toplevel'], { cwd: root, encoding: 'utf8' });
  if (gitTop.status !== 0 || !gitTop.stdout?.trim()) { stderr.write(`${formatGitRequiredError('pdd test --blind-build')}\n`); return 2; }
  const gitRoot = gitTop.stdout.trim();
  if (resume !== null) {
    if (resume === '.' || resume === '..' || !/^[A-Za-z0-9._-]+$/.test(resume)) { stderr.write(`Unknown blind build run: ${resume}\n`); return 2; }
    const saved = readJsonFile(join(gitRoot, '.pdd', 'blind-build', resume, 'state.json'));
    if (saved.reason?.endsWith('is missing')) { stderr.write(`Unknown blind build run: ${resume}\n`); return 2; }
    const validState = object(saved.value)
      && Array.isArray(saved.value.words) && saved.value.words.every(word => typeof word === 'string')
      && [1, 2].includes(saved.value.builds)
      && (saved.value.agent === null || saved.value.agent === undefined || typeof saved.value.agent === 'string')
      && typeof saved.value.base === 'string' && saved.value.base.length > 0
      && object(saved.value.manifest) && Array.isArray(saved.value.manifest.files)
      && saved.value.manifest.files.every(file => object(file) && typeof file.path === 'string' && typeof file.sha256 === 'string')
      && Array.isArray(saved.value.agents) && saved.value.agents.length > 0
      && saved.value.agents.every(item => object(item) && ['build', 'probe'].includes(item.role) && typeof item.name === 'string' && typeof item.folder === 'string');
    if (!validState) { stderr.write(`Blind build ${resume}: saved run state is invalid; start a new run.\n`); return 2; }
    state = saved.value;
    words = state.words; builds = state.builds;
  }
  const definitions = ports.agents ?? loadAgentDefinitions({ cwd: root, env });
  const wanted = state ? state.agent : agent;
  const chosen = wanted === null || wanted === undefined ? definitions[0]
    : definitions.find(d => [d.name, d.id].some(value => String(value).toLowerCase() === String(wanted).toLowerCase()));
  if (!chosen) { stderr.write(`Unknown agent: ${wanted}\n`); return 2; }

  const selection = await executeCodeTestReport({ root, words, dry: true }, { spawn });
  if (selection.error) { stderr.write(`${selection.error}\n`); return 2; }
  if (!selection.runs.length) {
    const lines = [];
    for (const story of selection.report.stories) {
      const byReason = new Map();
      for (const step of story.steps) {
        if (!step.reason || step.reason === 'Selection only.') continue;
        byReason.set(step.reason, (byReason.get(step.reason) ?? 0) + 1);
      }
      for (const [reason, count] of byReason) {
        lines.push(count > 1 ? `${story.story} (${plural(count, 'step')}): ${reason}` : `${story.story}: ${reason}`);
      }
    }
    stderr.write(`Blind build needs a Story with a CLI entry (or HTTP target): ${lines.length ? lines.join('; ') : 'no runnable step'}\n`);
    return 2;
  }
  if (!ports.runAgent || typeof ports.executableMissing === 'function') {
    const { command: agentBin } = agentCommand(chosen);
    const isMissing = (ports.executableMissing ?? executableMissing)(agentBin, { cwd: gitRoot, env: { ...env, ...chosen.env } });
    if (isMissing) {
      stderr.write(`Agent "${chosen.name}" executable "${agentBin}" was not found on PATH.\nFix: install ${chosen.name} or pick another agent with --agent <name>.\n`);
      return 2;
    }
  }
  const entries = entriesOf(selection.runs);
  const files = packetFiles(gitRoot, selection.selected, selection.found, ports);
  const { commit, dirty } = selection.report;
  const id = state ? resume : (ports.id ?? (() => defaultId(now)))();
  const recordDir = join(gitRoot, '.pdd', 'blind-build', id);
  const manifest = state ? state.manifest : {
    id, commit, dirty, stories: selection.report.stories.map(story => story.story),
    files: files.map(({ path, sha256: hash, bytes }) => ({ path, sha256: hash, bytes })), excluded: EXCLUDED, isolation: 'folder',
  };
  if (state) {
    const current = new Map(files.map(file => [file.path, file.sha256]));
    if (manifest.files.length !== files.length || manifest.files.some(file => current.get(file.path) !== file.sha256)) {
      stderr.write(`Blind build ${id}: the prompts changed since this run; start a new run.\n`);
      return 2;
    }
    if (!state.agents.every(item => existsSync(item.folder))) {
      stderr.write(`Blind build ${id}: the build folders are gone; start a new run.\n`);
      return 2;
    }
  } else if (!writeLocalReport(gitRoot, ['blind-build', id, 'manifest.json'], pretty(manifest), stderr)) return 1;

  // One folder per agent, outside the repository, holding only the packet.
  const base = state ? state.base : join(ports.tmpdir ?? osTmpdir(), `pdd-blind-${id}`);
  const agents = state ? state.agents : [
    ...Array.from({ length: builds }, (_, index) => ({ role: 'build', name: `build-${index + 1}`, folder: join(base, `build-${index + 1}`), finished: false, checkpoint: null })),
    ...(builds === 2 ? [{ role: 'probe', name: 'probe', folder: join(base, 'probe'), finished: false, checkpoint: null }] : []),
  ];
  if (!state) {
    for (const item of agents) {
      for (const file of files) {
        mkdirSync(dirname(join(item.folder, file.path)), { recursive: true });
        writeFileSync(join(item.folder, file.path), file.content);
      }
    }
  }
  const pending = agents.filter(item => !item.finished);
  let seat = null;
  try {
    if (pending.length > 0 && typeof ports.acquireAgentSeat === 'function') {
      seat = await ports.acquireAgentSeat({ agent: chosen, cwd: gitRoot, env });
    }
    const childEnv = jobEnvironment({ ...env, ...(seat?.env ?? {}), ...chosen.env }, { stripGithubTokens: true });
    const results = await Promise.all(pending.map(item => {
      const brief = (item.role === 'build' ? builderBrief : proberBrief)({ folder: item.folder, entries, checkpoint: item.checkpoint });
      const log = join(recordDir, `${item.name}.log`);
      return Promise.resolve(runAgent({ agent: chosen, cwd: item.folder, input: brief, env: childEnv, log, timeoutMs })).then(result => ({ item, log, result }));
    }));
    for (const { item, log, result } of results) Object.assign(item, outcomeOf(result ?? { code: 1 }, item.folder, log));
  } finally {
    if (typeof seat?.release === 'function') {
      try { await seat.release(); } catch {}
    }
  }

  const buildAgents = agents.filter(item => item.role === 'build');
  // Only a finished build is checked and compared; an unfinished one keeps its folder and checkpoint.
  const buildRows = [];
  for (let index = 0; index < buildAgents.length; index++) {
    const item = buildAgents[index];
    if (!item.finished) {
      buildRows.push({ build: index + 1, folder: item.folder, finished: false, checkpoint: item.checkpoint, cases: null, stories: [] });
      continue;
    }
    const checked = await executeCodeTestReport({ root, words, implementationRoot: item.folder }, { spawn });
    const stories = checked.report?.stories ?? [];
    buildRows.push({ build: index + 1, folder: item.folder, finished: item.finished, checkpoint: item.checkpoint, cases: casesOf(stories), stories });
  }
  const decisionRows = buildAgents.map((item, index) => ({ build: index + 1, ...decisionList(item.folder) }));
  const probeAgent = agents.find(item => item.role === 'probe');
  const probeRead = probeAgent ? probeList(probeAgent.folder) : null;
  let comparison = null, keys = null;
  const notFinished = buildRows.filter(build => !build.finished).map(build => `build-${build.build}`);
  const comparisonSkipped = builds === 2 && notFinished.length ? `${notFinished.join(', ')} not finished` : null;
  if (builds === 2 && !comparisonSkipped) {
    const collected = collectInputs({ runs: selection.runs, decisions: decisionRows.map(row => row.list), probes: probeRead.list, entries });
    ({ comparison, keys } = await compareBuilds(buildRows, collected, { spawn, ...(ports.invokeStep ? { invokeStep: ports.invokeStep } : {}) }));
  }
  const decisions = decisionRows.map(row => ({
    build: row.build,
    reason: row.reason,
    list: row.list?.map(item => ({ ...item, differs: differs(keys, keyOf(item.example)) })) ?? null,
  }));
  const probes = probeAgent ? {
    folder: probeAgent.folder,
    finished: probeAgent.finished,
    checkpoint: probeAgent.checkpoint,
    reason: probeRead.reason,
    list: probeRead.list?.map(item => {
      const inputs = Array.isArray(item.inputs) ? item.inputs : [];
      const marks = inputs.map(input => differs(keys, keyOf(input))).filter(mark => mark !== null);
      return {
        ...item,
        differs: marks.includes(true) ? true : marks.length ? false : null,
        separating_inputs: inputs.filter(input => separates(input, item.readings)).length,
      };
    }) ?? null,
  } : null;
  const report = {
    target: 'blind-build', id, commit, dirty, agent_runs: pending.length, agent: chosen.name, isolation: 'folder',
    manifest, builds: buildRows, comparison, ...(comparisonSkipped ? { comparison_skipped: comparisonSkipped } : {}), decisions, probes,
  };

  const saved = {
    words: [...words], builds, agent: chosen.name, base, manifest,
    agents: agents.map(({ role, name, folder, finished, checkpoint }) => ({ role, name, folder, finished, checkpoint })),
  };
  const text = pretty(report);
  if (!writeLocalReport(gitRoot, ['blind-build', id, 'state.json'], pretty(saved), stderr)) return 1;
  if (!writeLocalReport(gitRoot, ['blind-build', id, 'report.json'], text, stderr)) return 1;
  if (!writeLocalReport(gitRoot, ['blind-build', 'latest.json'], text, stderr)) return 1;
  const paths = { manifest: join('.pdd', 'blind-build', id, 'manifest.json'), report: join('.pdd', 'blind-build', id, 'report.json') };
  stdout.write(json ? stringifyScenarioJson(report) + '\n' : textReport(report, paths));

  const passed = buildRows.every(build => build.finished && build.cases?.total > 0 && build.cases.passed === build.cases.total);
  const agree = !comparison || (comparison.differences.length === 0 && (comparison.inconclusive?.length ?? 0) === 0 && (!probes || probes.finished));
  return commit && passed && agree ? 0 : 1;
}
