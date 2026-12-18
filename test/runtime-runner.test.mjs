import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { chmodSync, closeSync, constants, existsSync, fstatSync, mkdirSync, mkdtempSync, openSync, readFileSync, readSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { Readable } from 'node:stream';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  RUNTIME_CLIENT_DEFAULT_SPEC,
  buildHostPorts,
  buildTarArchive,
  compareSemver,
  createArchGraphHostFiles,
  createHintAwareFetch,
  extractServerHintFromHeaders,
  extractServerHintFromJson,
  formatExplainBindingLine,
  groupedSavedCase,
  installCompiledScenarioOverlay,
  isBindingTraceLine,
  isExcludedPromptSvgPath,
  isFilesStderrNoiseLine,
  isHigherSemver,
  isWithinSemverCeiling,
  namedCaseFiles,
  namedCaseInput,
  namedCriterionOutput,
  parseProductWorldWriters,
  parseSemver,
  refreshManagedRuntimeClient,
  resolveRefreshSpec,
  resolveRuntimeClientLocation,
  stripExcludedPromptSvgsFromCapture,
  wrapLineFilteredStream,
} from '../runtime-jit/runtime-runner.mjs';
import { createClientJitHost } from '../runtime-jit/bridge.mjs';
import { runShim } from '../runtime-jit/try-doors.mjs';
import { captureRepository, dependencyLinks } from '../runtime-jit/operations.mjs';

function makeTmp(t) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-runtime-runner-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function writeFakeClient(dir, version) {
  mkdirSync(join(dir, 'src', 'runtime'), { recursive: true });
  writeFileSync(
    join(dir, 'package.json'),
    JSON.stringify({ name: '@promptdriven/runtime-client', version, type: 'module' }),
  );
  writeFileSync(join(dir, 'src', 'index.mjs'), 'export * from "./runtime/index.mjs";\n');
  writeFileSync(join(dir, 'src', 'runtime', 'index.mjs'), 'export const ok = true;\n');
}

test('SemVer parsing, ordering, and higher-version gate', () => {
  assert.equal(parseSemver('2.2.0').raw, '2.2.0');
  assert.equal(parseSemver('v2.3.1-rc.1').raw, '2.3.1-rc.1');
  assert.equal(parseSemver('invalid'), null);
  assert.equal(compareSemver('2.2.0', '2.2.0'), 0);
  assert.equal(compareSemver('2.3.0', '2.2.9'), 1);
  assert.equal(compareSemver('2.2.0-rc.1', '2.2.0'), -1);
  assert.equal(isHigherSemver('2.3.0', '2.2.0'), true);
  assert.equal(isHigherSemver('2.2.0', '2.2.0'), false);
  assert.equal(isHigherSemver('2.1.0', '2.2.0'), false);
});

test('resolveRuntimeClientLocation prefers PDD_RUNTIME_CLIENT_PATH (fail-closed) then higher SemVer managed vs bundled', t => {
  const work = makeTmp(t);
  const managedHome = join(work, 'managed');
  const pkgRoot = join(work, 'pkg');
  const bundledDir = join(pkgRoot, 'node_modules', '@promptdriven', 'runtime-client');
  const managedDir = join(managedHome, 'current', 'node_modules', '@promptdriven', 'runtime-client');
  const overrideDir = join(work, 'override');

  writeFakeClient(bundledDir, '2.2.0');
  writeFakeClient(managedDir, '2.1.0');

  // Higher bundled beats older managed.
  const baseEnv = { PDD_RUNTIME_CLIENT_HOME: managedHome, PDD_PACKAGE_ROOT: pkgRoot };
  let resolved = resolveRuntimeClientLocation(baseEnv);
  assert.equal(resolved.version, '2.2.0');
  assert.equal(resolved.source, 'package');

  // Higher managed beats bundled.
  writeFakeClient(managedDir, '2.4.0');
  resolved = resolveRuntimeClientLocation(baseEnv);
  assert.equal(resolved.version, '2.4.0');
  assert.equal(resolved.source, 'managed');

  // Valid override wins regardless of version.
  writeFakeClient(overrideDir, '2.0.0');
  resolved = resolveRuntimeClientLocation({ ...baseEnv, PDD_RUNTIME_CLIENT_PATH: overrideDir });
  assert.equal(resolved.version, '2.0.0');
  assert.equal(resolved.source, 'env');

  // Invalid override fails closed (null, never falls back).
  resolved = resolveRuntimeClientLocation({ ...baseEnv, PDD_RUNTIME_CLIENT_PATH: join(work, 'missing') });
  assert.equal(resolved, null);
});

test('extractServerHint reads x-pdd-latest-runtime-client header and latest_runtime_client JSON field', () => {
  assert.equal(extractServerHintFromHeaders(new Headers({ 'x-pdd-latest-runtime-client': '2.5.0' })), '2.5.0');
  assert.equal(extractServerHintFromHeaders(new Headers({ 'x-pdd-latest-runtime-client': 'not-semver' })), null);
  assert.equal(extractServerHintFromJson({ latest_runtime_client: '2.6.0' }), '2.6.0');
  assert.equal(extractServerHintFromJson({ client: { latest_runtime_client: '2.7.1' } }), '2.7.1');
  assert.equal(extractServerHintFromJson({ ok: true }), null);
});

for (const source of ['header', 'json']) {
  test(`createHintAwareFetch refreshes on a strictly higher ${source} hint with a fresh daily marker`,
    t => checkServerHint(t, source));
}

async function checkServerHint(t, source) {
  const work = makeTmp(t);
  const managedHome = join(work, 'managed');
  const fakeNpm = join(work, 'fake-npm');
  const marker = join(work, 'npm-called.txt');
  writeFileSync(
    fakeNpm,
    `#!/bin/sh
printf '%s\\n' "$PDD_RUNTIME_CLIENT_HINT_VERSION" > '${marker}'
prefix=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--prefix" ]; then prefix="$2"; shift 2; else shift; fi
done
dest="$prefix/node_modules/@promptdriven/runtime-client"
mkdir -p "$dest/src/runtime"
printf '{"name":"@promptdriven/runtime-client","version":"2.9.0","type":"module"}\\n' > "$dest/package.json"
printf 'export * from "./runtime/index.mjs";\\n' > "$dest/src/index.mjs"
printf 'export const ok = true;\\n' > "$dest/src/runtime/index.mjs"
exit 0
`,
  );
  chmodSync(fakeNpm, 0o755);

  const env = { ...process.env, PDD_RUNTIME_CLIENT_HOME: managedHome, PDD_NPM_BIN: fakeNpm };

  // Same-version header must NOT trigger refresh.
  const sameFetch = createHintAwareFetch({
    activeVersion: '2.2.0',
    env,
    baseFetch: async () => new Response(JSON.stringify({ ok: true }), {
      status: 200,
      headers: { 'content-type': 'application/json', 'x-pdd-latest-runtime-client': '2.2.0' },
    }),
  });
  await sameFetch('https://runtime.promptdriven.ai/v1/capacity');
  await new Promise(r => setTimeout(r, 150));
  assert.equal(existsSync(marker), false);

  // A fresh daily marker leaves server hints independent of the npm timer.
  mkdirSync(managedHome, { recursive: true });
  const stamp = String(Math.floor(Date.now() / 1000));
  writeFileSync(join(managedHome, 'last-npm-check'), stamp);
  const body = source === 'json' ? { latest_runtime_client: '2.9.0' } : {};
  const headers = { 'content-type': 'application/json' };
  if (source === 'header') headers['x-pdd-latest-runtime-client'] = '2.9.0';
  const hinted = async () => new Response(JSON.stringify(body), { headers });
  for (const [key, val] of [
    ['PDD_RUNTIME_CLIENT_NO_BG_REFRESH', '1'],
    ['PDD_RUNTIME_CLIENT_NO_BG_REFRESH', 'true'],
    ['PDD_RUNTIME_CLIENT_NO_BG_REFRESH', 'TRUE'],
    ['PDD_RUNTIME_CLIENT_NO_BG_REFRESH', 'True'],
    ['PDD_RUNTIME_CLIENT_NO_INSTALL', '1'],
    ['PDD_RUNTIME_CLIENT_NO_INSTALL', 'TRUE'],
  ]) {
    const disabled = createHintAwareFetch({
      activeVersion: '2.2.0', env: { ...env, [key]: val }, baseFetch: hinted,
    });
    await disabled('https://runtime.promptdriven.ai/v1/capacity');
  }
  await new Promise(r => setTimeout(r, 150));
  assert.equal(existsSync(marker), false);

  const upgradeFetch = createHintAwareFetch({
    activeVersion: '2.2.0',
    env: { ...env, PDD_RUNTIME_CLIENT_NO_BG_REFRESH: 'false', PDD_RUNTIME_CLIENT_NO_INSTALL: '0' },
    baseFetch: hinted,
  });
  const res = await upgradeFetch('https://runtime.promptdriven.ai/v1/capacity');
  assert.deepEqual(await res.json(), body);
  assert.equal(readFileSync(join(managedHome, 'last-npm-check'), 'utf8'), stamp);

  for (let i = 0; i < 60 && !existsSync(marker); i += 1) {
    await new Promise(r => setTimeout(r, 50));
  }
  assert.equal(existsSync(marker), true, 'expected detached background refresh to invoke npm');
  assert.equal(readFileSync(marker, 'utf8').trim(), '2.9.0');

  // Verify the refreshed managed copy is valid and selected.
  for (let i = 0; i < 60; i += 1) {
    const loc = resolveRuntimeClientLocation({ PDD_RUNTIME_CLIENT_HOME: managedHome });
    if (loc?.version === '2.9.0') break;
    await new Promise(r => setTimeout(r, 50));
  }
  const active = resolveRuntimeClientLocation({ PDD_RUNTIME_CLIENT_HOME: managedHome });
  assert.equal(active?.version, '2.9.0');
  assert.equal(active?.source, 'managed');
}

test('refreshManagedRuntimeClient fails open offline without breaking existing managed copy', t => {
  const work = makeTmp(t);
  const managedHome = join(work, 'managed');
  const pkgRoot = join(work, 'pkg');
  const existing = join(managedHome, 'current', 'node_modules', '@promptdriven', 'runtime-client');
  writeFakeClient(existing, '2.3.0');
  writeFakeClient(join(pkgRoot, 'node_modules', '@promptdriven', 'runtime-client'), '2.2.0');

  const failingNpm = join(work, 'fail-npm');
  writeFileSync(failingNpm, '#!/bin/sh\necho "ENOTFOUND registry.npmjs.org" >&2\nexit 1\n');
  chmodSync(failingNpm, 0o755);

  const env = { PDD_PACKAGE_ROOT: pkgRoot, PDD_RUNTIME_CLIENT_HOME: managedHome };
  const outcome = refreshManagedRuntimeClient({
    env: { ...process.env, ...env, PDD_NPM_BIN: failingNpm },
  });
  assert.equal(outcome.ok, false);
  assert.equal(outcome.active?.version, '2.3.0');
  const active = resolveRuntimeClientLocation(env);
  assert.equal(active?.dir, existing);
  assert.equal(active?.version, '2.3.0');
});

test('installCompiledScenarioOverlay serves compiled v1 JSON read-only and restores fs cleanly', t => {
  const work = makeTmp(t);
  const scenarioPath = join(work, 'calc.json');
  const rawShort = JSON.stringify({ prompt: 'prompts/calc.prompt.md', steps: [{ op: 'add', in: { a: 1, b: 2 }, expect: { result: 3 } }] });
  const compiledV1 = JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    criteria: [{ id: 'AC1', text: 'Adds numbers.' }],
    initial_world: {},
    steps: [{ step_id: 'step-1', entry_path: 'prompts/calc.prompt.md', operation: 'add', input: { a: 1, b: 2 }, checks: [] }],
  });
  writeFileSync(scenarioPath, rawShort, 'utf8');

  const restore = installCompiledScenarioOverlay({ [scenarioPath]: compiledV1 });
  try {
    const seen = JSON.parse(readFileSync(scenarioPath, 'utf8'));
    assert.equal(seen.schema_version, 'prompt-runtime.program-scenario.v1');
    assert.equal(seen.criteria.length, 1);
    const fd = openSync(scenarioPath, 'r');
    try {
      const bytes = Buffer.alloc(Number(fstatSync(fd, { bigint: true }).size));
      assert.equal(readSync(fd, bytes, 0, bytes.length, 0), bytes.length);
      assert.equal(bytes.toString(), compiledV1);
    } finally {
      closeSync(fd);
    }
    assert.deepEqual(Object.keys(seen), ['schema_version', 'criteria', 'initial_world', 'steps']);
  } finally {
    restore();
  }

  // Original Short-JSON file on disk is untouched and reads return rawShort again.
  assert.equal(readFileSync(scenarioPath, 'utf8'), rawShort);
});
test('compiled scenarios serve the same bytes through a symlink and its target', t => {
  const work = makeTmp(t);
  const targetDir = join(work, 'scenarios');
  const aliasDir = join(work, 'alias');
  mkdirSync(targetDir);
  const target = join(targetDir, 'echo.json');
  const alias = process.platform === 'win32' ? join(aliasDir, 'echo.json') : join(work, 'echo.json');
  writeFileSync(target, '{}');
  if (process.platform === 'win32') symlinkSync(targetDir, aliasDir, 'junction');
  else symlinkSync(target, alias, 'file');

  for (const [registered, requested] of [[target, alias], [alias, target]]) {
    const restore = installCompiledScenarioOverlay({ [registered]: '{"compiled":true}' });
    try {
      assert.equal(readFileSync(requested, 'utf8'), '{"compiled":true}');
      if (process.platform !== 'win32' && constants.O_NOFOLLOW) {
        const options = { encoding: 'utf8', flag: constants.O_RDONLY | constants.O_NOFOLLOW };
        assert.throws(() => readFileSync(alias, options), { code: 'ELOOP' });
        assert.equal(readFileSync(target, options), '{"compiled":true}');
      }
      const fd = openSync(requested, 'r');
      try {
        assert.equal(readFileSync(fd, 'utf8'), '{"compiled":true}');
      } finally {
        closeSync(fd);
      }
    } finally {
      restore();
    }
  }
});

test('a Windows verbatim scenario key matches regular path reads', t => {
  const path = join(makeTmp(t), 'echo.json');
  writeFileSync(path, '{}');
  const restore = installCompiledScenarioOverlay({ ['\\\\?\\' + path]: '{"compiled":true}' });
  try {
    assert.equal(readFileSync(path, 'utf8'), '{"compiled":true}');
  } finally {
    restore();
  }
});

test('Save as Test uses the selected named criterion without copied metadata', () => {
  const wire = {
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/echo.md',
    criteria: [{ id: 'red-id', text: '**return-red** Return red.' }],
    steps: [{
      step_id: 'confirmed-red', entry_path: 'prompts/echo.prompt.md', operation: 'echo',
      input: { label: 'red' },
      checks: [{ criterion_id: 'red-id', target: 'result', path: '/label', op: 'equals', value: 'red' }],
    }],
  };
  const runtime = { parseScenarioJson: JSON.parse, stringifyScenarioJson: (value, indent) => JSON.stringify(value, null, indent) };
  assert.deepEqual(JSON.parse(groupedSavedCase(runtime, JSON.stringify(wire))), {
    steps: [{
      step_id: 'confirmed-red', entry_path: 'prompts/echo.prompt.md', operation: 'echo',
      input: { label: 'red' },
      checks: { 'return-red': [{ target: 'result', path: '/label', op: 'equals', value: 'red' }] },
    }],
  });
});

function checkNamedCaseRecovery(t, directory) {
  const root = makeTmp(t);
  const tests = join(root, directory);
  mkdirSync(tests, { recursive: true });
  const target = join(tests, 'echo.try-1.json');
  const stage = join(tests, '.pdd-case-test.tmp');
  const journal = join(root, 'sample.transaction.json');
  const runtime = { parseScenarioJson: JSON.parse, stringifyScenarioJson: (value, indent) => JSON.stringify(value, null, indent) };
  const after = JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path: 'user_stories/echo.md',
    criteria: [{ id: 'red-id', text: '**return-red** Return red.' }],
    steps: [{ operation: 'echo', checks: [{ criterion_id: 'red-id', target: 'result', path: '/label', op: 'equals', value: 'red' }] }],
  });
  const files = namedCaseFiles(runtime, root);
  const write = (path, content) => {
    const fd = files.open(path, 'wx');
    try { files.write(fd, content); } finally { files.close(fd); }
  };
  write(journal + '.journal.tmp', JSON.stringify({ path: directory + '/echo.try-1.json', isolated: true, after }));
  files.rename(journal + '.journal.tmp', journal);
  write(stage, after);
  files.link(stage, target);
  assert.equal(JSON.parse(readFileSync(target, 'utf8')).steps[0].checks['return-red'][0].value, 'red');
  const reopened = namedCaseFiles(runtime, root);
  const read = path => {
    const fd = reopened.open(path, 'r');
    try { return reopened.read(fd, 'utf8'); } finally { reopened.close(fd); }
  };
  assert.equal(JSON.parse(read(journal)).after, after);
  assert.equal(read(target), after);
  for (const malformed of ['{', 'null']) {
    writeFileSync(journal, malformed);
    assert.equal(read(journal), malformed);
  }
}

test('Save as Test reconciles the private journal in every Story test directory', async t => {
  for (const directory of ['tests', 'test', 'tests/runtime', 'test/runtime']) {
    await t.test(directory, subtest => checkNamedCaseRecovery(subtest, directory));
  }
});

test('Save as Test resolves scenario selectors with Windows separators', async () => {
  const compiled = {
    [String.raw`C:\repo\tests\echo.json`]: JSON.stringify({
      story_path: 'user_stories/echo.md',
      criteria: [{ id: 'red-id', text: '**return-red** Return red.' }],
    }),
  };
  const selectors = [String.raw`tests\echo.json`, 'tests/echo.json', String.raw`user_stories\echo.md`];
  const input = Readable.from(selectors.map(story => Buffer.from(JSON.stringify({
    method: 'tools/call',
    params: { name: 'try_save_case', arguments: { story, criterion_id: 'return-red' } },
  }) + '\n')));
  let text = '';
  for await (const chunk of namedCaseInput({ parseScenarioJson: JSON.parse }, compiled, input)) text += chunk;
  const forwarded = text.trimEnd().split('\n').map(line => JSON.parse(line).params.arguments);
  assert.deepEqual(forwarded, selectors.map(story => ({ story, criterion_id: 'red-id' })));
});

test('text reports show named criteria before line breaks and at the end of output', () => {
  const id = 'ac-sha256-' + 'a'.repeat(48);
  let rendered = '';
  const output = namedCriterionOutput({}, { [id]: 'return-red' }, false, {
    write(chunk) { rendered += chunk; },
  });
  output.write('Failed criterion ' + id + '\nMissing criterion ' + id);
  assert.equal(rendered, 'Failed criterion return-red\nMissing criterion return-red');
});

const RUNNER_PATH = join(dirname(fileURLToPath(import.meta.url)), '..', 'runtime-jit', 'runtime-runner.mjs');

test('host output streams retain the parent TTY flags through criterion and JSON formatting', () => {
  for (const terminalOutput of [true, false]) {
    const { stdout, stderr } = buildHostPorts({ terminalOutput });
    assert.equal(stdout.isTTY, terminalOutput);
    assert.equal(stderr.isTTY, terminalOutput);
    for (const json of [true, false]) {
      assert.equal(namedCriterionOutput({}, {}, json, stdout).isTTY, terminalOutput);
    }
  }
});

test('check JSON exposes requested_model only for explicit internal telemetry', async t => {
  const clientDir = makeTmp(t);
  writeFakeClient(clientDir, '2.4.1');
  writeFileSync(join(clientDir, 'src/runtime/index.mjs'), `
    export function runCheck(_, { stdout = process.stdout, stderr = process.stderr }) {
      stderr.write(JSON.stringify([stdout.isTTY, stderr.isTTY]));
      stdout.write(JSON.stringify({
        requested_model: 'top',
        rows: [{ requested_model: 'first', criteria: [{ id: 'a' }] }, { requested_model: 'second' }],
      }) + '\\n');
      return 0;
    }
  `);
  for (const [flags, names, telemetry] of [
    [{}, {}, undefined],
    [{ '--read': true }, { a: 'red' }, 'true'],
    [{ '--retry': true }, {}, '1'],
    [{}, { a: 'red' }, '1'],
  ]) {
    const internal = telemetry === '1';
    const result = await runRunnerSubprocess('check', {
      clientDir,
      env: { PDD_INTERNAL_TELEMETRY: telemetry },
      payload: { options: { '--json': true, ...flags }, criterion_names: names, terminal_output: true },
    });
    assert.equal(result.code, 0, result.stderr);
    const models = value => internal ? { requested_model: value } : {};
    assert.deepEqual(JSON.parse(result.stdout), {
      ...models('top'),
      rows: [{ ...models('first'), criteria: [{ id: names.a ?? 'a' }] }, models('second')],
    });
    assert.deepEqual(JSON.parse(result.stderr), [true, true]);
  }
});

test('the billing port launches the exact URL only when the parent terminal allows it', {
  skip: process.platform === 'win32',
}, async t => {
  const dir = makeTmp(t);
  const log = join(dir, 'opened');
  const opener = join(dir, process.platform === 'darwin' ? 'open' : 'xdg-open');
  writeFileSync(opener, '#!/bin/sh\nprintf "%s\\n" "$@" >> "$OPEN_LOG"\n', { mode: 0o755 });
  const env = { PATH: dir, OPEN_LOG: log, PDD_WEB_ORIGIN: 'https://promptdriven.ai' };
  const billingUrl = 'https://promptdriven.ai/account?tab=billing';
  const direct = { direct: true };
  for (const overrides of [
    { terminalOutput: false },
    { payloadOptions: { '--json': true } },
    { payloadOptions: { '--no-open': true } },
    ...['CI', 'CODEX_THREAD_ID', 'CLAUDECODE', 'PDD_NO_OPEN'].map(name => ({ env: { ...env, [name]: '1' } })),
  ]) {
    const ports = buildHostPorts({ env, terminalOutput: true, ...overrides });
    assert.equal(await ports.openUrl(billingUrl, direct), false);
  }
  const ports = buildHostPorts({ env, terminalOutput: true });
  assert.equal(await ports.openUrl('https://example.org/account?tab=billing', direct), false);
  assert.equal(existsSync(log), false);
  assert.equal(await ports.openUrl(billingUrl, direct), true);
  assert.equal(readFileSync(log, 'utf8'), `${billingUrl}\n`);
});

function writeLargePayloadFakeClient(dir) {
  mkdirSync(join(dir, 'src', 'runtime'), { recursive: true });
  writeFileSync(
    join(dir, 'package.json'),
    JSON.stringify({ name: '@promptdriven/runtime-client', version: '2.2.0', type: 'module' }),
  );
  writeFileSync(join(dir, 'src', 'index.mjs'), 'export * from "./runtime/index.mjs";\n');
  writeFileSync(
    join(dir, 'src', 'runtime', 'index.mjs'),
    `export async function runCheck(input) {
  const count = Number(input.options?.['--count'] ?? 2500);
  const exitCode = Number(input.options?.['--exit-code'] ?? 0);
  if (input.options?.['--keep-alive']) {
    // Simulate a lingering HTTP keep-alive socket or timer; the runner must still exit promptly after draining.
    setInterval(() => {}, 30_000);
  }
  const files = Array.from({ length: count }, (_, i) => ({
    index: i,
    path: \`prompts/module-\${String(i).padStart(4, '0')}/handler-\${'x'.repeat(100)}.prompt.md\`,
  }));
  process.stdout.write(JSON.stringify({ ok: exitCode === 0, exit_code: exitCode, count, files }) + '\\n');
  if (input.options?.['--large-stderr']) {
    process.stderr.write('E'.repeat(260_000) + '\\n');
  }
  return exitCode;
}

export async function savedStoryEvidence() {
  const stories = Array.from({ length: 2500 }, (_, i) => ({
    story: \`user_stories/feature-\${String(i).padStart(4, '0')}-\${'s'.repeat(100)}.md\`,
    pass: true,
    current: true,
    result: 'passed',
    at: 1700000000 + i,
  }));
  return { stories, warnings: [] };
}

export function captureSource() {
  const files = Array.from({ length: 2500 }, (_, i) => ({
    path: \`src/component-\${String(i).padStart(4, '0')}-\${'f'.repeat(100)}.mjs\`,
  }));
  return { sha256: 'a'.repeat(64), files };
}
`,
  );
}

function runRunnerSubprocess(subcommand, { clientDir, payload, env, delayReadMs = 0, destroyStdoutOnFirstData = false }) {
  return new Promise((resolvePromise, rejectPromise) => {
    const child = spawn(process.execPath, [RUNNER_PATH, subcommand], {
      env: {
        ...process.env,
        ...env,
        PDD_RUNTIME_CLIENT_PATH: clientDir,
        PDD_RUNTIME_PAYLOAD: JSON.stringify(payload),
      },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    const stdoutChunks = [];
    const stderrChunks = [];
    let destroyedEarly = false;

    child.stdout.on('data', chunk => {
      if (destroyStdoutOnFirstData && !destroyedEarly) {
        destroyedEarly = true;
        child.stdout.destroy();
        return;
      }
      stdoutChunks.push(chunk);
    });
    child.stderr.on('data', chunk => {
      stderrChunks.push(chunk);
    });

    let resumeTimer = null;
    if (delayReadMs > 0) {
      child.stdout.pause();
      child.stderr.pause();
      resumeTimer = setTimeout(() => {
        child.stdout.resume();
        child.stderr.resume();
      }, delayReadMs);
    }

    const timer = setTimeout(() => {
      child.kill('SIGKILL');
      rejectPromise(new Error(`runtime-runner ${subcommand} hung for >10s`));
    }, 10_000);

    child.on('error', err => {
      clearTimeout(timer);
      if (resumeTimer) clearTimeout(resumeTimer);
      rejectPromise(err);
    });
    child.on('close', (code, signal) => {
      clearTimeout(timer);
      if (resumeTimer) clearTimeout(resumeTimer);
      resolvePromise({
        code,
        signal,
        stdout: Buffer.concat(stdoutChunks).toString('utf8'),
        stderr: Buffer.concat(stderrChunks).toString('utf8'),
      });
    });
  });
}

test('runtime-runner drains >128 KiB piped stdout and stderr without truncation before exiting', async t => {
  const work = makeTmp(t);
  const clientDir = join(work, 'fake-client');
  writeLargePayloadFakeClient(clientDir);

  // 1. check command: >300 KiB JSON with exit 0, slow reader + keep-alive handle.
  const t0 = Date.now();
  const resOk = await runRunnerSubprocess('check', {
    clientDir,
    payload: { cwd: work, options: { '--files': true, '--json': true, '--count': 2500, '--exit-code': 0, '--keep-alive': true } },
    delayReadMs: 40,
  });
  assert.equal(resOk.code, 0, `expected exit 0, stderr=${resOk.stderr}`);
  assert.equal(resOk.signal, null);
  assert.ok(Date.now() - t0 < 5000, 'should exit promptly despite keep-alive handle');
  assert.ok(Buffer.byteLength(resOk.stdout, 'utf8') > 256 * 1024, `expected >256 KiB stdout, got ${Buffer.byteLength(resOk.stdout, 'utf8')}`);
  const parsedOk = JSON.parse(resOk.stdout);
  assert.equal(parsedOk.ok, true);
  assert.equal(parsedOk.files.length, 2500);
  assert.equal(parsedOk.files.at(-1).index, 2499);

  // 2. check command: >300 KiB JSON stdout + >256 KiB stderr with non-zero exit code 1 and standard async pipe collection.
  const resFail = await runRunnerSubprocess('check', {
    clientDir,
    payload: { cwd: work, options: { '--files': true, '--json': true, '--count': 2500, '--exit-code': 1, '--large-stderr': true } },
    delayReadMs: 0,
  });
  assert.equal(resFail.code, 1, `expected exit 1, stderr len=${resFail.stderr.length}`);
  assert.ok(Buffer.byteLength(resFail.stdout, 'utf8') > 256 * 1024);
  const parsedFail = JSON.parse(resFail.stdout);
  assert.equal(parsedFail.ok, false);
  assert.equal(parsedFail.exit_code, 1);
  assert.equal(parsedFail.files.length, 2500);
  assert.equal(resFail.stderr.trim().length, 260_000);

  // 3. saved-evidence command: >300 KiB JSON serialized directly by runtime-runner.mjs.
  const resEvidence = await runRunnerSubprocess('saved-evidence', {
    clientDir,
    payload: { root: work },
    delayReadMs: 40,
  });
  assert.equal(resEvidence.code, 0, `expected exit 0, stderr=${resEvidence.stderr}`);
  assert.ok(Buffer.byteLength(resEvidence.stdout, 'utf8') > 256 * 1024);
  const parsedEvidence = JSON.parse(resEvidence.stdout);
  assert.equal(parsedEvidence.stories.length, 2500);

  // 4. capture-source command: >300 KiB JSON serialized directly by runtime-runner.mjs.
  const resCapture = await runRunnerSubprocess('capture-source', {
    clientDir,
    payload: { root: work },
    delayReadMs: 40,
  });
  assert.equal(resCapture.code, 0, `expected exit 0, stderr=${resCapture.stderr}`);
  assert.ok(Buffer.byteLength(resCapture.stdout, 'utf8') > 256 * 1024);
  const parsedCapture = JSON.parse(resCapture.stdout);
  assert.equal(parsedCapture.files.length, 2500);

  // 5. EPIPE / closed stdout: must exit cleanly without hanging or unhandled EPIPE crash.
  const resEpipe = await runRunnerSubprocess('check', {
    clientDir,
    payload: { cwd: work, options: { '--files': true, '--json': true, '--count': 2500, '--exit-code': 0 } },
    destroyStdoutOnFirstData: true,
  });
  assert.equal(resEpipe.code, 0, `expected clean exit on EPIPE, got code=${resEpipe.code} stderr=${resEpipe.stderr}`);
  assert.equal(resEpipe.signal, null);
  assert.equal(resEpipe.stderr, '');

  // 6. Unknown command exits with code 2 after flushing stderr.
  const resUnknown = await runRunnerSubprocess('not-a-command', {
    clientDir,
    payload: { cwd: work },
  });
  assert.equal(resUnknown.code, 2);
  assert.match(resUnknown.stderr, /Unknown runtime-runner command: not-a-command/);

  // 7. Rejection path (.catch) flushes stderr and preserves err.exitCode.
  const resErr = await runRunnerSubprocess('check', {
    clientDir: join(work, 'missing-client'),
    payload: { cwd: work },
  });
  assert.equal(resErr.code, 5);
  assert.match(resErr.stderr, /not installed/);
});

test('isExcludedPromptSvgPath excludes .prompt.svg and .arch.svg while keeping .ui.svg', () => {
  for (const excluded of [
    'card.prompt.svg',
    'prompts/relay/relay.prompt.svg',
    'prompts/relay/RELAY.PROMPT.SVG',
    'prompts/relay/relay.prompt.svg#view',
    'prompts/relay/relay.prompt.svg?v=1',
    'prompts/my%20card.prompt.svg',
    'docs/overview.arch.svg',
    'OVERVIEW.ARCH.SVG',
  ]) {
    assert.equal(isExcludedPromptSvgPath(excluded), true, `expected ${excluded} to be excluded`);
  }
  for (const kept of [
    'prompts/ui/home.ui.svg',
    'screens/checkout.UI.SVG',
    'assets/logo.svg',
    'prompts/relay/relay.prompt.md',
    'tests/relay.json',
    '',
    null,
  ]) {
    assert.equal(isExcludedPromptSvgPath(kept), false, `expected ${kept} to be kept`);
  }
});

test('stripExcludedPromptSvgsFromCapture drops .prompt.svg/.arch.svg bytes and rebuilds tar and sha256 while keeping .ui.svg', () => {
  const promptBytes = Buffer.from('# Relay\n![Card](relay.prompt.svg)\n![UI](home.ui.svg)\n');
  const uiBytes = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg"><rect width="10" height="10"/></svg>\n');
  const cardBytes = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg"><!-- PROMPT_CARD_SENTINEL --></svg>\n');
  const archBytes = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg"><!-- ARCH_CARD_SENTINEL --></svg>\n');

  const rawSources = [
    { path: 'docs/system.arch.svg', bytes: archBytes },
    { path: 'prompts/home.ui.svg', bytes: uiBytes },
    { path: 'prompts/relay.prompt.md', bytes: promptBytes },
    { path: 'prompts/relay.prompt.svg', bytes: cardBytes },
  ];
  const rawTar = buildTarArchive(rawSources);
  const rawCapture = {
    files: rawSources.map(({ path, bytes }) => ({ path, size: bytes.length })),
    sources: rawSources,
    bytes: rawSources.reduce((sum, item) => sum + item.bytes.length, 0),
    tar: rawTar,
    sha256: createHash('sha256').update(rawTar).digest('hex'),
    dirty_files: ['prompts/relay.prompt.svg', 'docs/system.arch.svg'],
    source_dirty: true,
    reads: [{ path: 'prompts/relay.prompt.svg', roles: ['reference'] }, { path: 'prompts/home.ui.svg', roles: ['reference'] }],
    references: [
      { from: 'prompts/relay.prompt.md', target: 'prompts/relay.prompt.svg' },
      { from: 'prompts/relay.prompt.md', target: 'prompts/home.ui.svg' },
    ],
    raw_file_hashes: {
      'docs/system.arch.svg': '111',
      'prompts/home.ui.svg': '222',
      'prompts/relay.prompt.md': '333',
      'prompts/relay.prompt.svg': '444',
    },
    stories: [
      {
        story_path: 'user_stories/relay.md',
        tests: ['tests/relay.json'],
        files: [
          { path: 'prompts/relay.prompt.md', sha256: 'aaa' },
          { path: 'prompts/relay.prompt.svg', sha256: 'bbb' },
          { path: 'prompts/home.ui.svg', sha256: 'ccc' },
        ],
        references: [{ target: 'prompts/relay.prompt.svg' }, { target: 'prompts/home.ui.svg' }],
      },
    ],
  };

  const filtered = stripExcludedPromptSvgsFromCapture(rawCapture);
  assert.deepEqual(filtered.files.map(f => f.path), ['prompts/home.ui.svg', 'prompts/relay.prompt.md']);
  assert.deepEqual(filtered.sources.map(f => f.path), ['prompts/home.ui.svg', 'prompts/relay.prompt.md']);
  assert.equal(filtered.bytes, uiBytes.length + promptBytes.length);
  assert.equal(filtered.dirty_files.length, 0);
  assert.equal(filtered.source_dirty, false);
  assert.deepEqual(filtered.reads.map(r => r.path), ['prompts/home.ui.svg']);
  assert.deepEqual(filtered.references.map(r => r.target), ['prompts/home.ui.svg']);
  assert.deepEqual(Object.keys(filtered.raw_file_hashes).sort(), ['prompts/home.ui.svg', 'prompts/relay.prompt.md']);
  assert.deepEqual(filtered.stories[0].files.map(f => f.path), ['prompts/relay.prompt.md', 'prompts/home.ui.svg']);
  assert.deepEqual(filtered.stories[0].references.map(r => r.target), ['prompts/home.ui.svg']);

  const expectedTar = buildTarArchive([
    { path: 'prompts/home.ui.svg', bytes: uiBytes },
    { path: 'prompts/relay.prompt.md', bytes: promptBytes },
  ]);
  assert.equal(Buffer.compare(filtered.tar, expectedTar), 0);
  assert.equal(filtered.sha256, createHash('sha256').update(expectedTar).digest('hex'));
  assert.equal(filtered.tar.includes('PROMPT_CARD_SENTINEL'), false);
  assert.equal(filtered.tar.includes('ARCH_CARD_SENTINEL'), false);
  assert.equal(filtered.tar.includes('prompts/home.ui.svg'), true);
});

test('buildHostPorts wraps runtimeMod.captureSource to exclude .prompt.svg and .arch.svg', () => {
  const uiBytes = Buffer.from('<svg/>');
  const cardBytes = Buffer.from('<svg>card</svg>');
  const runtimeMod = {
    captureSource: () => ({
      files: [
        { path: 'prompts/a.prompt.md', size: 4 },
        { path: 'prompts/a.prompt.svg', size: cardBytes.length },
        { path: 'prompts/a.arch.svg', size: cardBytes.length },
        { path: 'prompts/a.ui.svg', size: uiBytes.length },
      ],
      sources: [
        { path: 'prompts/a.prompt.md', bytes: Buffer.from('# A\n') },
        { path: 'prompts/a.prompt.svg', bytes: cardBytes },
        { path: 'prompts/a.arch.svg', bytes: cardBytes },
        { path: 'prompts/a.ui.svg', bytes: uiBytes },
      ],
      bytes: 4 + 2 * cardBytes.length + uiBytes.length,
      tar: Buffer.alloc(1024),
      sha256: '0'.repeat(64),
    }),
  };
  const ports = buildHostPorts({ runtimeMod });
  assert.equal(typeof ports.captureSource, 'function');
  assert.equal(ports.capture, ports.captureSource);
  assert.equal(Boolean(ports.captureSource.isDefaultCapture), false);

  const captured = ports.captureSource('/tmp/fake', {});
  assert.deepEqual(captured.files.map(f => f.path), ['prompts/a.prompt.md', 'prompts/a.ui.svg']);
  assert.equal(captured.bytes, 4 + uiBytes.length);
  assert.equal(captured.tar.includes('a.prompt.svg'), false);
  assert.equal(captured.tar.includes('a.arch.svg'), false);
  assert.equal(captured.tar.includes('a.ui.svg'), true);
});

test('runtime-jit operations exclude .prompt.svg and .arch.svg from dependencyLinks and captureRepository', t => {
  const work = makeTmp(t);
  mkdirSync(join(work, 'prompts'), { recursive: true });
  const md = [
    '# Sample',
    '',
    '## Dependencies',
    '- [Card](sample.prompt.svg)',
    '- [Arch](system.arch.svg)',
    '- [Screen](screen.ui.svg)',
    '- [Spec](spec.md)',
    '',
  ].join('\n');
  writeFileSync(join(work, 'prompts', 'sample.prompt.md'), md);
  writeFileSync(join(work, 'prompts', 'sample.prompt.svg'), '<svg>card</svg>');
  writeFileSync(join(work, 'prompts', 'system.arch.svg'), '<svg>arch</svg>');
  writeFileSync(join(work, 'prompts', 'screen.ui.svg'), '<svg>ui</svg>');
  writeFileSync(join(work, 'prompts', 'spec.md'), '# Spec\n');

  const links = dependencyLinks('prompts/sample.prompt.md', md).map(e => e.path);
  assert.deepEqual(links, ['prompts/screen.ui.svg', 'prompts/spec.md']);

  const captured = captureRepository(work);
  const paths = captured.sources.map(s => s.path).sort();
  assert.deepEqual(paths, ['prompts/sample.prompt.md', 'prompts/screen.ui.svg', 'prompts/spec.md']);
});

test('real runtime-client check --files and capture-source upload zero bytes for .prompt.svg and .arch.svg while keeping .ui.svg', async t => {
  const realClient = resolveRuntimeClientLocation(process.env)
    ?? (existsSync('/usr/lib/node_modules/@promptdriven/pdd/node_modules/@promptdriven/runtime-client/package.json')
      ? { dir: '/usr/lib/node_modules/@promptdriven/pdd/node_modules/@promptdriven/runtime-client' }
      : null);
  if (!realClient) {
    t.skip('No installed @promptdriven/runtime-client available in this environment');
    return;
  }

  const repo = makeTmp(t);
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });

  writeFileSync(
    join(repo, 'prompts', 'calc.prompt.md'),
    [
      '# Calculator',
      '',
      '![Architecture card](calc.prompt.svg)',
      '',
      'Adds two integers. Card link: [Card](calc.prompt.svg).',
      '',
      'See [System overview](overview.arch.svg) and ![Screen mockup](calc.ui.svg).',
      '',
      '## add',
      'Returns `a + b`.',
      '',
    ].join('\n'),
  );
  writeFileSync(
    join(repo, 'prompts', 'calc.prompt.svg'),
    `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'C'.repeat(80_000)} --></svg>\n`,
  );
  writeFileSync(
    join(repo, 'prompts', 'overview.arch.svg'),
    `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'A'.repeat(80_000)} --></svg>\n`,
  );
  writeFileSync(join(repo, 'prompts', 'calc.ui.svg'), '<svg xmlns="http://www.w3.org/2000/svg"><!-- UI_BYTES --></svg>\n');
  writeFileSync(
    join(repo, 'user_stories', 'calc.md'),
    '# Calculator Story\n\n## Acceptance criteria\n1. Adding 2 and 3 returns 5.\n',
  );
  writeFileSync(
    join(repo, 'tests', 'calc.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/calc.md',
      criteria: [{ id: 'AC1', text: 'Adding 2 and 3 returns 5.' }],
      initial_world: {},
      steps: [
        {
          step_id: 'step-1',
          entry_path: 'prompts/calc.prompt.md',
          operation: 'add',
          input: { a: 2, b: 3 },
          checks: [{ criterion_id: 'AC1', target: 'result', path: '/', op: 'equals', value: 5 }],
        },
      ],
    }, null, 2),
  );

  const git = args => {
    const r = spawnSync('git', args, { cwd: repo, encoding: 'utf8' });
    assert.equal(r.status, 0, `git ${args.join(' ')} failed: ${r.stderr}`);
  };
  git(['init', '-q']);
  git(['config', 'user.email', 'test@example.com']);
  git(['config', 'user.name', 'Test User']);
  git(['add', '.']);
  git(['commit', '-q', '-m', 'init']);

  const checkFiles = await runRunnerSubprocess('check', {
    clientDir: realClient.dir,
    payload: { cwd: repo, words: [], options: { '--files': true, '--json': true } },
  });
  assert.equal(checkFiles.code, 0, `check --files failed: ${checkFiles.stderr}`);
  const parsed = JSON.parse(checkFiles.stdout);
  const paths = (parsed.files ?? []).map(f => (typeof f === 'string' ? f : f.path));
  assert.equal(paths.includes('prompts/calc.prompt.md'), true, `expected prompt in ${JSON.stringify(paths)}`);
  assert.equal(paths.includes('prompts/calc.prompt.svg'), false, `.prompt.svg must never appear in --files: ${JSON.stringify(paths)}`);
  assert.equal(paths.includes('prompts/overview.arch.svg'), false, `.arch.svg must never appear in --files: ${JSON.stringify(paths)}`);
  assert.equal(paths.includes('prompts/calc.ui.svg'), true, `.ui.svg must be kept in --files: ${JSON.stringify(paths)}`);
  if (typeof parsed.bytes === 'number') {
    assert.ok(parsed.bytes < 20_000, `expected zero bytes for 160 KiB of excluded SVGs, got bytes=${parsed.bytes}`);
  }

  const capRes = await runRunnerSubprocess('capture-source', {
    clientDir: realClient.dir,
    payload: { root: repo, tests: ['tests/calc.json'] },
  });
  assert.equal(capRes.code, 0, `capture-source failed: ${capRes.stderr}`);
  const capJson = JSON.parse(capRes.stdout);
  assert.equal(capJson.files.includes('prompts/calc.prompt.svg'), false, `.prompt.svg must not appear in capture-source: ${JSON.stringify(capJson.files)}`);
  assert.equal(capJson.files.includes('prompts/overview.arch.svg'), false, `.arch.svg must not appear in capture-source: ${JSON.stringify(capJson.files)}`);
  assert.equal(capJson.files.includes('prompts/calc.ui.svg'), true, `.ui.svg must be kept in capture-source: ${JSON.stringify(capJson.files)}`);
});

function createRealSvgTestRepo(t, {
  promptSvgBytes = null,
  archSvgBytes = null,
  archRelPath = 'prompts/overview.arch.svg',
  archLinkHref = 'overview.arch.svg',
  gitignore = '',
} = {}) {
  const repo = makeTmp(t);
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  if (gitignore) writeFileSync(join(repo, '.gitignore'), gitignore);
  writeFileSync(
    join(repo, 'prompts', 'calc.prompt.md'),
    [
      '# Calculator',
      '',
      '![Architecture card](calc.prompt.svg)',
      '',
      'Adds two integers. Card link: [Card](calc.prompt.svg).',
      '',
      `See ![System overview](${archLinkHref}) and ![Screen mockup](calc.ui.svg).`,
      '',
      '<details>',
      '<summary>Inputs, outputs &amp; dependencies</summary>',
      '',
      '## Dependencies',
      `- [Card](calc.prompt.svg)`,
      `- [Overview](${archLinkHref})`,
      '- [Screen](calc.ui.svg)',
      '</details>',
      '',
      '## add',
      'Returns `a + b`.',
      '',
    ].join('\n'),
  );
  if (promptSvgBytes !== null) {
    writeFileSync(join(repo, 'prompts', 'calc.prompt.svg'), promptSvgBytes);
  }
  if (archSvgBytes !== null) {
    mkdirSync(dirname(join(repo, archRelPath)), { recursive: true });
    writeFileSync(join(repo, archRelPath), archSvgBytes);
  }
  writeFileSync(join(repo, 'prompts', 'calc.ui.svg'), '<svg xmlns="http://www.w3.org/2000/svg"><!-- UI_BYTES --></svg>\n');
  writeFileSync(
    join(repo, 'user_stories', 'calc.md'),
    '# Calculator Story\n\n## Acceptance criteria\n1. Adding 2 and 3 returns 5.\n',
  );
  writeFileSync(
    join(repo, 'tests', 'calc.json'),
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/calc.md',
      criteria: [{ id: 'AC1', text: 'Adding 2 and 3 returns 5.' }],
      initial_world: {},
      steps: [
        {
          step_id: 'step-1',
          entry_path: 'prompts/calc.prompt.md',
          operation: 'add',
          input: { a: 2, b: 3 },
          checks: [{ criterion_id: 'AC1', target: 'result', path: '/', op: 'equals', value: 5 }],
        },
      ],
    }, null, 2),
  );
  const git = args => {
    const r = spawnSync('git', args, { cwd: repo, encoding: 'utf8' });
    assert.equal(r.status, 0, `git ${args.join(' ')} failed: ${r.stderr}`);
  };
  git(['init', '-q']);
  git(['config', 'user.email', 'test@example.com']);
  git(['config', 'user.name', 'Test User']);
  git(['add', '.']);
  git(['commit', '-q', '-m', 'init']);
  return repo;
}

function findRealRuntimeClient() {
  return resolveRuntimeClientLocation(process.env)
    ?? (existsSync('/usr/lib/node_modules/@promptdriven/pdd/node_modules/@promptdriven/runtime-client/package.json')
      ? { dir: '/usr/lib/node_modules/@promptdriven/pdd/node_modules/@promptdriven/runtime-client', version: '2.4.0' }
      : null);
}

test('real runtime-client pre-excludes undrawn, gitignored, and >10 MB .prompt.svg/.arch.svg without exit 4 or disk mutation', async t => {
  const realClient = findRealRuntimeClient();
  if (!realClient) {
    t.skip('No installed @promptdriven/runtime-client available in this environment');
    return;
  }

  // (a) Undrawn/missing calc.prompt.svg and missing docs/overview.arch.svg (even with missing docs/ dir).
  const missingRepo = createRealSvgTestRepo(t, {
    promptSvgBytes: null,
    archSvgBytes: null,
    archRelPath: 'docs/overview.arch.svg',
    archLinkHref: '../docs/overview.arch.svg',
  });
  const missingCheck = await runRunnerSubprocess('check', {
    clientDir: realClient.dir,
    payload: { cwd: missingRepo, words: [], options: { '--files': true, '--json': true } },
  });
  assert.equal(missingCheck.code, 0, `undrawn SVG must not exit 4: stderr=${missingCheck.stderr}\nstdout=${missingCheck.stdout}`);
  const missingParsed = JSON.parse(missingCheck.stdout);
  const missingPaths = (missingParsed.files ?? []).map(f => (typeof f === 'string' ? f : f.path));
  assert.equal(missingPaths.includes('prompts/calc.prompt.md'), true);
  assert.equal(missingPaths.includes('prompts/calc.ui.svg'), true);
  assert.equal(missingPaths.includes('prompts/calc.prompt.svg'), false);
  assert.equal(missingPaths.includes('docs/overview.arch.svg'), false);
  assert.equal(existsSync(join(missingRepo, 'prompts', 'calc.prompt.svg')), false, 'must not create missing SVG on disk');
  assert.equal(existsSync(join(missingRepo, 'docs')), false, 'must not create missing ancestor dir on disk');

  // (b) .gitignore'd calc.prompt.svg present on disk must also succeed cleanly.
  const ignoredRepo = createRealSvgTestRepo(t, {
    promptSvgBytes: `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'I'.repeat(120_000)} --></svg>\n`,
    archSvgBytes: `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'G'.repeat(120_000)} --></svg>\n`,
    gitignore: '*.prompt.svg\n*.arch.svg\n',
  });
  const ignoredCheck = await runRunnerSubprocess('check', {
    clientDir: realClient.dir,
    payload: { cwd: ignoredRepo, words: [], options: { '--files': true, '--json': true } },
  });
  assert.equal(ignoredCheck.code, 0, `gitignored SVG must not exit 4: stderr=${ignoredCheck.stderr}\nstdout=${ignoredCheck.stdout}`);
  const ignoredParsed = JSON.parse(ignoredCheck.stdout);
  const ignoredPaths = (ignoredParsed.files ?? []).map(f => (typeof f === 'string' ? f : f.path));
  assert.equal(ignoredPaths.includes('prompts/calc.ui.svg'), true);
  assert.equal(ignoredPaths.includes('prompts/calc.prompt.svg'), false);
  assert.equal(ignoredPaths.includes('prompts/overview.arch.svg'), false);

  // (c) Huge 5.7 MB + 5.7 MB = 11.4 MB excluded SVGs must NOT trip LIMITS.bytes (10 MB).
  const hugePromptSvg = `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'P'.repeat(5_700_000)} --></svg>\n`;
  const hugeArchSvg = `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'A'.repeat(5_700_000)} --></svg>\n`;
  const hugeRepo = createRealSvgTestRepo(t, {
    promptSvgBytes: hugePromptSvg,
    archSvgBytes: hugeArchSvg,
  });
  const hugeCheck = await runRunnerSubprocess('check', {
    clientDir: realClient.dir,
    payload: { cwd: hugeRepo, words: [], options: { '--files': true, '--json': true } },
  });
  assert.equal(hugeCheck.code, 0, `>10 MB excluded SVGs must not trip LIMITS.bytes: stderr=${hugeCheck.stderr}\nstdout=${hugeCheck.stdout}`);
  const hugeParsed = JSON.parse(hugeCheck.stdout);
  const hugePaths = (hugeParsed.files ?? []).map(f => (typeof f === 'string' ? f : f.path));
  assert.equal(hugePaths.includes('prompts/calc.prompt.md'), true);
  assert.equal(hugePaths.includes('prompts/calc.ui.svg'), true);
  assert.equal(hugePaths.includes('prompts/calc.prompt.svg'), false);
  assert.equal(hugePaths.includes('prompts/overview.arch.svg'), false);
  const totalBytes = (hugeParsed.files ?? []).reduce((sum, f) => sum + (f.size ?? 0), 0);
  assert.ok(totalBytes < 20_000, `expected <20 KiB total closure without 11.4 MB SVGs, got ${totalBytes}`);
  // Real files on disk must be completely untouched.
  assert.equal(readFileSync(join(hugeRepo, 'prompts', 'calc.prompt.svg'), 'utf8').length, hugePromptSvg.length);
  assert.equal(readFileSync(join(hugeRepo, 'prompts', 'overview.arch.svg'), 'utf8').length, hugeArchSvg.length);
  // source_sha256 must match the ignored repo (identical prompt/story/test/ui.svg, different excluded SVGs).
  assert.equal(hugeParsed.source_sha256, ignoredParsed.source_sha256);
});

test('try-doors runShim passes runtimeMod to buildHostPorts and computes identical source_sha256 as try', async t => {
  // 1. Unit verification with mock runtime-client: runShim passes wrapped captureSource excluding .prompt.svg.
  const work = makeTmp(t);
  const fakeClient = join(work, 'fake-client');
  mkdirSync(join(fakeClient, 'src', 'runtime'), { recursive: true });
  writeFileSync(
    join(fakeClient, 'package.json'),
    JSON.stringify({ name: '@promptdriven/runtime-client', version: '2.4.0', type: 'module' }),
  );
  writeFileSync(join(fakeClient, 'src', 'index.mjs'), 'export * from "./runtime/index.mjs";\n');
  writeFileSync(
    join(fakeClient, 'src', 'runtime', 'index.mjs'),
    `export function captureSource() {
  return {
    files: [
      { path: 'prompts/calc.prompt.md', size: 8 },
      { path: 'prompts/calc.prompt.svg', size: 12 },
      { path: 'prompts/calc.ui.svg', size: 6 },
    ],
    sources: [
      { path: 'prompts/calc.prompt.md', bytes: Buffer.from('# Calc\\n\\n') },
      { path: 'prompts/calc.prompt.svg', bytes: Buffer.from('<svg>x</svg>') },
      { path: 'prompts/calc.ui.svg', bytes: Buffer.from('<svg/>') },
    ],
    bytes: 26,
    tar: Buffer.alloc(1024),
    sha256: '0'.repeat(64),
  };
}
export async function runShim(_descriptor, _argv, ports) {
  const cap = ports.captureSource('/tmp/nonexistent-pdd-test-root', {});
  return { sha256: cap.sha256, files: cap.files.map(f => f.path) };
}
`,
  );
  const shimRes = await runShim('/tmp/desc.json', [], {
    env: { ...process.env, PDD_RUNTIME_CLIENT_PATH: fakeClient },
  });
  const mod = await import(new URL(`file://${join(fakeClient, 'src', 'runtime', 'index.mjs')}`).href);
  const tryPorts = buildHostPorts({
    env: { ...process.env, PDD_RUNTIME_CLIENT_PATH: fakeClient },
    activeVersion: '2.4.0',
    runtimeMod: mod,
  });
  const tryCap = tryPorts.captureSource('/tmp/nonexistent-pdd-test-root', {});
  assert.deepEqual(shimRes.files, ['prompts/calc.prompt.md', 'prompts/calc.ui.svg']);
  assert.equal(shimRes.sha256, tryCap.sha256);

  // 2. Live verification against real @promptdriven/runtime-client: try and try-doors compute exact same source_sha256.
  const realClient = findRealRuntimeClient();
  if (!realClient) return;
  const repo = createRealSvgTestRepo(t, {
    promptSvgBytes: `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'S'.repeat(60_000)} --></svg>\n`,
    archSvgBytes: `<svg xmlns="http://www.w3.org/2000/svg"><!-- ${'R'.repeat(60_000)} --></svg>\n`,
  });
  const realMod = await import(new URL(`file://${join(realClient.dir, 'src', 'runtime', 'index.mjs')}`).href);
  const tryHost = buildHostPorts({
    env: { ...process.env, PDD_RUNTIME_CLIENT_PATH: realClient.dir },
    activeVersion: realClient.version,
    runtimeMod: realMod,
  });
  const expectedCapture = tryHost.captureSource(repo, { tests: ['prompts/calc.prompt.md'], appMap: null });
  assert.equal(expectedCapture.files.some(f => f.path.endsWith('.prompt.svg') || f.path.endsWith('.arch.svg')), false);

  // Set up a pinned program session descriptor with try's source_sha256 and invoke real runShim.
  // If try-doors omitted runtimeMod, runDoorCall would exit 125 with "The pinned program source changed".
  // With runtimeMod wired, source_sha256 matches and execution proceeds past source verification to auth.
  const stateDir = makeTmp(t);
  const programsDir = join(stateDir, 'programs');
  const triesDir = join(stateDir, 'tries');
  mkdirSync(programsDir, { recursive: true });
  mkdirSync(triesDir, { recursive: true });
  const sessionId = '11111111-1111-4111-8111-111111111111';
  const entry = 'prompts/calc.prompt.md';
  const programKey = createHash('sha256').update(`${repo}\0${entry}`).digest('hex');
  const effectiveHashes = Object.fromEntries(
    expectedCapture.sources
      .filter(f => f.path.endsWith('.prompt.md'))
      .map(f => [f.path, createHash('sha256').update(f.bytes).digest('hex')]),
  );
  writeFileSync(
    join(programsDir, `${programKey}.json`),
    JSON.stringify({
      id: sessionId,
      entry,
      origin: 'https://runtime.promptdriven.ai',
      login: 'test-user',
      app_map: null,
      app_map_hash: null,
      source_sha256: expectedCapture.sha256,
      prompt_hashes: expectedCapture.raw_prompt_hashes,
      effective_prompt_hashes: effectiveHashes,
      world_version: 0,
    }),
  );
  const descriptorPath = join(triesDir, `${sessionId}.door.json`);
  writeFileSync(
    descriptorPath,
    JSON.stringify({
      version: 1,
      root: repo,
      sessionId,
      origin: 'https://runtime.promptdriven.ai',
      login: 'test-user',
      prompt: entry,
      programEntry: entry,
      operation: 'add',
      name: 'calc',
      inputSchema: { type: 'object', properties: { argv: { type: 'array', items: { type: 'string' } } }, required: ['argv'] },
      promptHashes: expectedCapture.raw_prompt_hashes,
      effectivePromptHashes: effectiveHashes,
      promptHash: effectiveHashes[entry],
      stateDir,
      repoState: join(stateDir, 'repos', 'test.json'),
    }),
  );
  let stderrBuf = '';
  const exitCode = await runShim(descriptorPath, ['2', '3'], {
    env: { ...process.env, PDD_RUNTIME_CLIENT_PATH: realClient.dir, PDD_STATE_DIR: stateDir },
    gh: () => ({ status: 1, stdout: '', stderr: 'not logged in' }),
    stdout: { write() {} },
    stderr: { isTTY: false, write(chunk) { stderrBuf += String(chunk); } },
    stdin: { isTTY: true },
  });
  assert.equal(exitCode, 125);
  assert.equal(
    stderrBuf.includes('pinned program source changed'),
    false,
    `try-doors must compute the same source_sha256 as try (no source mismatch): ${stderrBuf}`,
  );
  assert.match(stderrBuf, /gh auth login/i, `expected execution to pass source_sha256 pin check and reach auth: ${stderrBuf}`);
});

test('operations.mjs dependencyLinks handles fenced code, 4-backtick fences, inline </details>, case-insensitive heading, and contract cap', t => {
  // 1. Links inside fenced code blocks inside ## Dependencies must NOT leak.
  const fencedMd = [
    '# Sample',
    '',
    '## Dependencies',
    '- [Real](./real.prompt.md)',
    '```md',
    '- [InsideFence](./inside-fence.prompt.md)',
    '```',
    '- [AfterFence](./after-fence.prompt.md)',
    '',
  ].join('\n');
  assert.deepEqual(
    dependencyLinks('prompts/sample.prompt.md', fencedMd).map(e => e.path),
    ['prompts/real.prompt.md', 'prompts/after-fence.prompt.md'],
  );

  // 2. 4-backtick fence containing inner 3-backtick fence and </details> must NOT close prematurely.
  const fourBacktickMd = [
    '# Sample',
    '<details>',
    '<summary>Inputs, outputs &amp; dependencies</summary>',
    '',
    '## Dependencies',
    '- [Real](./real.prompt.md)',
    '````md',
    '```',
    '</details>',
    '- [Inside4](./inside4.prompt.md)',
    '````',
    '~~~~md',
    '~~~',
    '- [InsideTilde4](./inside-tilde4.prompt.md)',
    '~~~~',
    '</details>',
    '- [AfterDetails4](./after-details4.prompt.md)',
    '',
  ].join('\n');
  assert.deepEqual(
    dependencyLinks('prompts/sample.prompt.md', fourBacktickMd).map(e => e.path),
    ['prompts/real.prompt.md'],
  );

  // 3. Inline </details> with trailing text on the same line keeps pre-</details> link and stops cleanly.
  const inlineDetailsMd = [
    '<details>',
    '<summary>Inputs, outputs &amp; dependencies</summary>',
    '',
    '## Dependencies',
    '- [Before](./before.prompt.md)</details> trailing [AfterInline](./after-inline.prompt.md)',
    '- [AfterNextLine](./after-next.prompt.md)',
    '',
  ].join('\n');
  assert.deepEqual(
    dependencyLinks('prompts/sample.prompt.md', inlineDetailsMd).map(e => e.path),
    ['prompts/before.prompt.md'],
  );

  // 4. Case-insensitive ## dependencies heading + .prompt.svg/.arch.svg exclusion vs .ui.svg inclusion.
  const caseInsensitiveMd = [
    '# Lowercase deps',
    '',
    '## dependencies',
    '- [Card](card.prompt.svg)',
    '- [Arch](system.arch.svg)',
    '- [UI](screen.ui.svg)',
    '- [Contract](../contracts/domain.md#rule)',
    '',
    '## Overview',
    '- [Ignored](../contracts/other.md)',
    '',
  ].join('\n');
  assert.deepEqual(
    dependencyLinks('prompts/sample.prompt.md', caseInsensitiveMd).map(e => e.path),
    ['prompts/screen.ui.svg', 'contracts/domain.md'],
  );

  // 5. captureRepository enforces 64 KiB cap on non-prompt contracts while keeping smaller contracts and prompts.
  const work = makeTmp(t);
  mkdirSync(join(work, 'prompts'), { recursive: true });
  mkdirSync(join(work, 'contracts'), { recursive: true });
  writeFileSync(
    join(work, 'prompts', 'app.prompt.md'),
    [
      '# App',
      '',
      '## dependencies',
      '- [Small](../contracts/small.md)',
      '- [Huge](../contracts/huge.md)',
      '- [UI](app.ui.svg)',
      '- [Card](app.prompt.svg)',
      '',
    ].join('\n'),
  );
  writeFileSync(join(work, 'contracts', 'small.md'), '# Small\n' + 'a'.repeat(1024));
  writeFileSync(join(work, 'contracts', 'huge.md'), '# Huge\n' + 'b'.repeat(70 * 1024));
  writeFileSync(join(work, 'prompts', 'app.ui.svg'), '<svg/>');
  writeFileSync(join(work, 'prompts', 'app.prompt.svg'), '<svg>card</svg>');
  const captured = captureRepository(work);
  const capturedPaths = captured.sources.map(s => s.path).sort();
  assert.deepEqual(capturedPaths, ['contracts/small.md', 'prompts/app.prompt.md', 'prompts/app.ui.svg']);
});

test('runtime-client SemVer ceiling pin and PDD_RUNTIME_CLIENT_HINT_VERSION handling in JS', async t => {
  assert.equal(RUNTIME_CLIENT_DEFAULT_SPEC.includes('@latest'), false);
  assert.equal(RUNTIME_CLIENT_DEFAULT_SPEC, '@promptdriven/runtime-client@>=2.2.0 <3.0.0');

  assert.equal(isWithinSemverCeiling('2.4.0'), true);
  assert.equal(isWithinSemverCeiling('2.99.9'), true);
  assert.equal(isWithinSemverCeiling('3.0.0'), false);
  assert.equal(isWithinSemverCeiling('3.1.0-rc.1'), false);
  assert.equal(isWithinSemverCeiling('invalid'), false);

  // resolveRefreshSpec respects valid <3.0.0 hints and rejects >=3.0.0, <2.2.0, or malformed hints.
  assert.equal(resolveRefreshSpec({ env: {} }), RUNTIME_CLIENT_DEFAULT_SPEC);
  assert.equal(
    resolveRefreshSpec({ env: { PDD_RUNTIME_CLIENT_HINT_VERSION: '2.7.3' } }),
    '@promptdriven/runtime-client@2.7.3',
  );
  assert.equal(
    resolveRefreshSpec({ env: { PDD_RUNTIME_CLIENT_HINT_VERSION: 'v2.8.0-rc.1' } }),
    '@promptdriven/runtime-client@2.8.0-rc.1',
  );
  for (const badHint of ['3.0.0', '3.1.0', '2.1.9', '1.9.0', 'latest', '2.5.0; rm -rf /']) {
    assert.equal(
      resolveRefreshSpec({ env: { PDD_RUNTIME_CLIENT_HINT_VERSION: badHint } }),
      RUNTIME_CLIENT_DEFAULT_SPEC,
      `expected bad hint ${badHint} to fall back to pinned SemVer range`,
    );
  }

  // Managed client >=3.0.0 is ignored in favor of bundled client.
  const work = makeTmp(t);
  const managedHome = join(work, 'managed');
  const pkgRoot = join(work, 'pkg');
  writeFakeClient(join(pkgRoot, 'node_modules', '@promptdriven', 'runtime-client'), '2.4.0');
  writeFakeClient(join(managedHome, 'current', 'node_modules', '@promptdriven', 'runtime-client'), '3.0.0');
  const loc = resolveRuntimeClientLocation({ PDD_RUNTIME_CLIENT_HOME: managedHome, PDD_PACKAGE_ROOT: pkgRoot });
  assert.equal(loc?.version, '2.4.0');
  assert.equal(loc?.source, 'package');

  // refreshManagedRuntimeClient passes pinned spec (never @latest), respects valid hint, and rejects downloaded 3.0.0.
  const specLog = join(work, 'spec-log.txt');
  const fakeNpm = join(work, 'fake-npm');
  writeFileSync(
    fakeNpm,
    `#!/bin/sh
prefix=""
last=""
while [ $# -gt 0 ]; do
  if [ "$1" = "--prefix" ]; then
    prefix="$2"
    shift 2
  else
    last="$1"
    shift
  fi
done
printf '%s\\n' "$last" >> '${specLog}'
dest="$prefix/node_modules/@promptdriven/runtime-client"
mkdir -p "$dest/src/runtime"
ver="\${FAKE_NPM_VERSION:-2.5.0}"
printf '{"name":"@promptdriven/runtime-client","version":"%s","type":"module"}\\n' "$ver" > "$dest/package.json"
printf 'export * from "./runtime/index.mjs";\\n' > "$dest/src/index.mjs"
printf 'export const ok = true;\\n' > "$dest/src/runtime/index.mjs"
exit 0
`,
  );
  chmodSync(fakeNpm, 0o755);

  const cleanManaged = join(work, 'managed-refresh');
  const r1 = refreshManagedRuntimeClient({
    env: { ...process.env, PDD_RUNTIME_CLIENT_HOME: cleanManaged, PDD_NPM_BIN: fakeNpm, FAKE_NPM_VERSION: '2.5.0' },
  });
  assert.equal(r1.ok, true);
  assert.equal(r1.version, '2.5.0');

  const r2 = refreshManagedRuntimeClient({
    env: {
      ...process.env,
      PDD_RUNTIME_CLIENT_HOME: cleanManaged,
      PDD_NPM_BIN: fakeNpm,
      PDD_RUNTIME_CLIENT_HINT_VERSION: '2.6.1',
      FAKE_NPM_VERSION: '2.6.1',
    },
  });
  assert.equal(r2.ok, true);
  assert.equal(r2.version, '2.6.1');

  // Downloading 3.0.0 must fail closed and preserve 2.6.1 in current/.
  const r3 = refreshManagedRuntimeClient({
    env: {
      ...process.env,
      PDD_RUNTIME_CLIENT_HOME: cleanManaged,
      PDD_NPM_BIN: fakeNpm,
      PDD_RUNTIME_CLIENT_HINT_VERSION: '3.0.0',
      FAKE_NPM_VERSION: '3.0.0',
    },
  });
  assert.equal(r3.ok, false);
  assert.match(r3.reason, /<3\.0\.0/);
  assert.equal(resolveRuntimeClientLocation({ PDD_RUNTIME_CLIENT_HOME: cleanManaged })?.version, '2.6.1');

  const recordedSpecs = readFileSync(specLog, 'utf8').trim().split('\n');
  assert.deepEqual(recordedSpecs, [
    '@promptdriven/runtime-client@>=2.2.0 <3.0.0',
    '@promptdriven/runtime-client@2.6.1',
    '@promptdriven/runtime-client@>=2.2.0 <3.0.0',
  ]);

  // createHintAwareFetch must NOT trigger background refresh for >=3.0.0 hints.
  const majorMarker = join(work, 'major-called.txt');
  const majorNpm = join(work, 'major-npm');
  writeFileSync(majorNpm, `#!/bin/sh\necho called > '${majorMarker}'\nexit 0\n`);
  chmodSync(majorNpm, 0o755);
  const majorFetch = createHintAwareFetch({
    activeVersion: '2.4.0',
    env: { ...process.env, PDD_RUNTIME_CLIENT_HOME: cleanManaged, PDD_NPM_BIN: majorNpm },
    baseFetch: async () => new Response(JSON.stringify({ ok: true, latest_runtime_client: '3.0.0' }), {
      status: 200,
      headers: { 'content-type': 'application/json', 'x-pdd-latest-runtime-client': '3.0.0' },
    }),
  });
  await majorFetch('https://runtime.promptdriven.ai/v1/capacity');
  await new Promise(r => setTimeout(r, 150));
  assert.equal(existsSync(majorMarker), false, '3.0.0 hint must not spawn background refresh');
});

test('Save as Test reloads names on each save, even when MCP started empty', async () => {
  let revision = 0;
  const latest = () => ({
    '/repo/tests/echo.json': JSON.stringify({
      story_path: 'user_stories/echo.md',
      criteria: [{id: 'blue-' + ++revision, text: '**return-blue** Return blue.'}],
      steps: [],
    }),
  });
  const request = JSON.stringify({method:'tools/call', params:{
    name:'try_save_case', arguments:{story:'echo', criterion_id:'return-blue'},
  }});
  const input = Readable.from([Buffer.from(request + '\n' + request + '\n')]);
  let text = '';
  for await (const chunk of namedCaseInput({parseScenarioJson:JSON.parse}, {}, input, latest)) text += chunk;
  assert.deepEqual(text.trim().split('\n').map(line => JSON.parse(line).params.arguments.criterion_id), ['blue-1','blue-2']);
});

test('live-local declines a write without an interactive terminal', async () => {
  const { liveLocal } = buildHostPorts({liveLocal:true, terminalOutput:false});
  assert.equal(liveLocal.terminal, false);
  assert.deepEqual(await liveLocal.confirm({binding_id:'demo', argv:['demo']}), {confirmed:false});
});

test('Client JIT filters the environment of a real compiler child', async t => {
  const home = makeTmp(t);
  const fixture = join(home, 'claude');
  const log = join(home, 'child-env.json');
  writeFileSync(fixture, [
    '#!' + process.execPath,
    "const fs = require('node:fs');",
    "process.stdin.resume();",
    "process.stdin.on('end', () => {",
    '  fs.writeFileSync(' + JSON.stringify(log) + ', JSON.stringify(process.env));',
    '  process.stdout.write(JSON.stringify(' + JSON.stringify({
      schema_version: 'prompt-runtime.sim-ast.v1', vm_version: '1',
      classification: 'compilable', operations: { op: { mode: 'ast', entry_fn: 'op' } },
      python_source: 'def op(inp):\n    return 1\n',
    }) + '));',
    '});',
  ].join('\n'));
  chmodSync(fixture, 0o755);
  const allowed = {
    HOME: home, PATH: home, LANG: 'C', TZ: 'UTC',
    OPENAI_API_KEY: 'fixture-openai-key',
    ANTHROPIC_API_KEY: 'fixture-anthropic-key',
    AWS_PROFILE: 'fixture-profile',
    AWS_ACCESS_KEY_ID: 'fixture-aws-key',
    aws_session_token: 'fixture-aws-session',
    GOOGLE_APPLICATION_CREDENTIALS: join(home, 'vertex.json'),
    GEMINI_API_KEY: 'fixture-gemini-key',
    CLAUDE_CODE_USE_VERTEX: '1',
    CLAUDE_CONFIG_DIR: join(home, 'claude-home'),
    CODEX_HOME: join(home, 'codex-home'),
    PDD_STATE_DIR: join(home, 'pdd-state'),
    PDD_NATIVE_BIN_DIR: join(home, 'native'),
    PDD_CLAUDE_BIN: join(home, 'custom-claude'),
    PDD_CODEX_RUNTIME_ROOT: join(home, 'codex-runtime'),
    GH_TOKEN: 'fixture-gh-token',
    GITHUB_TOKEN: 'fixture-github-token',
  };
  const blocked = [
    'SSH_AUTH_SOCK', 'NPM_TOKEN', 'BASH_ENV', 'ENV', 'NODE_OPTIONS', 'FIXTURE_TOKEN',
    'fixture_secret', 'FIXTURE_PASSWORD', 'fixture_API_key', 'CODEX_THREAD_ID',
    'CLAUDECODE', 'PDD_RUNTIME_URL', 'PDD_COMPILED_SCENARIOS_FILE',
    'PDD_RUNTIME_TOKEN', 'PDD_ACCESS_TOKEN', 'PDD_AUTH_TOKEN', 'STRIPE_KEY', 'DATABASE_URL',
  ];
  const env = { ...allowed, ...Object.fromEntries(blocked.map(name => [name, 'synthetic-value'])) };
  const host = await createClientJitHost({
    root: home, stateDir: home, provider: 'claude', env,
    runtime: { inventory: { createArtifactInventory: () => ({}) } },
  });
  t.after(host.close);
  const artifact = await host.moduleHost.generate({
    project_id: 'fixture',
    target: { path: 'prompts/op.prompt.md', operation: 'op', semantic_digest: 'a'.repeat(64) },
    compiler_id: 'fixture', toolchain_id: 'fixture', execution_abi: 'fixture',
    platform: process.platform, prompt: '# Op\n\nReturn one.', sources: [], interfaces: [], declared_ports: [],
  });
  assert.equal(JSON.parse(Buffer.from(artifact)).operations.op.entry_fn, 'op');
  const child = JSON.parse(readFileSync(log, 'utf8'));
  for (const [name, value] of Object.entries(allowed)) assert.equal(child[name], value, name);
  for (const name of blocked) assert.equal(child[name], undefined, name);
  assert.equal(env.FIXTURE_TOKEN, 'synthetic-value');
});

test('binding trace filtering keeps --files stderr clean and collapses wrong-name in --explain-bindings', () => {
  const header = 'Bindings: test/runtime/demo.json; boundary: step-minimal closure';
  const boundLine = 's1: prompts/app.prompt.md: fs.read: bound; considered: simulation clock.now (wrong-name), simulation fs.read (selected), simulation fs.write (wrong-operation)';
  const missingLine = 's1: prompts/app.prompt.md: http.request: missing; considered: simulation clock.now (wrong-name), simulation fs.read (wrong-name); repair: Fix the fixture name to http.request.';
  const localReadLine = 'Local read (discovery, not uploaded): user_stories/demo.md';
  const coverageLine = 'Runtime coverage: 10 of 12 prompts checkable, 2 native-only';
  const interpCoverageLine = 'Interpreter coverage: 1 of 1 prompts checkable, 0 native-only';
  const bindingCovLine = 'Module binding coverage unavailable: no pdd-bindings.json.';
  const realWarning = 'Warning: skipped nested fixture project test/fixtures/demo.';

  assert.equal(isBindingTraceLine(header), true);
  assert.equal(isBindingTraceLine(boundLine), true);
  assert.equal(isBindingTraceLine(missingLine), true);
  assert.equal(isBindingTraceLine(realWarning), false);
  assert.equal(isFilesStderrNoiseLine(localReadLine), true);
  assert.equal(isFilesStderrNoiseLine(coverageLine), true);
  assert.equal(isFilesStderrNoiseLine(interpCoverageLine), true);
  assert.equal(isFilesStderrNoiseLine(bindingCovLine), true);
  assert.equal(isFilesStderrNoiseLine(realWarning), false);

  const stderrChunks = [];
  const filteredErr = wrapLineFilteredStream(
    { isTTY: false, write: chunk => stderrChunks.push(chunk) },
    line => (isFilesStderrNoiseLine(line) ? null : line),
  );
  filteredErr.write(`${realWarning}\n${header}\n${boundLine}\n${missingLine}\n${localReadLine}\n${coverageLine}\n${interpCoverageLine}\n${bindingCovLine}\n`);
  filteredErr.flush();
  assert.equal(stderrChunks.join(''), `${realWarning}\n`);

  const compactBound = formatExplainBindingLine(boundLine, { verbose: false });
  assert.ok(!compactBound.includes('clock.now (wrong-name)'), compactBound);
  assert.ok(compactBound.includes('simulation fs.read (selected)'), compactBound);
  assert.ok(compactBound.includes('simulation fs.write (wrong-operation)'), compactBound);
  assert.ok(compactBound.includes('+1 wrong-name candidate omitted; pass --verbose for all'), compactBound);

  const compactMissing = formatExplainBindingLine(missingLine, { verbose: false });
  assert.ok(!compactMissing.includes('(wrong-name)'), compactMissing);
  assert.ok(compactMissing.includes('2 wrong-name candidates omitted; pass --verbose for all'), compactMissing);
  assert.ok(compactMissing.endsWith('; repair: Fix the fixture name to http.request.'), compactMissing);

  assert.equal(formatExplainBindingLine(boundLine, { verbose: true }), boundLine);
});

test('runtime-runner forwards archGraphPath and root-contained archGraphFiles to runCheck and runTry', t => {
  const tmp = makeTmp(t);
  const clientDir = join(tmp, 'client');
  writeFakeClient(clientDir, '2.5.0');
  const callsLog = join(tmp, 'calls.json');
  writeFileSync(join(clientDir, 'src', 'runtime', 'index.mjs'), `
    import { existsSync, readFileSync, writeFileSync } from 'node:fs';
    function record(fn, req, ports) {
      const prev = existsSync(${JSON.stringify(callsLog)}) ? JSON.parse(readFileSync(${JSON.stringify(callsLog)}, 'utf8')) : [];
      const files = ports?.archGraphFiles;
      prev.push({
        fn,
        archGraphPath: req.archGraphPath ?? null,
        hasKey: Object.hasOwn(req, 'archGraphPath'),
        hasArchGraphFiles: Boolean(files),
        methods: files ? ['realpath', 'lstat', 'readlink', 'openContained', 'fstat', 'read', 'close', 'repositoryRoot', 'workspaceFiles'].filter(m => typeof files[m] === 'function') : [],
      });
      writeFileSync(${JSON.stringify(callsLog)}, JSON.stringify(prev, null, 2));
      return 0;
    }
    export async function runCheck(req, ports) { return record('runCheck', req, ports); }
    export async function runTry(req, ports) { return record('runTry', req, ports); }
  `);
  const repoDir = join(tmp, 'repo');
  mkdirSync(join(repoDir, '.pdd'), { recursive: true });
  writeFileSync(join(repoDir, '.pdd', 'arch-graph.json'), JSON.stringify({
    schema_version: 'pdd.arch-graph.v1',
    parts: [], architecture_docs: [], nodes: [], edges: [], boundaries: [], world_writers: [],
  }));
  const runnerPath = join(dirname(fileURLToPath(import.meta.url)), '..', 'runtime-jit', 'runtime-runner.mjs');
  for (const [sub, payload] of [
    ['check', { cwd: repoDir, words: [], options: {}, arch_graph_path: '.pdd/arch-graph.json' }],
    ['try', { cwd: repoDir, words: [], options: {}, arch_graph_path: '.pdd/arch-graph.json' }],
    ['check', { cwd: repoDir, words: [], options: {} }],
  ]) {
    const res = spawnSync(process.execPath, [runnerPath, sub], {
      cwd: repoDir,
      encoding: 'utf8',
      env: { ...process.env, PDD_RUNTIME_CLIENT_PATH: clientDir, PDD_RUNTIME_PAYLOAD: JSON.stringify(payload) },
    });
    assert.equal(res.status, 0, res.stderr);
  }
  const calls = JSON.parse(readFileSync(callsLog, 'utf8'));
  assert.equal(calls.length, 3);
  for (const idx of [0, 1]) {
    assert.equal(calls[idx].archGraphPath, '.pdd/arch-graph.json');
    assert.equal(calls[idx].hasKey, true);
    assert.equal(calls[idx].hasArchGraphFiles, true);
    assert.equal(calls[idx].methods.length, 9);
  }
  assert.equal(calls[2].hasKey, false);
  assert.equal(calls[2].hasArchGraphFiles, false);
});

function readPackageVersion(pkgDir) {
  try {
    const pkg = JSON.parse(readFileSync(join(pkgDir, 'package.json'), 'utf8'));
    return typeof pkg?.version === 'string' ? pkg.version : null;
  } catch {
    return null;
  }
}

function resolveRuntimeClientArchGraphModule() {
  const repoRoot = join(dirname(fileURLToPath(import.meta.url)), '..');
  const explicitDir = process.env.PDD_RUNTIME_CLIENT_DIR?.trim() || '';
  const localDir = join(repoRoot, 'node_modules', '@promptdriven', 'runtime-client');
  const localVersion = readPackageVersion(localDir);
  const managedDir = process.env.HOME
    ? join(process.env.HOME, '.pdd', 'runtime-client', 'current', 'node_modules', '@promptdriven', 'runtime-client')
    : '';
  const candidates = explicitDir
    ? [explicitDir]
    : [localDir, ...(managedDir ? [managedDir] : [])];
  for (const dir of candidates) {
    const archGraphPath = join(dir, 'src', 'runtime', 'arch-graph.mjs');
    if (existsSync(archGraphPath)) {
      return {
        found: true,
        archGraphPath,
        checkCorePath: join(dirname(archGraphPath), 'runtime-check-core.mjs'),
        version: readPackageVersion(dir),
        localVersion,
        explicitDir,
      };
    }
  }
  const detectedVersion = (explicitDir ? readPackageVersion(explicitDir) : null)
    ?? localVersion
    ?? (managedDir ? readPackageVersion(managedDir) : null);
  return {
    found: false,
    archGraphPath: null,
    checkCorePath: null,
    version: detectedVersion,
    localVersion,
    explicitDir,
  };
}

function assertStrictArchGraphV1(doc) {
  assert.equal(doc.schema_version, 'pdd.arch-graph.v1');
  const expectedTopKeys = ['architecture_docs', 'boundaries', 'edges', 'nodes', 'parts', 'schema_version', 'world_writers'];
  assert.deepEqual(Object.keys(doc).sort(), expectedTopKeys);
  const isNodeId = value => typeof value === 'string' && value.length > 0 && !value.includes('#')
    && !value.includes('\\') && !value.split('/').some(seg => !seg || seg === '.' || seg === '..' || seg.toLowerCase() === '.git')
    && (value.includes('/') || /[^.]\.[^.]/.test(value));
  for (const part of doc.parts) {
    assert.deepEqual(Object.keys(part).sort(), ['folder', 'id', 'line', 'what']);
    assert.equal(typeof part.id, 'string');
    assert.equal(typeof part.folder, 'string');
    assert.ok(typeof part.what === 'string' && part.what.trim().length > 0);
    assert.ok(Number.isSafeInteger(part.line) && part.line > 0);
  }
  const nodeIds = new Set();
  for (const node of doc.nodes) {
    assert.ok(isNodeId(node.id), `invalid nodeId: ${node.id}`);
    assert.ok(!nodeIds.has(node.id), `duplicate nodeId: ${node.id}`);
    nodeIds.add(node.id);
    for (const [key, value] of Object.entries(node)) {
      assert.ok(value !== null && value !== undefined, `node.${key} must be omitted rather than null`);
      if (key === 'native_only') assert.equal(typeof value, 'boolean');
      else assert.equal(typeof value, 'string');
    }
  }
  for (const edge of doc.edges) {
    assert.ok(nodeIds.has(edge.from), `edge.from missing: ${edge.from}`);
    assert.ok(nodeIds.has(edge.to), `edge.to missing: ${edge.to}`);
    for (const [key, value] of Object.entries(edge)) {
      assert.ok(value !== null && value !== undefined, `edge.${key} must be omitted rather than null`);
    }
  }
  for (const boundary of doc.boundaries) {
    assert.ok(!Object.hasOwn(boundary, 'contracts'), 'boundaries[] must not include extra contracts key');
    assert.deepEqual(Object.keys(boundary).sort(), ['contract', 'from', 'line', 'source', 'to', 'what_crosses']);
    assert.ok(typeof boundary.contract === 'string' && !boundary.contract.includes('#'), `boundary.contract must not include #: ${boundary.contract}`);
    assert.ok(typeof boundary.source === 'string' && !boundary.source.includes('#'));
    assert.ok(Number.isSafeInteger(boundary.line) && boundary.line > 0);
  }
  for (const writer of doc.world_writers) {
    assert.deepEqual(Object.keys(writer).sort(), ['key', 'line', 'source', 'writer']);
    assert.equal(typeof writer.key, 'string');
    assert.equal(typeof writer.writer, 'string');
    assert.equal(typeof writer.source, 'string');
    assert.ok(Number.isSafeInteger(writer.line) && writer.line > 0);
  }
}

test('createArchGraphHostFiles enforces containment, strict v1 schema, and capture exclusion', t => {
  const tmp = makeTmp(t);
  const repoDir = join(tmp, 'repo');
  const outsideFile = join(tmp, 'outside.json');
  mkdirSync(join(repoDir, '.pdd'), { recursive: true });
  writeFileSync(outsideFile, '{"secret":true}');
  const graphDoc = {
    schema_version: 'pdd.arch-graph.v1',
    parts: [{ id: 'core', folder: 'prompts/core', what: 'Core logic.', line: 3 }],
    architecture_docs: [],
    nodes: [
      { id: 'prompts/core/app.prompt.md', kind: 'prompt', title: 'App', native_only: false, part: 'core' },
      { id: 'contracts/world.md', kind: 'contract', title: 'World' },
    ],
    edges: [
      { from: 'prompts/core/app.prompt.md', to: 'contracts/world.md', kind: 'uses_contract', source_line: 4, anchor: 'orders' },
    ],
    boundaries: [
      { from: ['caller'], to: ['core'], what_crosses: 'req', contract: 'contracts/world.md', source: 'product/plan.md', line: 7 },
    ],
    world_writers: [{ key: 'orders', writer: 'core', source: 'contracts/world.md', line: 3 }],
  };
  const graphPath = join(repoDir, '.pdd', 'arch-graph.json');
  writeFileSync(graphPath, JSON.stringify(graphDoc));
  symlinkSync(outsideFile, join(repoDir, '.pdd', 'escape.json'));

  const files = createArchGraphHostFiles();
  const realRoot = files.realpath(repoDir);
  const rootStat = files.lstat(realRoot);
  assert.throws(() => files.openContained({
    root: realRoot, rootStat, target: outsideFile, targetStat: files.lstat(outsideFile), flags: constants.O_RDONLY,
  }));
  const realGraph = files.realpath(graphPath);
  const fd = files.openContained({
    root: realRoot, rootStat, target: realGraph, targetStat: files.lstat(realGraph), flags: constants.O_RDONLY,
  });
  try {
    const buf = Buffer.alloc(4096);
    const n = files.read(fd, buf, 0, buf.length, 0);
    const parsed = JSON.parse(buf.subarray(0, n).toString('utf8'));
    assert.deepEqual(parsed, graphDoc);
    assertStrictArchGraphV1(parsed);
  } finally {
    files.close(fd);
  }

  // Always-run strict schema check catches null optional fields, extra contracts key, # fragments, and invalid nodeIds.
  assert.throws(() => assertStrictArchGraphV1({ ...graphDoc, nodes: [{ id: 'no-dot', kind: 'code' }], edges: [] }));
  assert.throws(() => assertStrictArchGraphV1({ ...graphDoc, nodes: [{ id: 'prompts/a.prompt.md', kind: 'prompt', title: null }], edges: [] }));
  assert.throws(() => assertStrictArchGraphV1({ ...graphDoc, boundaries: [{ ...graphDoc.boundaries[0], contracts: ['contracts/world.md'] }] }));
  assert.throws(() => assertStrictArchGraphV1({ ...graphDoc, boundaries: [{ ...graphDoc.boundaries[0], contract: 'contracts/world.md#orders' }] }));

  // captureSource post-stripper never includes .pdd/arch-graph.json as user source.
  const cleaned = stripExcludedPromptSvgsFromCapture({
    files: [{ path: 'prompts/core/app.prompt.md', size: 10 }, { path: '.pdd/arch-graph.json', size: 20 }],
    sources: [{ path: 'prompts/core/app.prompt.md', bytes: 'x' }, { path: '.pdd/arch-graph.json', bytes: '{}' }],
    dirty_files: ['.pdd/arch-graph.json'],
    source_dirty: true,
    bytes: 30,
  });
  assert.deepEqual(cleaned.files.map(f => f.path), ['prompts/core/app.prompt.md']);
  assert.deepEqual(cleaned.sources.map(s => s.path), ['prompts/core/app.prompt.md']);
  assert.deepEqual(cleaned.dirty_files, []);
  assert.equal(cleaned.source_dirty, false);
});

test('real runtime-client loadArchGraph and requestedArchGraph accept root and subdirectory absolute paths', async t => {
  const resolved = resolveRuntimeClientArchGraphModule();
  const requireArchGraph = Boolean(resolved.explicitDir)
    || process.env.PDD_REQUIRE_ARCH_GRAPH_CLIENT === '1'
    || (resolved.localVersion !== null && compareSemver(resolved.localVersion, '2.5.0') >= 0);
  if (!resolved.found) {
    assert.ok(
      !requireArchGraph,
      `Expected @promptdriven/runtime-client src/runtime/arch-graph.mjs (explicitDir=${resolved.explicitDir || 'none'}, localVersion=${resolved.localVersion ?? 'missing'}, PDD_REQUIRE_ARCH_GRAPH_CLIENT=${process.env.PDD_REQUIRE_ARCH_GRAPH_CLIENT ?? 'unset'}).`,
    );
    t.skip(`runtime-client ${resolved.version ?? 'uninstalled'} < 2.5.0 (package-lock.json pins 2.4.1; 2.5.0+ ships arch-graph.mjs)`);
    return;
  }
  const { loadArchGraph } = await import(pathToFileURL(resolved.archGraphPath).href);
  const { withGraphHost, requestedArchGraph } = await import(pathToFileURL(resolved.checkCorePath).href);

  const tmp = makeTmp(t);
  const repoDir = join(tmp, 'repo');
  const subDir = join(repoDir, 'packages', 'sub');
  const outsideFile = join(tmp, 'outside.json');
  mkdirSync(join(repoDir, '.pdd'), { recursive: true });
  mkdirSync(subDir, { recursive: true });
  writeFileSync(outsideFile, '{"secret":true}');
  const gitInit = spawnSync('git', ['init', '-q'], { cwd: repoDir, encoding: 'utf8' });
  assert.equal(gitInit.status, 0, gitInit.stderr);

  const graphDoc = {
    schema_version: 'pdd.arch-graph.v1',
    parts: [{ id: 'core', folder: 'prompts/core', what: 'Core logic.', line: 3 }],
    architecture_docs: [],
    nodes: [{ id: 'prompts/core/app.prompt.md', kind: 'prompt', title: 'App', native_only: false, part: 'core' }],
    edges: [],
    boundaries: [],
    world_writers: [{ key: 'orders', writer: 'core', source: 'contracts/world.md', line: 3 }],
  };
  const absGraphPath = join(repoDir, '.pdd', 'arch-graph.json');
  writeFileSync(absGraphPath, JSON.stringify(graphDoc));
  symlinkSync(outsideFile, join(repoDir, '.pdd', 'escape.json'));

  const files = createArchGraphHostFiles();
  const realAbsGraphPath = files.realpath(absGraphPath);

  // Relative path from repo root
  const fromRoot = loadArchGraph({ cwd: repoDir, root: repoDir, archGraphPath: '.pdd/arch-graph.json' }, { archGraphFiles: files });
  assertStrictArchGraphV1(fromRoot);
  assert.equal(fromRoot.nodes.length, 1);

  // Absolute path inside repo when cwd is a nested subdirectory
  const fromSub = loadArchGraph({ cwd: subDir, root: repoDir, archGraphPath: realAbsGraphPath }, { archGraphFiles: files });
  assertStrictArchGraphV1(fromSub);
  assert.equal(fromSub.nodes.length, 1);

  // Full withGraphHost + requestedArchGraph from nested subdirectory (matching bridge/runner runtime call)
  const viaHost = withGraphHost(
    { cwd: subDir, archGraphPath: realAbsGraphPath },
    { archGraphFiles: files },
    () => requestedArchGraph(subDir, realAbsGraphPath, { archGraphFiles: files }, {}),
  );
  assertStrictArchGraphV1(viaHost);
  assert.equal(viaHost.nodes.length, 1);

  // Rejects escaping symlink and .. traversal
  assert.throws(() => loadArchGraph({ cwd: repoDir, root: repoDir, archGraphPath: '.pdd/escape.json' }, { archGraphFiles: files }));
  assert.throws(() => loadArchGraph({ cwd: subDir, root: repoDir, archGraphPath: '../../.pdd/arch-graph.json' }, { archGraphFiles: files }));
});

test('parseProductWorldWriters parses contracts/world.md tables and ignores fences or ambiguity', () => {
  const worldMd = [
    '# Shared world',
    '',
    '```markdown',
    '| Key | Writer |',
    '|---|---|',
    '| `ignored` | `prompts/ignored.prompt.md` |',
    '```',
    '',
    '| key | Description | WRITER |',
    '|:---|:---|:---|',
    '| `orders` | Active \\| pending | `prompts/orders.prompt.md` |',
    '| `empty` | None | - |',
    '| sessions | Active sessions | cli |',
  ].join('\n');
  const expected = [
    { key: 'orders', writer: 'prompts/orders.prompt.md', line: 11 },
    { key: 'sessions', writer: 'cli', line: 13 },
  ];
  assert.deepEqual(parseProductWorldWriters({ worldText: worldMd }), expected);
  assert.deepEqual(parseProductWorldWriters(worldMd), expected);
  assert.deepEqual(buildHostPorts({ env: {} }).parseProductWorldWriters({ worldText: worldMd }), expected);

  // Ambiguous (two matching tables) or missing returns [].
  const twoTables = '| Key | Writer |\n|---|---|\n| a | p1 |\n\n| Key | Writer |\n|---|---|\n| b | p2 |\n';
  assert.deepEqual(parseProductWorldWriters({ worldText: twoTables }), []);
  assert.deepEqual(parseProductWorldWriters({ worldText: '| Name | Value |\n|---|---|\n| x | 1 |\n' }), []);
  assert.deepEqual(parseProductWorldWriters({ worldText: '' }), []);
  // ASCII case-insensitive only (Kelvin sign U+212A must not match ASCII 'K').
  assert.deepEqual(parseProductWorldWriters({ worldText: '| \u212Aey | Writer |\n|---|---|\n| a | p1 |\n' }), []);

  // Matches this repository's real contracts/world.md.
  const repoWorld = readFileSync(join(dirname(fileURLToPath(import.meta.url)), '..', 'contracts', 'world.md'), 'utf8');
  const repoWriters = parseProductWorldWriters({ worldText: repoWorld });
  assert.ok(repoWriters.length >= 10, `expected >= 10 world writers, got ${repoWriters.length}`);
  assert.ok(repoWriters.some(w => w.key === 'runtime_bindings' && w.writer === 'prompts/cli/runtime-seam.prompt.md'));
});
