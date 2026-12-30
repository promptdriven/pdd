import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { createServer } from 'node:http';
import { chmodSync, closeSync, constants, existsSync, fstatSync, mkdirSync, mkdtempSync, openSync, readFileSync, readSync, realpathSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { Readable } from 'node:stream';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  RUNTIME_CLIENT_DEFAULT_SPEC,
  buildHostPorts,
  buildTarArchive,
  compareSemver,
  createArchGraphHostFiles,
  createMcpSnapshotReloader,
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
  runtimeSupportsSingleRequest,
  singleRequestUnsupportedMessage,
  stripExcludedPromptSvgsFromCapture,
  wrapLineFilteredStream,
} from '../runtime-jit/runtime-runner.mjs';
import { createClientJitHost } from '../runtime-jit/bridge.mjs';
import {
  buildShellCommandObservation,
  extractExecutedOwners,
  readPreShimCallState,
  reportCompletedShellCommand,
  runShim,
} from '../runtime-jit/try-doors.mjs';
import { captureRepository, dependencyLinks } from '../runtime-jit/operations.mjs';

function makeTmp(t) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-runtime-runner-')));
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

test('live-local host routes resolveExecutable and execute through SandboxExecBridge UDS with token auth', async t => {
  const { createServer } = await import('node:net');
  const tmp = makeTmp(t);
  const sockPath = join(tmp, 'exec.sock');
  const token = 'a'.repeat(64);
  const seen = [];
  const server = createServer(conn => {
    let buf = '';
    conn.on('data', chunk => {
      buf += chunk.toString('utf8');
      if (!buf.includes('\n')) return;
      const req = JSON.parse(buf.split('\n', 1)[0]);
      seen.push(req);
      if (req.token !== token) {
        conn.end(JSON.stringify({ ok: false, error: 'unauthorized' }) + '\n');
        return;
      }
      if (req.action === 'resolve') {
        conn.end(JSON.stringify({ ok: true, path: '/pdd-tools/' + req.executable }) + '\n');
      } else if (req.action === 'execute') {
        conn.end(JSON.stringify({
          ok: true,
          stdout: 'sandbox-main\n',
          stderr: '',
          exit_code: 0,
          timed_out: false,
          stdout_truncated: false,
          stderr_truncated: false,
        }) + '\n');
      }
    });
  });
  await new Promise(resolve => server.listen(sockPath, resolve));
  t.after(() => server.close());

  const { liveLocal } = buildHostPorts({
    liveLocal: true,
    terminalOutput: false,
    env: {
      PATH: '/usr/bin:/bin',
      PDD_LIVE_LOCAL_SANDBOX_SOCK: sockPath,
      PDD_LIVE_LOCAL_SANDBOX_TOKEN: token,
      SAFE_FLAG: 'hello',
    },
  });

  const resolved = await liveLocal.resolveExecutable({ executable: 'git' });
  assert.equal(resolved, '/pdd-tools/git');

  const envMap = liveLocal.environment({ names: ['SAFE_FLAG', 'GH_TOKEN', 'PDD_LIVE_LOCAL_SANDBOX_TOKEN'] });
  assert.deepEqual({ ...envMap }, {});

  const redacted = liveLocal.redact({ text: 'ok output' });
  assert.deepEqual(redacted, { text: 'ok output' });

  const outcome = await liveLocal.execute({
    request: {
      resource: 'git',
      operation: 'branch',
      argv: ['git', 'rev-parse', '--abbrev-ref', 'HEAD'],
      cwd: '.',
      stdin: '',
      timeout_ms: 5000,
      stdout_limit_bytes: 1024,
      stderr_limit_bytes: 1024,
    },
    resolvedExecutable: resolved,
    environment: envMap,
    root: tmp,
  });
  assert.deepEqual(outcome, {
    stdout: 'sandbox-main\n',
    stderr: '',
    exit_code: 0,
    timed_out: false,
    stdout_truncated: false,
    stderr_truncated: false,
  });
  assert.equal(seen.length, 2);
  assert.equal(seen[0].action, 'resolve');
  assert.equal(seen[1].action, 'execute');
  assert.equal(seen[1].resource, 'git');
  assert.equal(seen[1].operation, 'branch');

  // Missing PDD_LIVE_LOCAL_SANDBOX_SOCK must fail closed (never execute on host).
  const unbridged = buildHostPorts({
    liveLocal: true,
    terminalOutput: false,
    env: { PATH: '/usr/bin:/bin' },
  }).liveLocal;
  await assert.rejects(
    () => unbridged.execute({ request: { argv: ['git', '--version'] } }),
    /sandbox bridge is required/i,
  );

  // Sleep must abort promptly on AbortSignal.
  const ac = new AbortController();
  const sleepPromise = liveLocal.sleep(60_000, ac.signal);
  ac.abort();
  await assert.rejects(sleepPromise, { name: 'AbortError' });

  // Bridge socket without valid token fails closed (never falls back to host execution).
  const badHost = buildHostPorts({
    liveLocal: true,
    terminalOutput: false,
    env: {
      PDD_LIVE_LOCAL_SANDBOX_SOCK: sockPath,
      PDD_LIVE_LOCAL_SANDBOX_TOKEN: 'wrong-token',
    },
  }).liveLocal;
  assert.equal(await badHost.resolveExecutable({ executable: 'git' }), null);
  await assert.rejects(
    badHost.execute({
      request: { argv: ['git', 'status'], cwd: '.', stdin: '', timeout_ms: 1000, stdout_limit_bytes: 1024, stderr_limit_bytes: 1024 },
      resolvedExecutable: '/pdd-tools/git',
      environment: {},
      root: tmp,
    }),
  );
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

test('runtime-runner checks runCheck.supportsSingleRequest === true fail-closed before dispatch', async t => {
  const capable = async () => 0;
  Object.defineProperty(capable, 'supportsSingleRequest', { value: true });
  const explicitFalse = async () => 0;
  Object.defineProperty(explicitFalse, 'supportsSingleRequest', { value: false });
  const truthyString = async () => 0;
  Object.defineProperty(truthyString, 'supportsSingleRequest', { value: 'true' });

  assert.equal(runtimeSupportsSingleRequest({ runCheck: capable }), true);
  assert.equal(runtimeSupportsSingleRequest({ runCheck: async () => 0 }), false);
  assert.equal(runtimeSupportsSingleRequest({ runCheck: explicitFalse }), false);
  assert.equal(runtimeSupportsSingleRequest({ runCheck: truthyString }), false);
  assert.equal(runtimeSupportsSingleRequest({}), false);
  assert.match(singleRequestUnsupportedMessage('2.4.1'), /2\.4\.1.*--single-request.*supportsSingleRequest.*pdd update/);

  const work = makeTmp(t);
  const legacyDir = join(work, 'legacy-client');
  const legacyMarker = join(work, 'legacy-called.txt');
  writeFakeClient(legacyDir, '2.4.1');
  writeFileSync(
    join(legacyDir, 'src', 'runtime', 'index.mjs'),
    `import { writeFileSync } from 'node:fs';
export async function runCheck() {
  writeFileSync(${JSON.stringify(legacyMarker)}, 'dispatched');
  return 0;
}
`,
  );

  const legacyRes = await runRunnerSubprocess('check', {
    clientDir: legacyDir,
    payload: { cwd: work, words: ['tests/a.json'], options: { '--single-request': true } },
  });
  assert.equal(legacyRes.code, 5, legacyRes.stderr);
  assert.equal(legacyRes.stdout, '');
  assert.match(legacyRes.stderr, /--single-request/);
  assert.match(legacyRes.stderr, /supportsSingleRequest === true/);
  assert.equal(existsSync(legacyMarker), false, 'legacy client must never be dispatched');

  const capableDir = join(work, 'capable-client');
  const capturePath = join(work, 'capable-capture.json');
  writeFakeClient(capableDir, '2.6.0');
  writeFileSync(
    join(capableDir, 'src', 'runtime', 'index.mjs'),
    `import { writeFileSync } from 'node:fs';
export async function runCheck(input) {
  writeFileSync(${JSON.stringify(capturePath)}, JSON.stringify(input.options));
  return 0;
}
Object.defineProperty(runCheck, 'supportsSingleRequest', { value: true });
`,
  );

  const capableRes = await runRunnerSubprocess('check', {
    clientDir: capableDir,
    payload: { cwd: work, words: ['tests/a.json'], options: { '--single-request': true, '--cache-clear': true } },
  });
  assert.equal(capableRes.code, 0, capableRes.stderr);
  assert.deepEqual(JSON.parse(readFileSync(capturePath, 'utf8')), {
    '--single-request': true,
    '--cache-clear': true,
  });
});

test('runtime-runner + injected fake client offline single-request protocol suite (#4277)', async t => {
  const work = makeTmp(t);
  const clientDir = join(work, 'injected-client');
  writeFakeClient(clientDir, '2.6.0');
  writeFileSync(
    join(clientDir, 'src', 'runtime', 'index.mjs'),
    `import crypto from 'node:crypto';
export async function runCheck(input, ports) {
  const opts = input.options ?? {};
  const singleRequest = opts['--single-request'] === true;
  const words = Array.isArray(input.words) ? input.words : [];
  if (singleRequest && words.length > 1) {
    ports.stderr.write('--single-request requires one scenario. Select one test path, for example pdd test tests/example.json --single-request.\\n');
    return 2;
  }
  const stepCount = 2;
  for (const flag of ['--max-calls', '--max-total-calls']) {
    if (typeof opts[flag] === 'number' && opts[flag] < stepCount) {
      const msg = \`Check requires at least \${stepCount} AI calls for its selected steps, but has \${flag} \${opts[flag]}. No Check was sent.\`;
      const row = { test: words[0] ?? 'tests/calc.json', state: 'not run', unsent: true, calls: 0, reason: { code: 'minimum-call-budget', message: msg } };
      if (opts['--json']) ports.stdout.write(JSON.stringify({ exit_code: 5, rows: [row], warnings: [] }) + '\\n');
      return 5;
    }
  }
  const origin = (ports.env?.PDD_RUNTIME_URL ?? 'http://127.0.0.1:9').replace(/\\/$/, '');
  const fetchFn = ports.fetch ?? globalThis.fetch;
  for (let attempt = 1; attempt <= 2; attempt += 1) {
    const requestId = crypto.randomUUID();
    const res = await fetchFn(\`\${origin}/v1/check\`, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({
        requestId,
        test: words[0] ?? 'tests/calc.json',
        single_request: singleRequest,
        no_restart_replacement: opts['--no-restart-replacement'] === true,
        cache_clear: opts['--cache-clear'] === true,
        max_calls: opts['--max-calls'] ?? null,
        max_total_calls: opts['--max-total-calls'] ?? null,
      }),
    });
    const doc = await res.json();
    const isCapacity = doc.state === 'refused' && Array.isArray(doc.result?.refusals) && doc.result.refusals.some(r => r.code === 'server-full');
    const isZeroWork = isCapacity && doc.dispatch === 'not_started' && doc.job_created === false
      && doc.accounting_complete === true && doc.usage?.accounting_complete === true
      && doc.usage?.calls === 0 && doc.usage?.provider_calls === 0;
    if (isCapacity) {
      if (isZeroWork) {
        if (singleRequest) {
          ports.stdout.write(JSON.stringify({ exit_code: 4, rows: [{ test: words[0], state: 'refused', calls: 0, accounting_complete: true, request_id: requestId }], warnings: [] }) + '\\n');
          return 4;
        }
        continue;
      }
      ports.stdout.write(JSON.stringify({ exit_code: 3, rows: [{ test: words[0], state: 'partial', calls: 'unknown', accounting_complete: false, why: 'The Check capacity response does not prove complete zero-work accounting. Usage is unknown.', request_id: requestId }], warnings: [] }) + '\\n');
      return 3;
    }
    ports.stdout.write(JSON.stringify({ exit_code: 0, rows: [{ test: words[0], state: 'passed', calls: doc.usage?.calls ?? 0, accounting_complete: true, request_id: requestId }], warnings: [] }) + '\\n');
    return 0;
  }
  return 4;
}
Object.defineProperty(runCheck, 'supportsSingleRequest', { value: true });
`,
  );

  let mode = 'pass';
  const posts = [];
  const server = createServer((req, res) => {
    const chunks = [];
    req.on('data', d => chunks.push(d));
    req.on('end', () => {
      const reqJson = JSON.parse(Buffer.concat(chunks).toString('utf8'));
      posts.push(reqJson);
      const attempt = posts.length;
      const rid = reqJson.requestId;
      let body;
      if (mode === 'zero-work' && attempt === 1) body = zeroWorkCapacityRefusalReply(rid);
      else if (mode === 'conflicting' && attempt === 1) body = conflictingUsageCapacityRefusalReply(rid);
      else body = { id: rid, requestId: rid, command: 'check', state: 'passed', usage: { calls: 3, accounting_complete: true } };
      res.writeHead(200, { 'content-type': 'application/json' });
      res.end(JSON.stringify(body));
    });
  });
  await new Promise(resolvePromise => server.listen(0, '127.0.0.1', resolvePromise));
  t.after(() => new Promise(resolvePromise => server.close(resolvePromise)));
  const origin = `http://127.0.0.1:${server.address().port}`;
  const runFake = (words, options) => runRunnerSubprocess('check', {
    clientDir,
    env: { PDD_RUNTIME_URL: origin, PDD_RUNTIME_CLIENT_NO_BG_REFRESH: '1', PDD_RUNTIME_CLIENT_NO_INSTALL: '1' },
    payload: { cwd: work, words, options },
  });

  // 1. Complete zero-work capacity refusal -> 1 POST, exit 4, calls=0.
  mode = 'zero-work';
  posts.length = 0;
  const r1 = await runFake(['tests/calc.json'], { '--single-request': true, '--cache-clear': true, '--json': true });
  assert.equal(r1.code, 4, r1.stderr);
  assert.equal(posts.length, 1);
  assert.equal(JSON.parse(r1.stdout).rows[0].calls, 0);
  assert.equal(JSON.parse(r1.stdout).rows[0].state, 'refused');

  // 2. Missing/conflicting usage -> 1 POST, exit 3, calls='unknown'.
  mode = 'conflicting';
  posts.length = 0;
  const r2 = await runFake(['tests/calc.json'], { '--single-request': true, '--cache-clear': true, '--json': true });
  assert.equal(r2.code, 3, r2.stderr);
  assert.equal(posts.length, 1);
  const r2Json = JSON.parse(r2.stdout);
  assert.equal(r2Json.rows[0].calls, 'unknown');
  assert.equal(r2Json.rows[0].accounting_complete, false);
  assert.equal(r2Json.rows[0].state, 'partial');

  // 3. Single success -> 1 POST, exit 0, calls=3, caps forwarded.
  mode = 'pass';
  posts.length = 0;
  const r3 = await runFake(['tests/calc.json'], { '--single-request': true, '--cache-clear': true, '--max-calls': 7, '--max-total-calls': 9, '--json': true });
  assert.equal(r3.code, 0, r3.stderr);
  assert.equal(posts.length, 1);
  assert.equal(posts[0].max_calls, 7);
  assert.equal(posts[0].max_total_calls, 9);
  assert.equal(JSON.parse(r3.stdout).rows[0].calls, 3);

  // 4. Request and batch caps enforced below step floor -> exit 5, 0 POSTs, unsent not run with minimum-call-budget.
  for (const flag of ['--max-calls', '--max-total-calls']) {
    posts.length = 0;
    const rc = await runFake(['tests/calc.json'], { '--single-request': true, '--cache-clear': true, [flag]: 1, '--json': true });
    assert.equal(rc.code, 5, rc.stderr);
    assert.equal(posts.length, 0);
    const capJson = JSON.parse(rc.stdout);
    assert.equal(capJson.rows[0].state, 'not run');
    assert.equal(capJson.rows[0].unsent, true);
    assert.equal(capJson.rows[0].reason?.code, 'minimum-call-budget');
    assert.match(capJson.rows[0].reason?.message ?? '', new RegExp(`${flag}\\s+1`));
  }

  // 5. Multi-scenario rejected under --single-request -> exit 2, 0 POSTs.
  posts.length = 0;
  const rm = await runFake(['tests/calc.json', 'tests/beta.json'], { '--single-request': true, '--cache-clear': true });
  assert.equal(rm.code, 2, rm.stderr);
  assert.match(rm.stderr, /--single-request requires one scenario/);
  assert.equal(posts.length, 0);

  // 6 & 7. Ordinary mode AND --no-restart-replacement both perform 2-POST recovery with 2 distinct request IDs.
  for (const [label, extra] of [['ordinary', {}], ['no-restart-replacement', { '--no-restart-replacement': true }]]) {
    mode = 'zero-work';
    posts.length = 0;
    const rr = await runFake(['tests/calc.json'], { '--cache-clear': true, '--json': true, ...extra });
    assert.equal(rr.code, 0, `${label}: ${rr.stderr}`);
    assert.equal(posts.length, 2, `${label} must perform 2-POST recovery`);
    assert.notEqual(posts[0].requestId, posts[1].requestId);
    assert.equal(JSON.parse(rr.stdout).rows[0].calls, 3);
  }
});

async function resolveSingleRequestClientDir() {
  const repoRoot = join(dirname(fileURLToPath(import.meta.url)), '..');
  const explicitDir = process.env.PDD_RUNTIME_CLIENT_PATH?.trim()
    || process.env.PDD_RUNTIME_CLIENT_DIR?.trim()
    || '';
  const localDir = join(repoRoot, 'node_modules', '@promptdriven', 'runtime-client');
  const localVersion = readPackageVersion(localDir);
  const managedDir = process.env.HOME
    ? join(process.env.HOME, '.pdd', 'runtime-client', 'current', 'node_modules', '@promptdriven', 'runtime-client')
    : '';
  const candidates = explicitDir
    ? [explicitDir]
    : [localDir, ...(managedDir ? [managedDir] : [])];
  for (const dir of candidates) {
    const entry = join(dir, 'src', 'runtime', 'index.mjs');
    if (!existsSync(entry)) continue;
    try {
      const mod = await import(pathToFileURL(entry).href);
      if (runtimeSupportsSingleRequest(mod)) {
        return {
          found: true,
          dir,
          version: readPackageVersion(dir),
          localVersion,
          explicitDir,
        };
      }
    } catch {
      // Inspect next candidate only when no explicit override was set.
    }
  }
  const detectedVersion = (explicitDir ? readPackageVersion(explicitDir) : null)
    ?? localVersion
    ?? (managedDir ? readPackageVersion(managedDir) : null);
  return {
    found: false,
    dir: null,
    version: detectedVersion,
    localVersion,
    explicitDir,
  };
}

function parseMultipartRequestAndFiles(bodyBuf) {
  const firstEol = bodyBuf.indexOf('\r\n');
  if (firstEol < 0) {
    try {
      return { request: JSON.parse(bodyBuf.toString('utf8')), tarFiles: [] };
    } catch {
      return { request: null, tarFiles: [] };
    }
  }
  const boundary = bodyBuf.subarray(0, firstEol).toString('utf8');
  let request = null;
  let tarBuf = null;
  const parts = [];
  let cursor = 0;
  const marker = Buffer.from(boundary, 'utf8');
  while (cursor < bodyBuf.length) {
    const idx = bodyBuf.indexOf(marker, cursor);
    if (idx < 0) break;
    const after = idx + marker.length;
    if (bodyBuf[after] === 0x2d && bodyBuf[after + 1] === 0x2d) break;
    const start = after + 2;
    const next = bodyBuf.indexOf(marker, start);
    if (next < 0) break;
    parts.push(bodyBuf.subarray(start, next - 2));
    cursor = next;
  }
  for (const part of parts) {
    const hdrEnd = part.indexOf('\r\n\r\n');
    if (hdrEnd < 0) continue;
    const header = part.subarray(0, hdrEnd).toString('utf8');
    const content = part.subarray(hdrEnd + 4);
    if (header.includes('name="request"')) {
      request = JSON.parse(content.toString('utf8'));
    } else if (header.includes('name="source"')) {
      tarBuf = content;
    }
  }
  const tarFiles = [];
  if (tarBuf) {
    let off = 0;
    while (off + 512 <= tarBuf.length) {
      const hdr = tarBuf.subarray(off, off + 512);
      if (hdr.every(b => b === 0)) break;
      const nameRaw = hdr.subarray(0, 100).toString('utf8').replace(/\0.*$/, '');
      const prefixRaw = hdr.subarray(345, 500).toString('utf8').replace(/\0.*$/, '');
      const fullPath = prefixRaw ? `${prefixRaw}/${nameRaw}` : nameRaw;
      const sizeStr = hdr.subarray(124, 136).toString('utf8').replace(/\0.*$/, '').trim();
      const size = Number.parseInt(sizeStr, 8) || 0;
      const typeflag = hdr[156];
      off += 512;
      if (off + size > tarBuf.length) break;
      if ((typeflag === 0x30 || typeflag === 0) && fullPath && !fullPath.endsWith('/')) {
        tarFiles.push({ path: fullPath, bytes: tarBuf.subarray(off, off + size) });
      }
      off += Math.ceil(size / 512) * 512;
    }
  }
  return { request, tarFiles };
}

function buildPassingLintReply(rid, tarFiles) {
  const engineSha = 'eae2202a68d00ab762fcbbf1eba0d8607a132a15';
  const filesJson = tarFiles.map(f => ({ path: f.path, sha256: createHash('sha256').update(f.bytes).digest('hex') }));
  const prompts = [];
  const caps = [];
  const tests = [];
  for (const f of tarFiles) {
    if (f.path.endsWith('.prompt.md')) {
      prompts.push({ path: f.path, state: 'approved', admission_state: 'approved', interface: { calls: [] } });
    } else if (f.path.endsWith('.json')) {
      let doc = null;
      try { doc = JSON.parse(f.bytes.toString('utf8')); } catch { doc = null; }
      if (doc?.schema_version === 'prompt-runtime.program-scenario.v1') {
        const operations = (doc.steps ?? []).map((step, i) => ({
          selection: {
            step_id: step.step_id || `s${i + 1}`,
            node_id: step.operation || 'run',
            prompt_path: step.entry_path || 'prompts/app.prompt.md',
            operation: step.operation || 'run',
          },
          feature: 'ordinary',
          binding_kind: 'none',
          resource_mode: 'simulated',
          evaluator_mode: 'default',
          execution_mode: 'ordinary',
          verdict: 'supported',
          reason_code: 'supported',
        }));
        const report = {
          schema_version: 'prompt-runtime.program-capabilities.v1',
          capability_version: `program-capabilities.v1@${engineSha}`,
          engine_build: engineSha,
          complete: true,
          verdict: 'supported',
          source: {
            scenario_sha256: createHash('sha256').update(f.bytes).digest('hex'),
            closure_sha256: 'c'.repeat(64),
            files: filesJson,
          },
          operations,
          edges: [],
          diagnostics: [],
          provider_calls: 0,
          resource_calls: 0,
        };
        caps.push({ path: f.path, report });
        tests.push({ path: f.path, verdict: 'passed', capabilities: report });
      }
    }
  }
  return {
    id: rid,
    requestId: rid,
    command: 'lint',
    state: 'passed',
    engine_sha: engineSha,
    result: {
      exitCode: 0,
      ok: true,
      refusals: [],
      problems: [],
      problems_complete: true,
      capabilities_complete: true,
      capabilities: caps,
      report: {
        verdict: 'passed',
        lint: { complete: true, tests },
        program: { prompts, refused_prompts: [] },
      },
    },
    usage: { calls: 0, accounting_complete: true },
  };
}

function passingCheckReply(rid, tarFiles, calls = 3) {
  const scenario = tarFiles
    .filter(f => f.path.endsWith('.json'))
    .map(f => { try { return JSON.parse(f.bytes.toString('utf8')); } catch { return null; } })
    .find(doc => doc?.schema_version === 'prompt-runtime.program-scenario.v1');
  const checks = [];
  const steps = [];
  for (const step of scenario?.steps ?? []) {
    const stepChecks = (step.checks ?? []).map(c => ({
      step_id: step.step_id,
      criterion_id: c.criterion_id,
      target: c.target,
      path: c.path,
      op: c.op,
      expected: c.value,
      actual: c.value,
      passed: true,
    }));
    checks.push(...stepChecks);
    steps.push({ step_id: step.step_id, verdict: 'passed', checks: stepChecks });
  }
  return {
    id: rid,
    requestId: rid,
    command: 'check',
    state: 'passed',
    result: {
      passed: true,
      checks,
      failed_checks: [],
      report: { samples: [{ sample: 1, steps }] },
    },
    usage: { calls, accounting_complete: true },
  };
}

function zeroWorkCapacityRefusalReply(rid) {
  const refusal = {
    code: 'server-full',
    message: 'The interpreter is at capacity.',
    details: { retryable: true, retry_after: 1 },
  };
  return {
    id: rid,
    requestId: rid,
    command: 'check',
    state: 'refused',
    dispatch: 'not_started',
    job_created: false,
    accounting_complete: true,
    result: {
      passed: false,
      refusals: [refusal],
      report: { provider_calls: 0, refusal },
    },
    usage: {
      calls: 0,
      known_calls: 0,
      unknown_calls: 0,
      provider_calls: 0,
      accounting_complete: true,
    },
  };
}

function conflictingUsageCapacityRefusalReply(rid) {
  const refusal = {
    code: 'server-full',
    message: 'The interpreter is at capacity.',
    details: { retryable: true, retry_after: 1 },
  };
  return {
    id: rid,
    requestId: rid,
    command: 'check',
    state: 'refused',
    dispatch: 'not_started',
    job_created: false,
    accounting_complete: false,
    result: {
      passed: false,
      refusals: [refusal],
      report: { refusal },
    },
    usage: {
      calls: 0,
      unknown_calls: 1,
      accounting_complete: false,
    },
  };
}

async function packagedCheckFixture(t, repoRoot, nativeBin, realClientDir) {
  const launcher = join(repoRoot, 'bin', 'pdd.mjs');
  const runner = join(repoRoot, 'runtime-jit', 'runtime-runner.mjs');
  const work = makeTmp(t);
  const repo = join(work, 'repo');
  const home = join(work, 'home');
  const stateDir = join(work, 'state');
  const fakeBin = join(work, 'bin');
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'user_stories'), { recursive: true });
  mkdirSync(join(repo, 'tests'), { recursive: true });
  mkdirSync(home, { recursive: true });
  mkdirSync(fakeBin, { recursive: true });
  const fakeGh = join(fakeBin, 'gh');
  writeFileSync(
    fakeGh,
    '#!/bin/sh\nif [ "$1" = auth ] && [ "$2" = token ]; then echo ghp_fake_token_123456; exit 0; fi\nif [ "$1" = api ]; then echo \'{"login":"octo","id":4242}\'; exit 0; fi\nexit 0\n',
  );
  chmodSync(fakeGh, 0o755);
  const isolatedPath = `${fakeBin}:${process.env.PATH ?? ''}`;

  writeFileSync(
    join(repo, 'prompts', 'calc.prompt.md'),
    '# Calculator\n\nAdds and multiplies numbers.\n\n## Rules\n\n### `add`\nReturn `a + b`.\n\n### `mul`\nReturn `a * b`.\n',
  );
  writeFileSync(
    join(repo, 'user_stories', 'calc.md'),
    '# Calculator\n\n## Acceptance criteria\n\n1. **add-ok** Adding 2 and 3 returns 5.\n2. **mul-ok** Multiplying 2 and 3 returns 6.\n',
  );
  writeFileSync(
    join(repo, 'tests', 'calc.json'),
    JSON.stringify({
      entry_path: 'prompts/calc.prompt.md',
      steps: [
        { id: 's1', op: 'add', input: { a: 2, b: 3 }, checks: { 'add-ok': [['result', '/value', '=', 5]] } },
        { id: 's2', op: 'mul', input: { a: 2, b: 3 }, checks: { 'mul-ok': [['result', '/value', '=', 6]] } },
      ],
    }, null, 2),
  );
  writeFileSync(
    join(repo, 'user_stories', 'beta.md'),
    '# Beta\n\n## Acceptance criteria\n\n1. **beta-ok** Adding 1 and 1 returns 2.\n',
  );
  writeFileSync(
    join(repo, 'tests', 'beta.json'),
    JSON.stringify({
      entry_path: 'prompts/calc.prompt.md',
      steps: [
        { id: 'b1', op: 'add', input: { a: 1, b: 1 }, checks: { 'beta-ok': [['result', '/value', '=', 2]] } },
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
  git(['add', '-A']);
  git(['commit', '-q', '-m', 'init']);

  let checkHandler = ({ rid, tarFiles }) => ({ body: passingCheckReply(rid, tarFiles) });
  const checkPosts = [];
  const server = createServer((req, res) => {
    const chunks = [];
    req.on('data', chunk => chunks.push(chunk));
    req.on('end', () => {
      const bodyBuf = Buffer.concat(chunks);
      if (req.method === 'GET' && req.url === '/v1/capacity') {
        res.writeHead(200, { 'content-type': 'application/json' });
        res.end(JSON.stringify({ ok: true, features: [] }));
        return;
      }
      if (req.method === 'POST' && req.url === '/v1/lint') {
        const { request, tarFiles } = parseMultipartRequestAndFiles(bodyBuf);
        const rid = request?.requestId ?? '11111111-1111-4111-8111-111111111111';
        res.writeHead(200, { 'content-type': 'application/json' });
        res.end(JSON.stringify(buildPassingLintReply(rid, tarFiles)));
        return;
      }
      if (req.method === 'POST' && req.url === '/v1/check') {
        const { request, tarFiles } = parseMultipartRequestAndFiles(bodyBuf);
        const rid = request?.requestId ?? '22222222-2222-4222-8222-222222222222';
        const attempt = checkPosts.length + 1;
        checkPosts.push({ attempt, rid, request });
        const scenarioFiles = tarFiles.filter(file => file.path === request?.scenario);
        const reply = checkHandler({ attempt, rid, request, tarFiles: scenarioFiles.length ? scenarioFiles : tarFiles });
        res.writeHead(reply.status ?? 200, { 'content-type': 'application/json', ...(reply.headers ?? {}) });
        res.end(JSON.stringify(reply.body));
        return;
      }
      res.writeHead(404, { 'content-type': 'application/json' });
      res.end(JSON.stringify({ error: 'not-found' }));
    });
  });
  await new Promise(resolvePromise => server.listen(0, '127.0.0.1', resolvePromise));
  t.after(() => new Promise(resolvePromise => server.close(resolvePromise)));
  const origin = `http://127.0.0.1:${server.address().port}`;

  const runPackaged = (args, runStateDir, { selectedRunner = runner, runtimeOrigin = origin } = {}) => new Promise((resolvePromise, rejectPromise) => {
    const child = spawn(process.execPath, [launcher, ...args], {
      cwd: repo,
      env: {
        PATH: isolatedPath,
        HOME: home,
        XDG_CONFIG_HOME: join(home, 'config'),
        PDD_STATE_DIR: runStateDir,
        PDD_NATIVE_BIN: nativeBin,
        PDD_RUNTIME_RUNNER_PATH: selectedRunner,
        PDD_RUNTIME_CLIENT_PATH: realClientDir,
        PDD_RUNTIME_URL: runtimeOrigin,
        PDD_NO_UPDATE_CHECK: '1',
        PDD_TELEMETRY: '0',
        PDD_NO_OPEN: '1',
        PDD_RUNTIME_CLIENT_NO_BG_REFRESH: '1',
        PDD_RUNTIME_CLIENT_NO_INSTALL: '1',
      },
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    const out = [];
    const err = [];
    child.stdout.on('data', d => out.push(d));
    child.stderr.on('data', d => err.push(d));
    child.on('error', rejectPromise);
    child.on('close', code => resolvePromise({
      code: code ?? -1,
      stdout: Buffer.concat(out).toString('utf8'),
      stderr: Buffer.concat(err).toString('utf8'),
    }));
  });

  return {
    repo, checkPosts, runPackaged, stateDir,
    setCheckHandler(handler) { checkHandler = handler; },
  };
}

test('packaged launcher + Rust pdd + bridge + real single-request client offline acceptance suite (#4277)', { skip: process.platform === 'win32' }, async t => {
  const repoRoot = join(dirname(fileURLToPath(import.meta.url)), '..');
  const resolved = await resolveSingleRequestClientDir();
  const explicitRequirement = Boolean(resolved.explicitDir)
    || process.env.PDD_REQUIRE_SINGLE_REQUEST_CLIENT === '1';
  const requireSingleRequestClient = explicitRequirement
    || (resolved.localVersion !== null && compareSemver(resolved.localVersion, '2.6.0') >= 0);

  const nativeBin = process.env.PDD_NATIVE_BIN
    || [join(repoRoot, 'target', 'debug', 'pdd'), join(repoRoot, 'target', 'release', 'pdd')].find(p => existsSync(p));
  if (!nativeBin) {
    assert.ok(
      !explicitRequirement,
      `Expected built native pdd binary when single-request client verification is required (PDD_NATIVE_BIN=${process.env.PDD_NATIVE_BIN ?? 'unset'}, PDD_REQUIRE_SINGLE_REQUEST_CLIENT=${process.env.PDD_REQUIRE_SINGLE_REQUEST_CLIENT ?? 'unset'}).`,
    );
    t.skip('No built native pdd binary found (build with `cargo build --locked -p pdd-cli --bin pdd`)');
    return;
  }
  if (!resolved.found) {
    assert.ok(
      !requireSingleRequestClient,
      `Expected @promptdriven/runtime-client exporting runCheck.supportsSingleRequest === true (explicitDir=${resolved.explicitDir || 'none'}, localVersion=${resolved.localVersion ?? 'missing'}, PDD_REQUIRE_SINGLE_REQUEST_CLIENT=${process.env.PDD_REQUIRE_SINGLE_REQUEST_CLIENT ?? 'unset'}).`,
    );
    t.skip(`runtime-client ${resolved.version ?? 'uninstalled'} < 2.6.0 (package-lock.json pins 2.4.1; 2.6.0+ ships runCheck.supportsSingleRequest)`);
    return;
  }
  const realClientDir = resolved.dir;

  const { checkPosts, runPackaged, stateDir, setCheckHandler } =
    await packagedCheckFixture(t, repoRoot, nativeBin, realClientDir);

  // 1. Complete zero-work capacity refusal stops at 1 POST (exit 4, calls=0).
  checkPosts.length = 0;
  setCheckHandler(({ attempt, rid, tarFiles }) => (
    attempt === 1
      ? { status: 200, headers: { 'retry-after': '1' }, body: zeroWorkCapacityRefusalReply(rid) }
      : { status: 200, body: passingCheckReply(rid, tarFiles, 3) }
  ));
  const refusalRes = await runPackaged(
    ['test', 'tests/calc.json', '--single-request', '--cache-clear', '--json'],
    join(stateDir, 'case-zero-work'),
  );
  assert.equal(refusalRes.code, 4, `stdout=${refusalRes.stdout}\nstderr=${refusalRes.stderr}`);
  assert.equal(checkPosts.length, 1, 'strict --single-request must stop after 1 POST on complete zero-work refusal');
  const refusalJson = JSON.parse(refusalRes.stdout);
  assert.equal(refusalJson.rows[0].calls, 0, refusalRes.stdout);
  assert.equal(refusalJson.rows[0].state, 'refused', refusalRes.stdout);

  // 2. Missing/conflicting usage stops at 1 POST (exit 3, calls='unknown').
  checkPosts.length = 0;
  setCheckHandler(({ attempt, rid, tarFiles }) => (
    attempt === 1
      ? { status: 200, headers: { 'retry-after': '1' }, body: conflictingUsageCapacityRefusalReply(rid) }
      : { status: 200, body: passingCheckReply(rid, tarFiles, 3) }
  ));
  const uncertainRes = await runPackaged(
    ['test', 'tests/calc.json', '--single-request', '--cache-clear', '--json'],
    join(stateDir, 'case-conflicting-usage'),
  );
  assert.equal(uncertainRes.code, 3, `stdout=${uncertainRes.stdout}\nstderr=${uncertainRes.stderr}`);
  assert.equal(checkPosts.length, 1, 'strict --single-request must stop after 1 POST on conflicting usage');
  const uncertainJson = JSON.parse(uncertainRes.stdout);
  assert.equal(uncertainJson.rows[0].calls, 'unknown', uncertainRes.stdout);
  assert.equal(uncertainJson.rows[0].accounting_complete, false, uncertainRes.stdout);
  assert.equal(uncertainJson.rows[0].state, 'partial', uncertainRes.stdout);
  assert.match(uncertainJson.rows[0].why ?? '', /Usage is unknown/);

  // 3. Single success succeeds (exit 0, calls=3) and forwards --max-calls / --max-total-calls.
  checkPosts.length = 0;
  setCheckHandler(({ rid, tarFiles }) => ({ status: 200, body: passingCheckReply(rid, tarFiles, 3) }));
  const successRes = await runPackaged(
    ['test', 'tests/calc.json', '--single-request', '--cache-clear', '--max-calls', '7', '--max-total-calls', '9', '--json'],
    join(stateDir, 'case-success'),
  );
  assert.equal(successRes.code, 0, `stdout=${successRes.stdout}\nstderr=${successRes.stderr}`);
  assert.equal(checkPosts.length, 1);
  assert.equal(checkPosts[0].request.max_calls, 7);
  const successJson = JSON.parse(successRes.stdout);
  assert.equal(successJson.rows[0].calls, 3, successRes.stdout);
  assert.equal(successJson.rows[0].state, 'passed', successRes.stdout);

  // 4. Both request (--max-calls) and batch (--max-total-calls) caps remain enforced under --single-request.
  //    (2-step tests/calc.json requires at least 2 calls, so cap=1 holds locally with 0 POSTs.)
  for (const [label, flag] of [
    ['max-calls', '--max-calls'],
    ['max-total-calls', '--max-total-calls'],
  ]) {
    checkPosts.length = 0;
    const capRes = await runPackaged(
      ['test', 'tests/calc.json', '--single-request', '--cache-clear', flag, '1', '--json'],
      join(stateDir, `case-cap-${label}`),
    );
    assert.equal(capRes.code, 5, `${label}=1 must hold with exit 5: stdout=${capRes.stdout}\nstderr=${capRes.stderr}`);
    assert.equal(checkPosts.length, 0, `${label}=1 below step floor must submit 0 POSTs`);
    const capJson = JSON.parse(capRes.stdout);
    assert.equal(capJson.rows[0].state, 'not run', capRes.stdout);
    assert.equal(capJson.rows[0].unsent, true, capRes.stdout);
    assert.equal(capJson.rows[0].reason?.code, 'minimum-call-budget', capRes.stdout);
    assert.match(capJson.rows[0].reason?.message ?? '', new RegExp(`${flag}\\s+1`), capRes.stdout);
  }

  // 5. Multi-scenario selections are rejected under --single-request (exit 2, 0 POSTs).
  checkPosts.length = 0;
  const multiRes = await runPackaged(
    ['test', 'tests/calc.json', 'tests/beta.json', '--single-request', '--cache-clear'],
    join(stateDir, 'case-multi'),
  );
  assert.equal(multiRes.code, 2, `stdout=${multiRes.stdout}\nstderr=${multiRes.stderr}`);
  assert.match(multiRes.stderr, /--single-request requires one scenario/);
  assert.equal(checkPosts.length, 0, 'multi-scenario selection must submit 0 POSTs');

  // 6 & 7. Ordinary mode AND --no-restart-replacement preserve proven-zero-work two-ID recovery (2 POSTs -> exit 0).
  const runRecoveryControl = async (label, extraArgs) => {
    const seenIds = [];
    const ctrlServer = createServer((req, res) => {
      const chunks = [];
      req.on('data', c => chunks.push(c));
      req.on('end', () => {
        const buf = Buffer.concat(chunks);
        if (req.method === 'GET' && req.url === '/v1/capacity') {
          res.writeHead(200, { 'content-type': 'application/json' });
          res.end(JSON.stringify({ ok: true, features: [] }));
          return;
        }
        if (req.method === 'POST' && req.url === '/v1/lint') {
          const { request, tarFiles } = parseMultipartRequestAndFiles(buf);
          res.writeHead(200, { 'content-type': 'application/json' });
          res.end(JSON.stringify(buildPassingLintReply(request?.requestId ?? '11111111-1111-4111-8111-111111111111', tarFiles)));
          return;
        }
        if (req.method === 'POST' && req.url === '/v1/check') {
          const { request, tarFiles } = parseMultipartRequestAndFiles(buf);
          const rid = request?.requestId ?? `33333333-3333-4333-8333-33333333333${seenIds.length + 1}`;
          seenIds.push(rid);
          const body = seenIds.length === 1
            ? zeroWorkCapacityRefusalReply(rid)
            : passingCheckReply(rid, tarFiles, 3);
          res.writeHead(200, { 'content-type': 'application/json', ...(seenIds.length === 1 ? { 'retry-after': '1' } : {}) });
          res.end(JSON.stringify(body));
          return;
        }
        res.writeHead(404, { 'content-type': 'application/json' });
        res.end('{}');
      });
    });
    await new Promise(resolvePromise => ctrlServer.listen(0, '127.0.0.1', resolvePromise));
    try {
      const ctrlOrigin = `http://127.0.0.1:${ctrlServer.address().port}`;
      const res = await runPackaged(
        ['test', 'tests/calc.json', '--cache-clear', '--json', ...extraArgs],
        join(stateDir, `case-${label}`),
        { runtimeOrigin: ctrlOrigin },
      );
      assert.equal(res.code, 0, `${label} recovery must pass: stdout=${res.stdout}\nstderr=${res.stderr}`);
      assert.equal(seenIds.length, 2, `${label} must perform 2-POST proven-zero-work recovery (got ${seenIds.length})`);
      assert.notEqual(seenIds[0], seenIds[1], `${label} must use two distinct request IDs`);
      const parsed = JSON.parse(res.stdout);
      assert.equal(parsed.rows[0].calls, 3, res.stdout);
    } finally {
      await new Promise(resolvePromise => ctrlServer.close(resolvePromise));
    }
  };
  await Promise.all([
    runRecoveryControl('ordinary-recovery', []),
    runRecoveryControl('no-restart-replacement-recovery', ['--no-restart-replacement']),
  ]);
});

test('packaged CLI keeps scenario-only and full Story verification distinct', { skip: process.platform === 'win32' }, async t => {
  const repoRoot = join(dirname(fileURLToPath(import.meta.url)), '..');
  const nativeBin = process.env.PDD_NATIVE_BIN
    || join(process.env.CARGO_TARGET_DIR || join(repoRoot, 'target'), 'debug', 'pdd');
  if (!existsSync(nativeBin)) {
    t.skip('No built native pdd binary found');
    return;
  }
  const realClientDir = join(repoRoot, 'node_modules', '@promptdriven', 'runtime-client');
  const { repo, stateDir, checkPosts, runPackaged, setCheckHandler } =
    await packagedCheckFixture(t, repoRoot, nativeBin, realClientDir);
  const passing = ({ rid, tarFiles }) => {
    const body = passingCheckReply(rid, tarFiles);
    body.engine_sha = 'eae2202a68d00ab762fcbbf1eba0d8607a132a15';
    body.usage.requested_model = 'fixture-model';
    body.result.report.criterion_results = [...new Set(body.result.checks.map(check => check.criterion_id))]
      .map(criterion_id => ({ criterion_id, status: 'passed' }));
    return { body };
  };
  setCheckHandler(passing);
  const target = 'tests/calc.json';
  const companion = 'tests/calc.mul.json';
  const scenarioPath = join(repo, target);
  const fullScenario = JSON.parse(readFileSync(scenarioPath, 'utf8'));
  const storyPath = join(repo, 'user_stories', 'calc.md');
  const storySource = readFileSync(storyPath, 'utf8');
  writeFileSync(storyPath, storySource + '3. **another-product** Multiplying 1 and 3 returns 3.\n');
  fullScenario.steps.push({
    id: 's3', op: 'mul', input: { a: 1, b: 3 },
    checks: { 'another-product': [['result', '/value', '=', 3]] },
  });
  writeFileSync(scenarioPath, JSON.stringify({ ...fullScenario, steps: [fullScenario.steps[0]] }));
  writeFileSync(join(repo, companion), JSON.stringify({ ...fullScenario, steps: fullScenario.steps.slice(1) }));
  rmSync(join(repo, 'tests', 'beta.json'));
  rmSync(join(repo, 'user_stories', 'beta.md'));
  const staged = spawnSync('git', ['add', '-A'], { cwd: repo, encoding: 'utf8' });
  assert.equal(staged.status, 0, staged.stderr);
  const committed = spawnSync('git', ['commit', '-qm', 'Split fixture Story'], { cwd: repo, encoding: 'utf8' });
  assert.equal(committed.status, 0, committed.stderr);

  const run = args => runPackaged(args, stateDir);
  const report = async (args, code) => {
    const result = await run([...args, '--json']);
    assert.equal(result.code, code, `${result.stdout}\n${result.stderr}`);
    const doc = JSON.parse(result.stdout);
    assert.equal(doc.exit_code, code);
    return doc;
  };
  const probe = join(dirname(stateDir), 'inspect-payload.mjs');
  writeFileSync(probe, `import { readFileSync } from 'node:fs';
const input = JSON.parse(readFileSync(Number(process.env.PDD_RUNTIME_PAYLOAD_FD), 'utf8'));
console.log(JSON.stringify({words:input.words, cache:input.cache, scope:input.partial_story_tests, options:input.options, paths:Object.keys(input.compiled_scenarios)}));`);
  const probeResult = await runPackaged(['test', target, '--json'], stateDir, { selectedRunner: probe });
  assert.equal(probeResult.code, 0, probeResult.stderr);
  const probePayload = JSON.parse(probeResult.stdout);
  assert.deepEqual(probePayload.scope, [target], probeResult.stdout);
  assert.equal(probePayload.cache, false);
  for (const route of [['test'], ['lint', '--remote']]) {
    const result = await runPackaged([...route, target, '--scenario-only', '--json'], stateDir, { selectedRunner: probe });
    assert.equal(result.code, 0, result.stderr);
    const forwarded = JSON.parse(result.stdout);
    assert.equal(forwarded.options['--scenario-only'], true);
    assert.deepEqual(forwarded.words, [target]);
    assert.equal(forwarded.cache, false);
    if (route[0] === 'lint') {
      assert.equal(forwarded.options['--lint'], true);
      assert.equal(forwarded.options['--remote'], true);
    }
  }
  const cache = join(repo, '.pdd', 'cache', 'test', 'stories.json');
  const record = join(repo, '.pdd', 'records', 'prompts', 'calc.json');
  for (const route of [['test'], ['lint', '--remote']]) {
    const strict = await report([...route, target], 5);
    if (existsSync(cache)) assert.fail(`Cache after strict ${route.join(' ')}: ${readFileSync(cache, 'utf8')}`);
    assert.equal(strict.partial_story, true);
    assert.deepEqual(strict.omitted_criteria, ['mul-ok', 'another-product']);
    assert.match(strict.summary_line, /run the full Story or pass --scenario-only/);
    const extra = route[0] === 'lint' ? ['--details'] : ['--no-jit', '--fresh'];
    const partial = await report([...route, target, '--scenario-only', ...extra], 0);
    assert.equal(partial.scenario_only, true);
    assert.equal(partial.scenario_passed, true);
    assert.equal(partial.story_passed, false);
    assert.deepEqual(partial.omitted_criteria, ['mul-ok', 'another-product']);
    if (existsSync(cache)) assert.fail(`Cache after scenario-only ${route.join(' ')}: ${readFileSync(cache, 'utf8')}`);
    assert.equal(existsSync(record), false);
    const read = await report(['test', '--read', partial.batch], 0);
    assert.equal(read.scenario_only, true);
    assert.equal(read.partial_story, true);
    assert.deepEqual(read.omitted_criteria, ['mul-ok', 'another-product']);
  }

  const human = await run(['test', target, '--scenario-only']);
  assert.equal(human.code, 0, human.stderr);
  assert.match(human.stdout, /Scenario passed \(Story partial; omitted: mul-ok, another-product\)/);

  setCheckHandler(({ rid, tarFiles }) => {
    const body = passingCheckReply(rid, tarFiles);
    body.state = 'failed';
    body.result.passed = false;
    const [first] = body.result.checks;
    first.passed = false;
    first.actual = -1;
    body.result.failed_checks = [first];
    body.result.report.samples[0].steps[0].verdict = 'failed';
    return { body };
  });
  const failed = await report(['test', target, '--scenario-only'], 1);
  assert.equal(failed.scenario_passed, false);
  assert.equal(failed.story_passed, false);
  assert.equal(existsSync(record), false);
  assert.equal(existsSync(cache), false);
  setCheckHandler(passing);

  const flaggedFull = await report(['test', 'calc', '--scenario-only'], 0);
  assert.equal(flaggedFull.story_passed, true);
  assert.equal(flaggedFull.partial_story, false);
  assert.equal(existsSync(record), false);
  assert.equal(existsSync(cache), false);

  const beforeFull = checkPosts.length;
  const full = await report(['test', 'calc'], 0);
  assert.equal(full.stories[0].state, 'passed');
  assert.equal(checkPosts.length, beforeFull + 2);
  assert.equal(existsSync(record), true);
  const cacheContents = readFileSync(cache, 'utf8');
  const recordContents = readFileSync(record, 'utf8');
  const storyCache = JSON.parse(cacheContents).stories['user_stories/calc.md'];
  assert.equal(storyCache.outcome, 'passed');
  assert.deepEqual(storyCache.pass.tests, [target, companion].sort());

  // A second companion still matters when the selected file checks every criterion.
  writeFileSync(scenarioPath, JSON.stringify(fullScenario));
  const omittedSibling = await report(['test', target, '--scenario-only'], 0);
  assert.equal(omittedSibling.partial_story, true);
  assert.deepEqual(omittedSibling.omitted_criteria, []);
  assert.match(omittedSibling.summary_line, /unselected sibling scenarios not run/);
  const companionSource = readFileSync(join(repo, companion), 'utf8');
  rmSync(join(repo, companion));
  const savedSibling = await report(['test', '--read', omittedSibling.batch], 0);
  writeFileSync(join(repo, companion), companionSource);
  assert.equal(savedSibling.partial_story, true);
  assert.deepEqual(savedSibling.omitted_criteria, []);
  const strictSibling = await report(['test', target], 5);
  assert.deepEqual(strictSibling.omitted_criteria, []);

  const freshPartial = await report(['test', target, '--fresh'], 5);
  assert.equal(freshPartial.partial_story, true);
  assert.equal(readFileSync(cache, 'utf8'), cacheContents);
  assert.equal(readFileSync(record, 'utf8'), recordContents);
  const postsBeforeRefusal = checkPosts.length;
  writeFileSync(scenarioPath, '{');
  const refused = await report(['test', target, '--scenario-only'], 4);
  assert.equal(refused.scenario_only, true);
  assert.equal(refused.scenario_passed, false);
  assert.equal(refused.story_passed, false);
  assert.equal(checkPosts.length, postsBeforeRefusal);
  assert.equal(readFileSync(cache, 'utf8'), cacheContents);
  assert.equal(readFileSync(record, 'utf8'), recordContents);
});

test('runtime runner forwards scenario-only mode and guards its outcome and receipt', async t => {
  const work = makeTmp(t);
  const clientDir = join(work, 'client');
  const receipt = join(work, 'receipt.json');
  writeFakeClient(clientDir, '2.6.0');
  writeFileSync(join(clientDir, 'src', 'runtime', 'index.mjs'), `
export async function runCheck(input, ports) {
  const lint = input.options['--lint'] === true;
  const mode = input.words[0];
  const code = mode === 'auth' ? 5 : mode === 'refused' ? 4 : mode === 'coverage' ? 5 : 0;
  const row = {
    test: 'tests/calc.json', state: code ? 'not_run' : 'passed',
    checks: lint ? null : { total: mode === 'empty' ? 0 : 1, passed: mode === 'empty' ? 0 : 1 },
    not_checked: [{ criterion_id: 'mul-ok' }],
    ...(mode === 'auth' ? { note: { code: 'auth_missing' } } : {}),
    ...(mode === 'coverage' ? { note: { code: 'criteria-not-checked' } } : {}),
  };
  ports.exitCodeFor([row], {}, { outcomeOverall: () => row.state });
  ports.stdout.write(JSON.stringify({
    exit_code: code, rows: [row], input_options: input.options, input_cache: input.cache,
  }));
  return code;
}
`);

  for (const lint of [false, true]) {
    const options = {
      '--scenario-only': true, '--json': true,
      ...(lint ? { '--lint': true, '--remote': true } : { '--cache-clear': true }),
    };
    const result = await runRunnerSubprocess('check', {
      clientDir, payload: { cwd: work, words: ['passing'], options, verification_receipt: receipt },
    });
    const report = JSON.parse(result.stdout);
    assert.equal(result.code, 0, result.stderr);
    assert.deepEqual(report.input_options, options);
    assert.equal(report.input_cache, false);
    assert.equal(report.scenario_passed, true);
    assert.equal(report.story_passed, false);
    assert.equal(existsSync(receipt), false);
  }
  for (const [mode, code] of [['empty', 1], ['auth', 5], ['refused', 4], ['coverage', 5]]) {
    const result = await runRunnerSubprocess('check', {
      clientDir,
      payload: { cwd: work, words: [mode], options: { '--scenario-only': true, '--json': true } },
    });
    const report = JSON.parse(result.stdout);
    assert.equal(result.code, code, result.stderr);
    assert.equal(report.exit_code, code);
    assert.equal(report.scenario_passed, false);
    assert.equal(report.story_passed, false);
  }
});

test("runtime-runner forwards authored Story line counts and binds localLintSourcePort across root and nested/work (#4279)", async t => {
  const {
    buildHostPorts,
    countTextLines,
    createAuthoredLineCountPort,
    measurePreOverlayAuthoredLineCounts,
    resolveRuntimeClientLocation,
  } = await import("../runtime-jit/runtime-runner.mjs");

  const located = resolveRuntimeClientLocation(process.env);
  if (!located) { t.skip("managed or bundled @promptdriven/runtime-client not available"); return; }

  // Unit check for createAuthoredLineCountPort precedence & traversal guard
  let diskMap = new Map([["/repo/tests/fallback.json", 1004], ["/repo/tests/app.json", 103]]);
  const port = createAuthoredLineCountPort({
    forwardedCounts: { "tests/app.json": 103, "../escape.json": 5, "tests/bad.json": -1 },
    preOverlayCounts: () => diskMap,
  });
  assert.equal(port.authoredLineCount("tests/app.json", "/repo"), 103);
  assert.equal(port.authoredLineCount("./tests/app.json", "/repo"), 103);
  assert.equal(port.authoredLineCount("tests/fallback.json", "/repo"), 1004);
  assert.equal(port.authoredLineCount("../escape.json", "/repo"), undefined);
  assert.equal(port.authoredLineCount("tests/bad.json", "/repo"), undefined);
  // After MCP snapshot reload, clearing forwarded counts lets refreshed pre-overlay counts take effect.
  diskMap = new Map([["/repo/tests/app.json", 1004]]);
  port.resetForwardedCounts(null);
  assert.equal(port.authoredLineCount("tests/app.json", "/repo"), 1004);

  // Build Fixture A (103 authored / >1,300 compiled lines) and Control B (1,004 authored / >1,300 compiled lines)
  const makeCompact = blankLines => {
    const lines = [
      "{ \"entry_path\": \"prompts/app.prompt.md\",",
      "  \"steps\": [{",
      "    \"id\": \"s1\", \"op\": \"run\", \"input\": {},",
      "    \"checks\": {\"ok\": [",
    ];
    for (let i = 0; i < 96; i += 1) {
      const comma = i === 95 ? "" : ",";
      lines.push(`      ["result", "/a${i}", "=", ${i}], ["result", "/b${i}", "=", ${i}]${comma}`);
    }
    lines.push("    ]}");
    lines.push("  }]");
    for (let i = 0; i < blankLines; i += 1) lines.push("");
    lines.push("}");
    return lines.join("\n") + "\n";
  };
  const compactA = makeCompact(0);
  const controlB = makeCompact(901);
  assert.equal(countTextLines(compactA), 103);
  assert.equal(countTextLines(controlB), 1004);

  const repo = mkdtempSync(join(tmpdir(), "pdd-4279-runner-"));
  t.after(() => rmSync(repo, { recursive: true, force: true }));
  const gitEnv = { ...process.env, GIT_AUTHOR_NAME: "test", GIT_AUTHOR_EMAIL: "t@example.com", GIT_COMMITTER_NAME: "test", GIT_COMMITTER_EMAIL: "t@example.com" };
  assert.equal(spawnSync("git", ["init", "-q"], { cwd: repo, env: gitEnv }).status, 0);
  mkdirSync(join(repo, "prompts"), { recursive: true });
  mkdirSync(join(repo, "user_stories"), { recursive: true });
  mkdirSync(join(repo, "tests"), { recursive: true });
  mkdirSync(join(repo, "nested/work"), { recursive: true });
  writeFileSync(join(repo, "prompts/app.prompt.md"), "# App\n\nReturns fields.\n");
  writeFileSync(join(repo, "user_stories/app.md"), "# App\n\n## Acceptance criteria\n\n1. **ok** Returns fields.\n");

  // Compile equivalent v1 JSON (>1,300 lines) for the overlay
  const v1Checks = [];
  for (let i = 0; i < 96; i += 1) {
    v1Checks.push({ criterion_id: "AC1", target: "result", path: `/a${i}`, op: "equals", value: i });
    v1Checks.push({ criterion_id: "AC1", target: "result", path: `/b${i}`, op: "equals", value: i });
  }
  const compiledV1 = JSON.stringify({
    schema_version: "prompt-runtime.program-scenario.v1",
    story_path: "user_stories/app.md",
    criteria: [{ id: "AC1", text: "**ok** Returns fields." }],
    initial_world: {},
    steps: [{ step_id: "s1", entry_path: "prompts/app.prompt.md", operation: "run", input: {}, checks: v1Checks }],
  }, null, 2) + "\n";
  const compiledLines = countTextLines(compiledV1);
  assert.ok(compiledLines > 1300, `expected >1300 compiled lines, got ${compiledLines}`);

  const testAbs = join(realpathSync(repo), "tests/app.json");
  const runnerPath = fileURLToPath(new URL("../runtime-jit/runtime-runner.mjs", import.meta.url));
  const home = mkdtempSync(join(tmpdir(), "pdd-4279-home-"));
  t.after(() => rmSync(home, { recursive: true, force: true }));

  const runRunnerLocalLint = (cwd, authoredText, authoredLineCounts) => {
    writeFileSync(testAbs, authoredText);
    const payload = {
      cwd,
      words: [],
      options: { "--lint": true, "--local": true, "--json": true },
      compiled_scenarios: { [testAbs]: compiledV1 },
      ...(authoredLineCounts ? { authored_line_counts: authoredLineCounts } : {}),
    };
    const res = spawnSync(process.execPath, [runnerPath, "check"], {
      cwd,
      env: { ...process.env, HOME: home, PDD_STATE_DIR: join(home, "state"), PDD_RUNTIME_CLIENT_PATH: located.dir, PDD_RUNTIME_PAYLOAD: JSON.stringify(payload) },
      encoding: "utf8",
    });
    return { status: res.status, stdout: res.stdout, stderr: res.stderr };
  };

  // Fixture A (103 authored / >1,300 compiled): 0 oversized warnings from root and nested/work, both with explicit forwarded map and pre-overlay disk measurement.
  for (const cwd of [repo, join(repo, "nested/work")]) {
    for (const forwarded of [{ "tests/app.json": 103 }, null]) {
      const res = runRunnerLocalLint(cwd, compactA, forwarded);
      assert.equal(res.status, 0, `Fixture A failed (${cwd}): stderr=${res.stderr} stdout=${res.stdout}`);
      const doc = JSON.parse(res.stdout);
      const sizeWarnings = (doc.warnings ?? []).filter(w => w.includes("oversized Story"));
      assert.deepEqual(sizeWarnings, [], `Fixture A should not warn (${cwd}): ${JSON.stringify(doc.warnings)}`);
    }
  }

  // Control B (1,004 authored / >1,300 compiled): 1 oversized warning quoting 1004 lines from both root and nested/work.
  for (const cwd of [repo, join(repo, "nested/work")]) {
    const res = runRunnerLocalLint(cwd, controlB, { "tests/app.json": 1004 });
    assert.equal(res.status, 0, `Control B failed (${cwd}): stderr=${res.stderr} stdout=${res.stdout}`);
    const doc = JSON.parse(res.stdout);
    const sizeWarnings = (doc.warnings ?? []).filter(w => w.includes("oversized Story"));
    assert.equal(sizeWarnings.length, 1, `Control B should emit 1 warning (${cwd}): ${JSON.stringify(doc.warnings)}`);
    assert.match(sizeWarnings[0], /1004 lines \(limit: 1000\)/);
  }

  // Client control: WITHOUT authored line count override on the exact same >1,300-line compiled text,
  // @promptdriven/runtime-client falls back to expanded compiled text and warns with compiledLines!
  writeFileSync(testAbs, compiledV1);
  const rcMod = await import(pathToFileURL(join(located.dir, "src", "runtime", "index.mjs")).href);
  let controlOut = "";
  const controlPorts = {
    ...buildHostPorts({ env: { ...process.env, HOME: home, PDD_STATE_DIR: join(home, "state-ctrl") }, activeVersion: located.version, runtimeMod: rcMod, payloadCwd: repo }),
    stdout: { write: chunk => { controlOut += chunk; return true; } },
    stderr: { write: () => true },
  };
  const controlCode = await rcMod.runCheck({ cwd: repo, words: [], options: { "--lint": true, "--local": true, "--json": true } }, controlPorts);
  assert.equal(controlCode, 0, controlOut);
  const controlDoc = JSON.parse(controlOut);
  const controlWarnings = (controlDoc.warnings ?? []).filter(w => w.includes("oversized Story"));
  assert.equal(controlWarnings.length, 1, JSON.stringify(controlDoc.warnings));
  assert.match(controlWarnings[0], new RegExp(`${compiledLines} lines \\(limit: 1000\\)`));
  assert.equal(measurePreOverlayAuthoredLineCounts({ [testAbs]: compiledV1 }).get(testAbs), compiledLines);
});

test('resolveSandboxStateDir and cache defaultStateDir handle read-only HOME safely (#3743)', async t => {
  const { resolveSandboxStateDir } = await import('../runtime-jit/runtime-runner.mjs');
  const { defaultStateDir } = await import('../runtime-jit/cache.mjs');
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-3743-js-'));
  const roHome = join(tmp, 'ro-home');
  const rwTmp = join(tmp, 'rw-tmp');
  const roTmp = join(tmp, 'ro-tmp');
  const explicit = join(tmp, 'explicit');
  mkdirSync(roHome);
  mkdirSync(rwTmp);
  mkdirSync(roTmp);
  mkdirSync(explicit);
  chmodSync(roHome, 0o555);
  chmodSync(roTmp, 0o555);
  t.after(() => {
    try { chmodSync(roHome, 0o755); } catch {}
    try { chmodSync(roTmp, 0o755); } catch {}
    rmSync(tmp, { recursive: true, force: true });
  });

  // 1. Read-only HOME + writable TMPDIR -> fallback with PDD_STATE_DIR note
  let errText = '';
  const r1 = resolveSandboxStateDir(
    { HOME: roHome, TMPDIR: rwTmp },
    tmp,
    { needsWrite: true, quiet: false, stderr: { write(s) { errText += String(s); } } },
  );
  assert.equal(r1.ok, true);
  assert.equal(r1.usedFallback, true);
  assert.ok(r1.stateDir.startsWith(realpathSync(rwTmp)));
  assert.match(errText, /PDD_STATE_DIR/);

  // 2. Explicit writable PDD_STATE_DIR control
  const r2 = resolveSandboxStateDir({ HOME: roHome, TMPDIR: rwTmp, PDD_STATE_DIR: explicit }, tmp, { needsWrite: true, quiet: true });
  assert.equal(r2.ok, true);
  assert.equal(r2.usedFallback, false);
  assert.equal(r2.stateDir, resolve(explicit));

  // 3. Both read-only -> fail closed with exit 2 + PDD_STATE_DIR hint
  const r3 = resolveSandboxStateDir({ HOME: roHome, TMPDIR: roTmp }, tmp, { needsWrite: true, quiet: true });
  assert.equal(r3.ok, false);
  assert.equal(r3.exitCode, 2);
  assert.match(r3.message, /PDD_STATE_DIR/);

  // 4. Explicit unwritable -> fail closed with exit 2 (never falls back!)
  const r4 = resolveSandboxStateDir({ HOME: roHome, TMPDIR: rwTmp, PDD_STATE_DIR: join(roHome, 'child') }, tmp, { needsWrite: true, quiet: true });
  assert.equal(r4.ok, false);
  assert.equal(r4.exitCode, 2);
  assert.match(r4.message, /PDD_STATE_DIR/);

  // 5. cache.mjs defaultStateDir falls back to writable TMPDIR when HOME is read-only
  const cacheDir = defaultStateDir({ HOME: roHome, TMPDIR: rwTmp });
  assert.ok(cacheDir.startsWith(resolve(rwTmp)), `expected cacheDir under ${rwTmp}, got ${cacheDir}`);
});

test('MCP snapshot reload keeps upload scoping and bindings guards active when parsing or scope refresh fails', async t => {
  const {
    RuntimeScopeError,
    installIgnoredBindingsOverlay,
    installRuntimeScopeOverlay,
  } = await import('../runtime-jit/runtime-scope.mjs');
  const { createAuthoredLineCountPort } = await import('../runtime-jit/runtime-runner.mjs');

  const root = mkdtempSync(join(tmpdir(), 'pdd-mcp-reload-guards-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const gitEnv = {
    ...process.env,
    GIT_AUTHOR_NAME: 'test',
    GIT_AUTHOR_EMAIL: 't@example.com',
    GIT_COMMITTER_NAME: 'test',
    GIT_COMMITTER_EMAIL: 't@example.com',
  };
  assert.equal(spawnSync('git', ['init', '-q'], { cwd: root, env: gitEnv }).status, 0);
  mkdirSync(join(root, 'prompts'), { recursive: true });
  mkdirSync(join(root, 'user_stories'), { recursive: true });
  mkdirSync(join(root, 'tests'), { recursive: true });
  mkdirSync(join(root, 'src'), { recursive: true });

  const scenarioA = join(root, 'tests/a.json');
  const scenarioB = join(root, 'tests/b.json');
  const pddJsonPath = join(root, 'pdd.json');
  const bindingsPath = join(root, 'pdd-bindings.json');
  const workspaceVirtualPath = join(root, 'pdd-workspace.json');

  writeFileSync(pddJsonPath, JSON.stringify({
    runtime: { upload_allowlist: ['prompts/**', 'user_stories/**', 'tests/**'] },
  }));
  writeFileSync(bindingsPath, '{not-json');
  writeFileSync(join(root, 'prompts/app.prompt.md'), '# App\n');
  writeFileSync(join(root, 'user_stories/app.md'), '# App\n');
  writeFileSync(scenarioA, '{"authored":1}\n');
  writeFileSync(join(root, 'src/secret.js'), 'export const secret = 1;\n');
  assert.equal(spawnSync('git', ['add', '-A'], { cwd: root, env: gitEnv }).status, 0);
  assert.equal(spawnSync('git', ['commit', '-q', '-m', 'seed'], { cwd: root, env: gitEnv }).status, 0);

  const compiledV1 = JSON.stringify({
    story_path: 'user_stories/app.md',
    criteria: [{ id: 'c-v1', text: '**ok** Ok.' }],
    steps: [],
  });
  const compiledV2 = JSON.stringify({
    story_path: 'user_stories/app.md',
    criteria: [{ id: 'c-v2', text: '**ok** Ok.' }],
    steps: [],
  });
  const compiledB = JSON.stringify({
    story_path: 'user_stories/app.md',
    criteria: [{ id: 'c-b', text: '**b** B.' }],
    steps: [],
  });

  const origReadFileSync = readFileSync;
  let preOverlayCounts = new Map();
  const authoredLinePort = createAuthoredLineCountPort({
    forwardedCounts: { 'tests/a.json': 99 },
    preOverlayCounts: () => preOverlayCounts,
  });
  const ports = { authoredLineCounts: authoredLinePort.authoredLineCounts };

  const restoreOverlay = installCompiledScenarioOverlay({ [scenarioA]: compiledV1 }, { keepInstalled: true });
  const scopeOverlay = installRuntimeScopeOverlay(root);
  const bindingsOverlay = installIgnoredBindingsOverlay(root);

  const assertGuardsActive = (expectedScenarioText, { expectB = false } = {}) => {
    // Scope overlay virtual pdd-workspace.json stays enforced and blocks src/secret.js
    const ws = JSON.parse(readFileSync(workspaceVirtualPath, 'utf8'));
    assert.ok(ws.allowed_paths.includes('prompts/app.prompt.md'), JSON.stringify(ws.allowed_paths));
    assert.ok(ws.allowed_paths.includes('tests/a.json'), JSON.stringify(ws.allowed_paths));
    assert.equal(ws.allowed_paths.includes('tests/b.json'), expectB, JSON.stringify(ws.allowed_paths));
    assert.ok(!ws.allowed_paths.includes('src/secret.js'), JSON.stringify(ws.allowed_paths));

    // Ignored bindings overlay still hides root pdd-bindings.json across fs and git ls-files
    assert.equal(existsSync(bindingsPath), false);
    assert.throws(() => readFileSync(bindingsPath, 'utf8'), err => err?.code === 'ENOENT');
    const ls = spawnSync('git', ['ls-files', '-z'], { cwd: root, encoding: 'utf8' });
    assert.equal(ls.status, 0);
    assert.ok(!ls.stdout.split('\0').includes('pdd-bindings.json'));

    // Compiled scenario overlay serves expected document
    assert.equal(readFileSync(scenarioA, 'utf8'), expectedScenarioText);
  };

  try {
    assertGuardsActive(compiledV1);

    // 1. Malformed snapshot JSON throws before touching active guards or prior compiled overlay
    const badJsonReload = createMcpSnapshotReloader({
      runSnapshot: () => ({ status: 0, stdout: '{broken-json' }),
      restoreOverlay,
      scopeOverlay,
      origReadFileSync,
      authoredLinePort,
      ports,
      onPreOverlayCounts: counts => { preOverlayCounts = counts; },
    });
    assert.throws(() => badJsonReload(), SyntaxError);
    assertGuardsActive(compiledV1);
    assert.equal(authoredLinePort.authoredLineCount('tests/a.json', root), 99);

    // 2. Non-object JSON snapshot payload also fails closed with all guards intact
    const nonObjectReload = createMcpSnapshotReloader({
      runSnapshot: () => ({ status: 0, stdout: 'null' }),
      restoreOverlay,
      scopeOverlay,
      origReadFileSync,
      authoredLinePort,
      ports,
      onPreOverlayCounts: counts => { preOverlayCounts = counts; },
    });
    assert.throws(() => nonObjectReload(), /Invalid MCP snapshot payload/);
    assertGuardsActive(compiledV1);

    // 2b. Nonzero snapshot exit and spawn/timeout errors fail closed without clearing compiled scenarios or guards
    const nonZeroReload = createMcpSnapshotReloader({
      runSnapshot: () => ({ status: 1, stdout: '', stderr: 'boom' }),
      restoreOverlay,
      scopeOverlay,
      origReadFileSync,
      authoredLinePort,
      ports,
      onPreOverlayCounts: counts => { preOverlayCounts = counts; },
    });
    assert.throws(() => nonZeroReload(), /MCP snapshot reload failed/);
    assertGuardsActive(compiledV1);

    const spawnErrReload = createMcpSnapshotReloader({
      runSnapshot: () => ({ status: null, error: new Error('ETIMEDOUT'), stdout: '' }),
      restoreOverlay,
      scopeOverlay,
      origReadFileSync,
      authoredLinePort,
      ports,
      onPreOverlayCounts: counts => { preOverlayCounts = counts; },
    });
    assert.throws(() => spawnErrReload(), /ETIMEDOUT/);
    assertGuardsActive(compiledV1);

    // 3. Even when namedCaseInput catches a failing reload on a live MCP stream, all guards remain active
    const req = JSON.stringify({
      method: 'tools/call',
      params: { name: 'try_open', arguments: {} },
    });
    let streamed = '';
    for await (const chunk of namedCaseInput(
      { parseScenarioJson: JSON.parse },
      { [scenarioA]: compiledV1 },
      Readable.from([Buffer.from(req + '\n')]),
      badJsonReload,
    )) {
      streamed += chunk;
    }
    assert.equal(streamed.trim(), req);
    assertGuardsActive(compiledV1);

    // 4. Valid reload updates compiled scenarios and refreshes allowlist for newly added file while keeping guards active
    writeFileSync(scenarioB, '{"authored":2}\n');
    const validReload = createMcpSnapshotReloader({
      runSnapshot: () => ({ status: 0, stdout: JSON.stringify({ [scenarioA]: compiledV2, [scenarioB]: compiledB }) }),
      restoreOverlay,
      scopeOverlay,
      origReadFileSync,
      authoredLinePort,
      ports,
      onPreOverlayCounts: counts => { preOverlayCounts = counts; },
    });
    const docs = validReload();
    assert.equal(docs[scenarioA], compiledV2);
    assertGuardsActive(compiledV2, { expectB: true });
    assert.equal(readFileSync(scenarioB, 'utf8'), compiledB);
    assert.equal(authoredLinePort.authoredLineCount('tests/a.json', root), 1);
    assert.equal(Object.hasOwn(ports, 'authoredLineCounts'), false);

    // 5. Corrupted pdd.json fails scope refresh closed WITHOUT tearing down existing scope, bindings, or compiled overlays
    writeFileSync(pddJsonPath, '{corrupt-pdd-json');
    const failingScopeReload = createMcpSnapshotReloader({
      runSnapshot: () => ({ status: 0, stdout: JSON.stringify({ [scenarioA]: compiledV1 }) }),
      restoreOverlay,
      scopeOverlay,
      origReadFileSync,
      authoredLinePort,
      ports,
      onPreOverlayCounts: counts => { preOverlayCounts = counts; },
    });
    assert.throws(
      () => failingScopeReload(),
      err => err instanceof RuntimeScopeError && err.code === 'runtime-config-invalid',
    );
    assertGuardsActive(compiledV2, { expectB: true });
  } finally {
    bindingsOverlay.cleanup();
    scopeOverlay.cleanup();
    restoreOverlay();
  }

  // LIFO teardown restores disk views cleanly
  assert.equal(existsSync(bindingsPath), true);
  assert.equal(readFileSync(bindingsPath, 'utf8'), '{not-json');
  assert.equal(existsSync(workspaceVirtualPath), false);
  assert.equal(readFileSync(scenarioA, 'utf8'), '{"authored":1}\n');
});


test('sanitizeRealCodeHandoff and runtime-runner forward validated realCode to runCheck and runTry', async t => {
  const { sanitizeRealCodeHandoff } = await import('../runtime-jit/runtime-runner.mjs');
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-real-code-handoff-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const worktree = realpathSync(tmp);
  mkdirSync(join(worktree, 'shop'), { recursive: true });
  const basketBytes = '# basket\n';
  const doorBytes = '# door\n';
  writeFileSync(join(worktree, 'shop/basket.py'), basketBytes);
  writeFileSync(join(worktree, 'shop/door.py'), doorBytes);
  writeFileSync(join(worktree, 'exec.sh'), '#!/bin/sh\nexit 0\n');
  const basketHash = createHash('sha256').update(basketBytes).digest('hex');
  const doorHash = createHash('sha256').update(doorBytes).digest('hex');
  const execHash = createHash('sha256').update('#!/bin/sh\nexit 0\n').digest('hex');
  const validHandoff = {
    schema_version: 'pdd.real-code-handoff.v1',
    commit: '0123456789abcdef0123456789abcdef01234567',
    worktree,
    units: {
      'prompts/basket.prompt.md': {
        prompt: 'prompts/basket.prompt.md',
        state: 'ready',
        kind: 'door',
        program: ['python3', 'shop/door.py'],
        cwd: worktree,
        env: { SHOP_MODE: 'test' },
        operations: ['fill'],
        files: ['shop/basket.py', 'shop/door.py'],
        file_hashes: { 'shop/basket.py': basketHash, 'shop/door.py': doorHash },
        setup: {
          declared_errors: ['OUT_OF_STOCK'],
          file_hashes: { 'shop/basket.py': basketHash },
        },
      },
    },
  };

  assert.deepEqual(sanitizeRealCodeHandoff(validHandoff, { allowUnverified: false }), validHandoff);
  assert.equal(sanitizeRealCodeHandoff(undefined), undefined);
  assert.equal(sanitizeRealCodeHandoff({ ...validHandoff, schema_version: 'bad' }), undefined);
  for (const badCommit of [
    'main',
    'x'.repeat(161),
    'dirty:short',
    'dirty:0123456789ABCDEF0123456789ABCDEF',
    '0123456789ABCDEF0123456789ABCDEF01234567',
  ]) {
    assert.equal(sanitizeRealCodeHandoff({ ...validHandoff, commit: badCommit }), undefined, `reject ${badCommit}`);
  }
  assert.ok(sanitizeRealCodeHandoff({ ...validHandoff, commit: 'dirty:' + 'b'.repeat(32) }));
  assert.equal(sanitizeRealCodeHandoff({ ...validHandoff, units: {} }), undefined);
  const unverifiedHandoff = structuredClone(validHandoff);
  unverifiedHandoff.units['prompts/basket.prompt.md'].state = 'unverified';
  assert.equal(sanitizeRealCodeHandoff(unverifiedHandoff, { allowUnverified: false }), undefined);
  assert.deepEqual(sanitizeRealCodeHandoff(unverifiedHandoff, { allowUnverified: true }), unverifiedHandoff);
  const escapedCwd = structuredClone(validHandoff);
  escapedCwd.units['prompts/basket.prompt.md'].cwd = resolve(worktree, '..');
  assert.equal(sanitizeRealCodeHandoff(escapedCwd, { allowUnverified: true }), undefined);
  for (const badProg of [
    ['cargo', 'run'],
    ['env', 'cargo', 'run'],
    ['/usr/bin/env', 'FOO=1', 'npm', 'run', 'start'],
    ['env', '-S', 'cargo run'],
    ['env', '-vS', 'cargo run'],
    ['env', '-Scargo run'],
    ['env', '-uSSH_AUTH_SOCK', 'cargo', 'run'],
    ['env', '-iu', 'FOO', 'cargo', 'run'],
    ['time', '-o', 'log', 'cargo', 'run'],
    ['command', 'go', 'run', '.'],
    ['sh', '-c', 'cargo run'],
    ['sh', '-c', '--', 'cargo run'],
    ['bash', '-euo', 'pipefail', '-c', 'cargo run'],
  ]) {
    const indirect = structuredClone(validHandoff);
    indirect.units['prompts/basket.prompt.md'].program = badProg;
    assert.equal(sanitizeRealCodeHandoff(indirect, { allowUnverified: true }), undefined, `should reject ${JSON.stringify(badProg)}`);
  }

  // Local workspace scripts named like wrappers (`./exec.sh`) are allowed when pinned.
  const localExec = structuredClone(validHandoff);
  localExec.units['prompts/basket.prompt.md'].program = ['./exec.sh'];
  localExec.units['prompts/basket.prompt.md'].files = ['exec.sh', 'shop/basket.py'];
  localExec.units['prompts/basket.prompt.md'].file_hashes = { 'exec.sh': execHash, 'shop/basket.py': basketHash };
  assert.ok(sanitizeRealCodeHandoff(localExec, { allowUnverified: false }));

  // Unpinned launch script, unsorted lists, tampered hash, and malformed module error fail closed.
  const unpinnedLaunch = structuredClone(validHandoff);
  unpinnedLaunch.units['prompts/basket.prompt.md'].files = ['shop/basket.py'];
  unpinnedLaunch.units['prompts/basket.prompt.md'].file_hashes = { 'shop/basket.py': basketHash };
  assert.equal(sanitizeRealCodeHandoff(unpinnedLaunch, { allowUnverified: true }), undefined);

  const unsortedOps = structuredClone(validHandoff);
  unsortedOps.units['prompts/basket.prompt.md'].operations = ['z', 'a'];
  assert.equal(sanitizeRealCodeHandoff(unsortedOps, { allowUnverified: true }), undefined);

  const unsortedFiles = structuredClone(validHandoff);
  unsortedFiles.units['prompts/basket.prompt.md'].files = ['shop/door.py', 'shop/basket.py'];
  assert.equal(sanitizeRealCodeHandoff(unsortedFiles, { allowUnverified: true }), undefined);

  const badModErr = structuredClone(validHandoff);
  badModErr.units['prompts/basket.prompt.md'].setup = {
    modules: {
      'prompts/basket.prompt.md': {
        file: 'shop/basket.py',
        errors: { OUT_OF_STOCK: 'OutOfStock' },
      },
    },
  };
  assert.equal(sanitizeRealCodeHandoff(badModErr, { allowUnverified: true }), undefined);

  // Symlink cwd escape inside worktree must be rejected via canonical containment.
  const outsideDir = mkdtempSync(join(tmpdir(), 'pdd-real-code-outside-'));
  t.after(() => rmSync(outsideDir, { recursive: true, force: true }));
  const symlinkCwd = join(worktree, 'escape-link');
  symlinkSync(outsideDir, symlinkCwd);
  const symHandoff = structuredClone(validHandoff);
  symHandoff.units['prompts/basket.prompt.md'].cwd = symlinkCwd;
  assert.equal(sanitizeRealCodeHandoff(symHandoff, { allowUnverified: true }), undefined);

  // Malformed DoorSetup (escaping file, nested __proto__ key) and files/file_hashes mismatch fail closed.
  const badSetupFile = structuredClone(validHandoff);
  badSetupFile.units['prompts/basket.prompt.md'].setup = { file: '../outside.mjs' };
  assert.equal(sanitizeRealCodeHandoff(badSetupFile, { allowUnverified: true }), undefined);

  const protoSetup = structuredClone(validHandoff);
  protoSetup.units['prompts/basket.prompt.md'].setup = JSON.parse('{"imports":{"__proto__":"evil"}}');
  assert.equal(sanitizeRealCodeHandoff(protoSetup, { allowUnverified: true }), undefined);

  const mismatchFiles = structuredClone(validHandoff);
  mismatchFiles.units['prompts/basket.prompt.md'].files.push('shop/unhashed.py');
  assert.equal(sanitizeRealCodeHandoff(mismatchFiles, { allowUnverified: true }), undefined);

  // End-to-end forwarding through runtime-runner.mjs into fake client runCheck & runTry!
  const fakeClientDir = join(tmp, 'fake-client');
  writeFakeClient(fakeClientDir, '2.6.0');
  const recordFile = join(tmp, 'recorded.json');
  writeFileSync(join(fakeClientDir, 'src', 'runtime', 'index.mjs'), `
import { writeFileSync } from 'node:fs';
export async function runCheck(input) {
  writeFileSync(${JSON.stringify(recordFile)}, JSON.stringify({ kind: 'check', realCode: input.realCode ?? null }));
  return 0;
}
export async function runTry(input) {
  writeFileSync(${JSON.stringify(recordFile)}, JSON.stringify({ kind: 'try', realCode: input.realCode ?? null }));
  return 0;
}
`);

  const runnerPath = fileURLToPath(new URL('../runtime-jit/runtime-runner.mjs', import.meta.url));
  const runBridge = (cmd, realCodePayload, { realCodeDev = false, ciEnv = undefined } = {}) => {
    const payload = {
      cwd: worktree,
      words: [],
      options: {},
      client_version: '0.2.11',
      ...(realCodePayload !== undefined ? { real_code: realCodePayload } : {}),
      ...(realCodeDev ? { real_code_dev: true } : {}),
    };
    const env = {
      ...process.env,
      PDD_RUNTIME_CLIENT_PATH: fakeClientDir,
      PDD_RUNTIME_PAYLOAD: JSON.stringify(payload),
      PDD_NO_BACKGROUND_REFRESH: '1',
    };
    if (ciEnv === undefined) {
      delete env.CI;
    } else {
      env.CI = ciEnv;
    }
    const res = spawnSync(process.execPath, [runnerPath, cmd], {
      cwd: worktree,
      encoding: 'utf8',
      timeout: 15000,
      env,
    });
    assert.equal(res.status, 0, `cmd=${cmd} stderr=${res.stderr}`);
    return JSON.parse(readFileSync(recordFile, 'utf8'));
  };

  assert.deepEqual(runBridge('check', validHandoff), { kind: 'check', realCode: validHandoff });
  assert.deepEqual(runBridge('try', validHandoff), { kind: 'try', realCode: validHandoff });
  assert.deepEqual(runBridge('check', unverifiedHandoff), { kind: 'check', realCode: null });
  // Unverified Try requires explicit host real_code_dev authorization and non-CI environment!
  assert.deepEqual(runBridge('try', unverifiedHandoff), { kind: 'try', realCode: null });
  assert.deepEqual(runBridge('try', unverifiedHandoff, { realCodeDev: true, ciEnv: '1' }), { kind: 'try', realCode: null });
  assert.deepEqual(runBridge('try', unverifiedHandoff, { realCodeDev: true }), { kind: 'try', realCode: unverifiedHandoff });
  assert.deepEqual(runBridge('check', { ...validHandoff, units: {} }), { kind: 'check', realCode: null });
  assert.deepEqual(runBridge('try', undefined), { kind: 'try', realCode: null });

  // Bundled Python door (`door-v2-py.py`) handoff validation: out-of-worktree runner allowed with
  // matching `--root <worktree>` and `.`, contained directory, pinned file, or omitted target;
  // malformed `--root`, duplicate `--root`, stray flags, escaped dirs, and unpinned files fail closed.
  const externalRunnerDir = mkdtempSync(join(tmpdir(), 'pdd-py-door-runner-'));
  t.after(() => rmSync(externalRunnerDir, { recursive: true, force: true }));
  const pyDoorScript = join(externalRunnerDir, 'door-v2-py.py');
  writeFileSync(pyDoorScript, '#!/usr/bin/env python3\n');
  writeFileSync(join(worktree, 'shop/unpinned.py'), 'def nope():\n    return 0\n');
  const makePyHandoff = (program, setupOverride = undefined) => {
    const h = structuredClone(validHandoff);
    h.units['prompts/basket.prompt.md'].program = program;
    h.units['prompts/basket.prompt.md'].files = ['shop/basket.py'];
    h.units['prompts/basket.prompt.md'].file_hashes = { 'shop/basket.py': basketHash };
    if (setupOverride === undefined) {
      h.units['prompts/basket.prompt.md'].setup = {
        file: 'shop/basket.py',
        file_hashes: { 'shop/basket.py': basketHash },
      };
    } else if (setupOverride !== null) {
      h.units['prompts/basket.prompt.md'].setup = setupOverride;
    }
    return h;
  };
  // Directory-target or omitted-target Python door without setup.file_hashes must fail closed!
  for (const unpinnedProg of [
    ['python3', pyDoorScript, '--root', worktree, '.'],
    ['python3', pyDoorScript, `--root=${worktree}`, 'shop'],
    ['python3', pyDoorScript, '--root', worktree],
  ]) {
    assert.equal(
      sanitizeRealCodeHandoff(makePyHandoff(unpinnedProg, null), { allowUnverified: true }),
      undefined,
      `directory/omitted Python target without setup must fail closed: ${JSON.stringify(unpinnedProg)}`,
    );
    assert.equal(
      sanitizeRealCodeHandoff(makePyHandoff(unpinnedProg, { file: 'shop/basket.py' }), { allowUnverified: true }),
      undefined,
      `directory/omitted Python target without setup.file_hashes must fail closed: ${JSON.stringify(unpinnedProg)}`,
    );
    assert.equal(
      sanitizeRealCodeHandoff(
        makePyHandoff(unpinnedProg, { file: 'shop/unpinned.py', file_hashes: { 'shop/basket.py': basketHash } }),
        { allowUnverified: true },
      ),
      undefined,
      `directory/omitted Python target with unpinned setup.file must fail closed: ${JSON.stringify(unpinnedProg)}`,
    );
  }
  for (const goodProg of [
    ['python3', pyDoorScript, '--root', worktree, '.'],
    ['python3', pyDoorScript, `--root=${worktree}`, 'shop'],
    ['python3', pyDoorScript, '--root', worktree, 'shop/basket.py'],
    ['python3', pyDoorScript, '--root', worktree],
    ['python3.12.exe', pyDoorScript, '--root', worktree, 'shop/basket.py'],
  ]) {
    const h = makePyHandoff(goodProg);
    assert.deepEqual(
      sanitizeRealCodeHandoff(h, { allowUnverified: false }),
      h,
      `should accept ${JSON.stringify(goodProg)}`,
    );
  }
  // Relative Python targets resolve against `--root` (worktree), not unit `cwd`!
  {
    const subCwdHandoff = makePyHandoff(['python3', pyDoorScript, '--root', worktree, 'shop/basket.py']);
    subCwdHandoff.units['prompts/basket.prompt.md'].cwd = join(worktree, 'shop');
    assert.deepEqual(
      sanitizeRealCodeHandoff(subCwdHandoff, { allowUnverified: false }),
      subCwdHandoff,
      'relative Python target under --root must succeed when unit cwd is a subdirectory',
    );
    const wrongRelHandoff = makePyHandoff(['python3', pyDoorScript, '--root', worktree, 'basket.py']);
    wrongRelHandoff.units['prompts/basket.prompt.md'].cwd = join(worktree, 'shop');
    assert.equal(
      sanitizeRealCodeHandoff(wrongRelHandoff, { allowUnverified: true }),
      undefined,
      'relative Python target only existing under cwd (not --root) must fail closed',
    );
  }
  for (const badProg of [
    ['python3', pyDoorScript, '.'],
    ['python3', pyDoorScript, '--root', outsideDir, '.'],
    ['python3', pyDoorScript, '--root', worktree, '--root', worktree, '.'],
    ['python3', pyDoorScript, '--root', worktree, '--bogus'],
    ['python3', pyDoorScript, '--root', worktree, '.', '--bogus'],
    ['python3', pyDoorScript, '--root', worktree, 'shop', 'shop/basket.py'],
    ['python3', pyDoorScript, '--root', worktree, '../outside'],
    ['python3', pyDoorScript, '--root', worktree, 'escape-link'],
    ['python3', pyDoorScript, '--root', worktree, 'shop/unpinned.py'],
  ]) {
    const h = makePyHandoff(badProg);
    assert.equal(
      sanitizeRealCodeHandoff(h, { allowUnverified: true }),
      undefined,
      `should reject ${JSON.stringify(badProg)}`,
    );
  }

  // Database swap `returns` shapes pass through sanitizeRealCodeHandoff cleanly and reject invalid shapes.
  {
    const okSwap = makePyHandoff(['python3', pyDoorScript, '--root', worktree, '.'], {
      modules: {
        'prompts/basket.prompt.md': { file: 'shop/basket.py', operations: { total: [] } },
        'prompts/db.prompt.md': {
          file: 'shop/db.py',
          operations: { query: ['sql', 'params'], run: ['sql', 'params'] },
          swap: {
            kind: 'database',
            resource: 'shop',
            returns: { query: 'rows', run: { changes: 'changes', lastrowid: 'last_insert_id' } },
          },
        },
      },
      file_hashes: { 'shop/basket.py': basketHash },
    });
    assert.deepEqual(sanitizeRealCodeHandoff(okSwap, { allowUnverified: false }), okSwap);

    for (const badSwap of [
      { kind: 'prompt', prompt: 'prompts/db.prompt.md', returns: { query: 'rows' } },
      { kind: 'database', resource: 'shop', returns: { query: 'invalid_shape' } },
      { kind: 'database', resource: 'shop', returns: { query: {} } },
      { kind: 'database', resource: 'shop', returns: { ['__proto__']: 'rows' } },
    ]) {
      const badH = makePyHandoff(['python3', pyDoorScript, '--root', worktree, '.'], {
        modules: {
          'prompts/basket.prompt.md': { file: 'shop/basket.py', operations: { total: [] } },
          'prompts/db.prompt.md': { file: 'shop/db.py', operations: { query: ['sql', 'params'] }, swap: badSwap },
        },
        file_hashes: { 'shop/basket.py': basketHash },
      });
      assert.equal(sanitizeRealCodeHandoff(badH, { allowUnverified: true }), undefined);
    }
  }
});

test('runtime-runner respects headless/agent env vars and forwards --no-wait unless explicit interactive flag is set', async t => {
  const {
    hasNonInteractiveEnv,
    shouldAutoForwardNoWait,
  } = await import('../runtime-jit/runtime-runner.mjs');
  const envVars = [
    'CI',
    'CODEX_THREAD_ID',
    'CLAUDECODE',
    'ANTIGRAVITY_AGENT',
    'GEMINI_CLI_SESSION',
    'GEMINI_CLI_SESSION_ID',
    'PDD_NO_OPEN',
    'PDD_NONINTERACTIVE',
  ];

  assert.equal(hasNonInteractiveEnv({}), false);
  assert.equal(
    hasNonInteractiveEnv({
      CI: '0',
      PDD_NONINTERACTIVE: 'false',
      ANTIGRAVITY_AGENT: 'no',
      GEMINI_CLI_SESSION_ID: 'off',
    }),
    false,
  );

  for (const key of envVars) {
    const env = { [key]: '1' };
    assert.equal(hasNonInteractiveEnv(env), true, key);
    const ports = buildHostPorts({ env, terminalOutput: true, payloadOptions: { '--page': true } });
    assert.equal(ports.interactive, false, key);
    assert.notEqual(ports.skipSavedWatch, true, `${key} must keep single non-blocking saved-case pass`);
    assert.equal(ports.agentBridge, false, key);
    assert.equal(shouldAutoForwardNoWait(['my-story'], { '--page': true }, env), true, key);
    assert.equal(shouldAutoForwardNoWait(['my-story'], { '--page': true, '--interactive': true }, env), false, key);
    assert.equal(shouldAutoForwardNoWait(['my-story'], { '--page': true, '--wait': true }, env), false, key);
    assert.equal(shouldAutoForwardNoWait(['my-story'], { '--shell': true }, env), false, key);
    assert.equal(shouldAutoForwardNoWait(['prompts/tool.prompt.md', 'arg1'], {}, env), false, key);
    assert.equal(shouldAutoForwardNoWait(['my-story'], { '--stop': true }, env), false, key);
    assert.equal(shouldAutoForwardNoWait(['my-story'], { '--save-last': true }, env), false, key);
  }

  const tmp = makeTmp(t);
  const clientDir = join(tmp, 'client');
  writeFakeClient(clientDir, '2.6.3');
  const logFile = join(tmp, 'try-call.json');
  writeFileSync(join(clientDir, 'src/runtime/index.mjs'), `
    import { writeFileSync } from 'node:fs';
    export async function runTry(req, ports) {
      writeFileSync(${JSON.stringify(logFile)}, JSON.stringify({
        options: req.options,
        interactive: ports.interactive ?? null,
        skipSavedWatch: ports.skipSavedWatch ?? null,
        agentBridge: ports.agentBridge ?? null,
      }));
      return 0;
    }
  `);

  const runSub = (extraEnv, options, words = ['my-story']) => {
    const cleanEnv = { ...process.env };
    for (const k of envVars) delete cleanEnv[k];
    const res = spawnSync(process.execPath, [RUNNER_PATH, 'try'], {
      cwd: tmp,
      encoding: 'utf8',
      timeout: 15000,
      env: {
        ...cleanEnv,
        ...extraEnv,
        PDD_RUNTIME_CLIENT_PATH: clientDir,
        PDD_RUNTIME_PAYLOAD: JSON.stringify({ cwd: tmp, words, options, terminal_output: true }),
        PDD_NO_BACKGROUND_REFRESH: '1',
      },
    });
    assert.equal(res.status, 0, res.stderr);
    return JSON.parse(readFileSync(logFile, 'utf8'));
  };

  const headless = runSub({ CODEX_THREAD_ID: 'thread-123' }, { '--page': true });
  assert.equal(headless.options['--no-wait'], true);
  assert.equal(headless.interactive, false);
  assert.equal(headless.skipSavedWatch, null);
  assert.equal(headless.agentBridge, false);

  const antigravity = runSub({ ANTIGRAVITY_AGENT: '1' }, { '--page': true });
  assert.equal(antigravity.options['--no-wait'], true);
  assert.equal(antigravity.interactive, false);
  assert.equal(antigravity.skipSavedWatch, null);

  // --no-open alone (e.g. Linux SSH without a display) must NOT force non-interactive mode or skip saved-case collection.
  const noOpenHuman = runSub({}, { '--no-open': true });
  assert.equal(noOpenHuman.options['--no-wait'], undefined);
  assert.equal(noOpenHuman.interactive, null);
  assert.equal(noOpenHuman.skipSavedWatch, null);

  const optedIn = runSub({ CODEX_THREAD_ID: 'thread-123' }, { '--page': true, '--interactive': true });
  assert.equal(optedIn.options['--no-wait'], undefined);
  assert.equal(optedIn.options['--interactive'], true);
  assert.equal(optedIn.interactive, true);
});

test('runtime-runner logs concise Cache reuse/rerun reasons and writes failed_stories_receipt on exit 1', (t) => {
  const tmp = makeTmp(t);
  const clientDir = join(tmp, 'client');
  writeFakeClient(clientDir, '2.6.3');
  const cacheDir = join(tmp, '.pdd', 'cache', 'test');
  mkdirSync(cacheDir, { recursive: true });
  writeFileSync(join(cacheDir, 'stories.json'), JSON.stringify({
    schema_version: 1,
    epoch: 'e1',
    generation: 2,
    stories: {
      'user_stories/a.md': { generation: 1, outcome: 'passed', pass: { fingerprint: 'fp-a' } },
      'user_stories/b.md': { generation: 2, outcome: 'passed', pass: { fingerprint: 'fp-b' } },
    },
  }));
  writeFileSync(join(clientDir, 'src/runtime/index.mjs'), `
    export async function runCheck(req, ports) {
      const mode = process.env.TEST_CACHE_MODE;
      const rows = mode === 'reused'
        ? [
            { story: 'a', story_path: 'user_stories/a.md', test: 'tests/a.json', state: 'passed', cached: true, checks: { passed: 1, total: 1 } },
          ]
        : mode === 'mixed'
        ? [
            { story: 'a', story_path: 'user_stories/a.md', test: 'tests/a.json', state: 'passed', cached: true, checks: { passed: 1, total: 1 } },
            { story: 'b', story_path: 'user_stories/b.md', test: 'tests/b.json', state: 'passed', cached: false, checks: { passed: 1, total: 1 } },
          ]
        : [
            { story: 'a', story_path: 'user_stories/a.md', test: 'tests/a.json', state: 'failed', cached: false, checks: { passed: 0, total: 1 } },
          ];
      const code = ports.exitCodeFor(rows, req.options, { outcomeOverall: () => (mode === 'failed' ? 'failed' : 'passed') });
      if (req.options?.['--json']) {
        ports.stdout.write(JSON.stringify({ exit_code: code, rows }) + '\\n');
      } else {
        ports.stdout.write('Report table\\n');
      }
      return mode === 'failed' ? 1 : 0;
    }
  `);

  const runMode = (mode, options = {}, extraPayload = {}) => spawnSync(process.execPath, [RUNNER_PATH, 'check'], {
    cwd: tmp,
    encoding: 'utf8',
    timeout: 15000,
    env: {
      ...process.env,
      CI: '',
      TEST_CACHE_MODE: mode,
      PDD_RUNTIME_CLIENT_PATH: clientDir,
      PDD_RUNTIME_PAYLOAD: JSON.stringify({ cwd: tmp, words: [], options, ...extraPayload }),
      PDD_NO_BACKGROUND_REFRESH: '1',
    },
  });

  const reused = runMode('reused');
  assert.equal(reused.status, 0, reused.stderr);
  assert.match(reused.stdout, /Cache: 1 Story reused from \.pdd\/cache\/test\/ \(0 AI calls\)\./);

  const mixed = runMode('mixed');
  assert.equal(mixed.status, 0, mixed.stderr);
  assert.match(mixed.stdout, /Cache: 1 reused, 1 rerun \(inputs changed\)\./);

  const jsonMode = runMode('reused', { '--json': true });
  assert.equal(jsonMode.status, 0, jsonMode.stderr);
  assert.doesNotMatch(jsonMode.stdout, /Cache:/);
  assert.doesNotThrow(() => JSON.parse(jsonMode.stdout));

  const failedReceipt = join(tmp, 'failed-receipt.json');
  const failed = runMode('failed', { '--fresh': true }, { failed_stories_receipt: failedReceipt });
  assert.equal(failed.status, 1, failed.stderr);
  assert.match(failed.stdout, /Cache: 0 reused, 1 rerun \(--fresh\/--cache-clear\)\./);
  assert.deepEqual(JSON.parse(readFileSync(failedReceipt, 'utf8')), {
    tests: ['tests/a.json'],
    stories: ['user_stories/a.md'],
  });
});

test('runtime-runner binds PDD shared Host as ports.executeReal alongside realCode and fails closed on opt-out (#4247)', () => {
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-exec-real-runner-'));
  const clientDir = join(tmp, 'client');
  mkdirSync(join(clientDir, 'src', 'runtime'), { recursive: true });
  writeFileSync(join(clientDir, 'package.json'), JSON.stringify({ name: '@promptdriven/runtime-client', version: '2.6.5', type: 'module' }));
  writeFileSync(join(clientDir, 'src', 'index.mjs'), "export * from './runtime/index.mjs';\n");
  const workDir = join(tmp, 'repo');
  mkdirSync(workDir, { recursive: true });
  const scriptPath = join(workDir, 'app.mjs');
  writeFileSync(scriptPath, 'export const ok = true;\n');
  const scriptHash = createHash('sha256').update('export const ok = true;\n').digest('hex');

  writeFileSync(join(clientDir, 'src', 'runtime', 'index.mjs'), `
    export const version = '2.6.5';
    export const findTests = () => ({ tests: [] });
    export const selectTests = () => ({ selected: [], unknown: [], untested: [] });
    export const exitCodeFor = () => 0;
    export const outcomeOverall = () => 'passed';
    export async function runCheck(req, ports) {
      ports.stdout.write(JSON.stringify({
        cmd: 'check',
        hasRealCode: Boolean(req.realCode),
        hasExecuteReal: typeof ports.executeReal === 'function',
        hostTag: ports.executeReal?.host ?? null,
        clientJitHasExecuteReal: typeof ports.clientJit?.executeReal === 'function',
      }) + '\\n');
      return 0;
    }
    export async function runTry(req, ports) {
      ports.stdout.write(JSON.stringify({
        cmd: 'try',
        hasRealCode: Boolean(req.realCode),
        hasExecuteReal: typeof ports.executeReal === 'function',
        hostTag: ports.executeReal?.host ?? null,
      }) + '\\n');
      return 0;
    }
  `);

  const realWorkDir = realpathSync(workDir);
  const handoff = {
    schema_version: 'pdd.real-code-handoff.v1',
    commit: '0'.repeat(40),
    worktree: realWorkDir,
    units: {
      'prompts/app.prompt.md': {
        prompt: 'prompts/app.prompt.md',
        state: 'ready',
        kind: 'door',
        program: ['node', 'app.mjs'],
        cwd: realWorkDir,
        env: {},
        operations: ['run'],
        files: ['app.mjs'],
        file_hashes: { 'app.mjs': scriptHash },
      },
    },
  };

  const run = (cmd, payload) => spawnSync(process.execPath, [RUNNER_PATH, cmd], {
    cwd: realWorkDir,
    encoding: 'utf8',
    timeout: 15000,
    env: {
      ...process.env,
      CI: '',
      PDD_RUNTIME_CLIENT_PATH: clientDir,
      PDD_RUNTIME_PAYLOAD: JSON.stringify({ cwd: realWorkDir, words: [], options: {}, ...payload }),
      PDD_NO_BACKGROUND_REFRESH: '1',
    },
  });

  const checkOk = run('check', { real_code: handoff, host_executable: process.execPath });
  assert.equal(checkOk.status, 0, checkOk.stderr);
  const checkJson = JSON.parse(checkOk.stdout.trim());
  assert.equal(checkJson.hasRealCode, true);
  assert.equal(checkJson.hasExecuteReal, true);
  assert.equal(checkJson.hostTag, 'pdd-shared-host');

  const tryOk = run('try', { real_code: handoff, host_executable: process.execPath });
  assert.equal(tryOk.status, 0, tryOk.stderr);
  const tryJson = JSON.parse(tryOk.stdout.trim());
  assert.equal(tryJson.hasRealCode, true);
  assert.equal(tryJson.hasExecuteReal, true);
  assert.equal(tryJson.hostTag, 'pdd-shared-host');

  const checkOptOut = run('check', { options: { '--no-jit': true }, real_code: handoff, host_executable: process.execPath });
  assert.equal(checkOptOut.status, 0, checkOptOut.stderr);
  const optOutJson = JSON.parse(checkOptOut.stdout.trim());
  assert.equal(optOutJson.hasRealCode, false);
  assert.equal(optOutJson.hasExecuteReal, false);

  const checkMissing = run('check', {});
  assert.equal(checkMissing.status, 0, checkMissing.stderr);
  const missingJson = JSON.parse(checkMissing.stdout.trim());
  assert.equal(missingJson.hasRealCode, false);
  assert.equal(missingJson.hasExecuteReal, false);
});

test('try-doors runShim credits distinct settled commands, excludes failed/replayed/duplicate/no-jit/cross-repo, and handles call_chain (#4449)', async t => {
  const work = makeTmp(t);
  const repo = join(work, 'repo');
  const otherRepo = join(work, 'other-repo');
  const stateDir = join(work, 'state');
  const triesDir = join(stateDir, 'tries');
  const callsDir = join(stateDir, 'calls');
  const fakeClient = join(work, 'fake-client');
  mkdirSync(repo, { recursive: true });
  mkdirSync(otherRepo, { recursive: true });
  mkdirSync(triesDir, { recursive: true });
  mkdirSync(callsDir, { recursive: true });
  mkdirSync(join(fakeClient, 'src', 'runtime'), { recursive: true });

  const realRepo = realpathSync(repo);
  const realOtherRepo = realpathSync(otherRepo);
  const sessionId = '11111111-1111-4111-8111-111111111111';
  const descriptorPath = join(triesDir, `${sessionId}.door.json`);
  const lastPath = join(triesDir, `${sessionId}.last.json`);
  const ctxPath = join(work, 'shell-ctx.json');
  const markerPath = join(work, 'door.marker');
  writeFileSync(markerPath, '');

  writeFileSync(descriptorPath, JSON.stringify({
    version: 1,
    root: realRepo,
    sessionId,
    prompt: 'prompts/hanoi.prompt.md',
    stateDir,
  }));
  writeFileSync(ctxPath, JSON.stringify({
    enabled: true,
    host_executable: '/fake/bin/pdd',
    root: realRepo,
    interactive: true,
    model: 'selected',
    effort: 'high',
    revisions: {
      'prompts/hanoi.prompt.md': 'rev-hanoi-1',
      'prompts/rules.prompt.md': 'rev-rules-1',
      'prompts/ready.prompt.md': 'rev-ready-1',
    },
    door_marker_path: markerPath,
  }));

  const writeSettledCall = ({ callId, invocationId, actionId, exitCode = 0, state = 'passed', replayed = false, callChain = undefined, metaRoot = realRepo }) => {
    writeFileSync(lastPath, JSON.stringify({
      state: state === 'passed' ? 'confirmed' : 'unknown',
      invocationId,
      id: callId,
    }));
    writeFileSync(join(callsDir, `${callId}.json`), JSON.stringify({
      id: callId,
      command: 'call',
      state,
      result: {
        program_result: { stdout: 'ok\n', stderr: '', exit_code: exitCode },
        report: {
          action_id: actionId,
          replayed,
          ...(callChain ? { call_chain: callChain } : {}),
        },
      },
    }));
    writeFileSync(join(callsDir, `${callId}.meta.json`), JSON.stringify({
      id: callId,
      root: metaRoot,
      session_id: sessionId,
    }));
  };

  const baseEnv = { ...process.env, PDD_JIT_SHELL_CONTEXT: ctxPath };

  // 1. Two distinct real moves with IDENTICAL arguments produce distinct deterministic action run IDs.
  const pre1 = readPreShimCallState(descriptorPath);
  writeSettledCall({ callId: 'call-1', invocationId: 'inv-1', actionId: 'act-1' });
  const obs1 = buildShellCommandObservation({
    descriptorPath,
    exitCode: 0,
    env: baseEnv,
    preState: pre1,
    observedRequestIds: ['call-1'],
  });
  assert.ok(obs1, 'first settled command should produce observation');
  assert.equal(obs1.payload.run_id, `shell:${sessionId}:action:act-1`);
  assert.deepEqual(obs1.payload.owners, { 'prompts/hanoi.prompt.md': 'rev-hanoi-1' });
  assert.equal(obs1.payload.model, 'selected');
  assert.equal(obs1.payload.effort, 'high');
  assert.equal(obs1.payload.interactive, true);

  const pre2 = readPreShimCallState(descriptorPath);
  writeSettledCall({
    callId: 'call-2',
    invocationId: 'inv-2',
    actionId: 'act-2',
    callChain: [
      { prompt: 'prompts/rules.prompt.md', route: 'interpreter' },
      { prompt: 'prompts/ready.prompt.md', route: 'local' },
      { prompt: 'prompts/unpinned.prompt.md', route: 'interpreter' },
    ],
  });
  const obs2 = buildShellCommandObservation({
    descriptorPath,
    exitCode: 0,
    env: baseEnv,
    preState: pre2,
    observedRequestIds: ['call-2'],
  });
  assert.ok(obs2, 'second settled command with identical args must also produce observation');
  assert.equal(obs2.payload.run_id, `shell:${sessionId}:action:act-2`);
  assert.notEqual(obs2.payload.run_id, obs1.payload.run_id);
  assert.deepEqual(obs2.payload.owners, {
    'prompts/hanoi.prompt.md': 'rev-hanoi-1',
    'prompts/rules.prompt.md': 'rev-rules-1',
  });

  // 2. Stale/duplicate invocation without a new request ID is ignored.
  const preStale = readPreShimCallState(descriptorPath);
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: baseEnv,
      preState: preStale,
      observedRequestIds: ['call-2'],
    }),
    null,
  );
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: baseEnv,
      preState: pre2,
      observedRequestIds: ['other-call'],
    }),
    null,
  );

  // 3. Non-zero exit, refused/non-passed state, and replayed responses are strictly excluded.
  for (const exitCode of [1, 2, 125, 130]) {
    assert.equal(
      buildShellCommandObservation({ descriptorPath, exitCode, env: baseEnv, preState: pre2, observedRequestIds: ['call-2'] }),
      null,
    );
  }
  const preReplay = readPreShimCallState(descriptorPath);
  writeSettledCall({ callId: 'call-replay', invocationId: 'inv-replay', actionId: 'act-replay', replayed: true });
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: baseEnv,
      preState: preReplay,
      observedRequestIds: ['call-replay'],
    }),
    null,
  );
  const preRefused = readPreShimCallState(descriptorPath);
  writeSettledCall({ callId: 'call-refused', invocationId: 'inv-refused', actionId: 'act-refused', state: 'refused' });
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: baseEnv,
      preState: preRefused,
      observedRequestIds: ['call-refused'],
    }),
    null,
  );

  // 4. Opt-out / verify env vars and cross-repo / symlinked context files fail closed.
  const preValid = readPreShimCallState(descriptorPath);
  writeSettledCall({ callId: 'call-3', invocationId: 'inv-3', actionId: 'act-3' });
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: { ...baseEnv, PDD_JIT_SHELL_DISABLED: '1' },
      preState: preValid,
      observedRequestIds: ['call-3'],
    }),
    null,
  );
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: { ...baseEnv, PDD_JIT_VERIFY: '1' },
      preState: preValid,
      observedRequestIds: ['call-3'],
    }),
    null,
  );
  const otherCtxPath = join(work, 'other-ctx.json');
  writeFileSync(otherCtxPath, JSON.stringify({
    enabled: true,
    host_executable: '/fake/bin/pdd',
    root: realOtherRepo,
    revisions: { 'prompts/hanoi.prompt.md': 'rev-hanoi-1' },
  }));
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: { ...process.env, PDD_JIT_SHELL_CONTEXT: otherCtxPath },
      preState: preValid,
      observedRequestIds: ['call-3'],
    }),
    null,
  );

  // 4b. Hostile path-traversal callId in tampered last.json fails closed.
  const preTrav = readPreShimCallState(descriptorPath);
  writeFileSync(lastPath, JSON.stringify({ state: 'confirmed', invocationId: 'inv-trav', id: '../escape' }));
  assert.equal(
    buildShellCommandObservation({
      descriptorPath,
      exitCode: 0,
      env: baseEnv,
      preState: preTrav,
      observedRequestIds: ['../escape'],
    }),
    null,
  );

  // 5. End-to-end runShim with injected mock client + spy spawnSync verifies fail-open reporting
  //    and verifies PDD_JIT_SHELL_* env vars are stripped before calling host pdd.
  writeFileSync(
    join(fakeClient, 'package.json'),
    JSON.stringify({ name: '@promptdriven/runtime-client', version: '2.6.5', type: 'module' }),
  );
  writeFileSync(join(fakeClient, 'src', 'index.mjs'), 'export * from "./runtime/index.mjs";\n');
  writeFileSync(
    join(fakeClient, 'src', 'runtime', 'index.mjs'),
    `import { writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
export async function runShim(descPath, argv, ports) {
  const mode = argv[0];
  const callId = mode === 'fail' ? 'call-fail-shim' : 'call-ok-shim';
  ports.onDoorRequest?.(callId);
  const triesDir = dirname(descPath);
  const stateDir = dirname(triesDir);
  writeFileSync(join(triesDir, '${sessionId}.last.json'), JSON.stringify({
    state: mode === 'fail' ? 'unknown' : 'confirmed',
    invocationId: 'inv-' + callId,
    id: callId,
  }));
  writeFileSync(join(stateDir, 'calls', callId + '.json'), JSON.stringify({
    id: callId,
    command: 'call',
    state: mode === 'fail' ? 'failed' : 'passed',
    result: {
      program_result: { stdout: 'moved\\n', stderr: '', exit_code: mode === 'fail' ? 1 : 0 },
      report: { action_id: 'act-' + callId, replayed: false },
    },
  }));
  return mode === 'fail' ? 1 : 0;
}
`,
  );

  const spawned = [];
  const spySpawn = (bin, args, opts) => {
    spawned.push({ bin, args, input: JSON.parse(opts.input), env: opts.env });
    return { status: 0 };
  };
  const okCode = await runShim(descriptorPath, ['move', 'A', 'C'], {
    env: { ...baseEnv, PDD_RUNTIME_CLIENT_PATH: fakeClient },
    shellObserveSpawnSync: spySpawn,
  });
  assert.equal(okCode, 0);
  assert.equal(spawned.length, 1);
  assert.equal(spawned[0].bin, '/fake/bin/pdd');
  assert.deepEqual(spawned[0].args, ['__pdd-jit-shell-observe']);
  assert.equal(spawned[0].input.run_id, `shell:${sessionId}:action:act-call-ok-shim`);
  assert.equal(spawned[0].env.PDD_JIT_SHELL_CONTEXT, undefined);
  assert.equal(spawned[0].env.PDD_JIT_SHELL_DISABLED, undefined);
  assert.equal(readFileSync(markerPath, 'utf8'), 'shell-command\n');

  const failCode = await runShim(descriptorPath, ['fail'], {
    env: { ...baseEnv, PDD_RUNTIME_CLIENT_PATH: fakeClient },
    shellObserveSpawnSync: spySpawn,
  });
  assert.equal(failCode, 1);
  assert.equal(spawned.length, 1, 'failed command must not invoke observer');

  // Observer throwing must still fail-open and preserve exitCode 0.
  writeSettledCall({ callId: 'call-throw-prior', invocationId: 'inv-prior', actionId: 'act-prior' });
  const failOpenCode = await runShim(descriptorPath, ['move', 'A', 'B'], {
    env: { ...baseEnv, PDD_RUNTIME_CLIENT_PATH: fakeClient },
    shellObserveSpawnSync: () => { throw new Error('boom'); },
  });
  assert.equal(failOpenCode, 0);
  assert.deepEqual(extractExecutedOwners({ prompt: 'prompts/hanoi.prompt.md' }, null, {}), {});
  assert.equal(reportCompletedShellCommand(null), false);
});

test('runtime-runner try wires private PDD_JIT_SHELL_CONTEXT, enforces PDD_JIT_SHELL_DISABLED on --no-jit, and marks CLI door stdout (#4449)', async t => {
  const workDir = makeTmp(t);
  const clientDir = join(workDir, 'fake-client');
  mkdirSync(join(clientDir, 'src', 'runtime'), { recursive: true });
  writeFileSync(
    join(clientDir, 'package.json'),
    JSON.stringify({ name: '@promptdriven/runtime-client', version: '2.6.5', type: 'module' }),
  );
  writeFileSync(join(clientDir, 'src', 'index.mjs'), 'export * from "./runtime/index.mjs";\n');
  writeFileSync(
    join(clientDir, 'src', 'runtime', 'index.mjs'),
    `import { readFileSync } from 'node:fs';
export async function runTry(_req, ports) {
  const ctxPath = ports.env?.PDD_JIT_SHELL_CONTEXT ?? null;
  const ctx = ctxPath ? JSON.parse(readFileSync(ctxPath, 'utf8')) : null;
  ports.stdout.write('Try is ready: hanoi\\n');
  ports.stdout.write(JSON.stringify({
    ctxPath,
    disabled: ports.env?.PDD_JIT_SHELL_DISABLED ?? null,
    ctx,
  }) + '\\n');
  return 0;
}
`,
  );
  const markerPath = join(workDir, 'cli-door.marker');
  writeFileSync(markerPath, '');
  const realWorkDir = realpathSync(workDir);

  const runTryWith = (payload) => spawnSync(process.execPath, [RUNNER_PATH, 'try'], {
    cwd: realWorkDir,
    encoding: 'utf8',
    timeout: 15000,
    env: {
      ...process.env,
      CI: '',
      PDD_RUNTIME_CLIENT_PATH: clientDir,
      PDD_RUNTIME_PAYLOAD: JSON.stringify({ cwd: realWorkDir, words: ['hanoi'], options: { '--shell': true }, ...payload }),
      PDD_NO_BACKGROUND_REFRESH: '1',
    },
  });

  const enabled = runTryWith({
    jit_shell: {
      enabled: true,
      host_executable: '/fake/pdd',
      root: realWorkDir,
      interactive: true,
      model: 'selected',
      effort: 'high',
      revisions: { 'prompts/hanoi.prompt.md': 'rev-1' },
      door_marker_path: markerPath,
    },
  });
  assert.equal(enabled.status, 0, enabled.stderr);
  const lines = enabled.stdout.trim().split('\n');
  const info = JSON.parse(lines[lines.length - 1]);
  assert.ok(info.ctxPath, 'enabled jit_shell should wire PDD_JIT_SHELL_CONTEXT');
  assert.equal(info.disabled, null);
  assert.equal(info.ctx.host_executable, '/fake/pdd');
  assert.deepEqual(info.ctx.revisions, { 'prompts/hanoi.prompt.md': 'rev-1' });
  assert.equal(existsSync(info.ctxPath), false, 'context temp file must be cleaned up on exit');
  assert.equal(readFileSync(markerPath, 'utf8'), 'cli-door\n', 'Try is ready stdout must mark CLI door');

  const noJit = runTryWith({
    options: { '--shell': true, '--no-jit': true },
    jit_shell: {
      enabled: true,
      host_executable: '/fake/pdd',
      root: realWorkDir,
      revisions: { 'prompts/hanoi.prompt.md': 'rev-1' },
    },
  });
  assert.equal(noJit.status, 0, noJit.stderr);
  const noJitLines = noJit.stdout.trim().split('\n');
  const noJitInfo = JSON.parse(noJitLines[noJitLines.length - 1]);
  assert.equal(noJitInfo.ctxPath, null, '--no-jit must omit PDD_JIT_SHELL_CONTEXT');
  assert.equal(noJitInfo.disabled, '1', '--no-jit must set PDD_JIT_SHELL_DISABLED=1');
});
