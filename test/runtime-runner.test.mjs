import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  buildHostPorts,
  buildTarArchive,
  compareSemver,
  createHintAwareFetch,
  extractServerHintFromHeaders,
  extractServerHintFromJson,
  installCompiledScenarioOverlay,
  isExcludedPromptSvgPath,
  isHigherSemver,
  parseSemver,
  refreshManagedRuntimeClient,
  resolveRuntimeClientLocation,
  stripExcludedPromptSvgsFromCapture,
} from '../runtime-jit/runtime-runner.mjs';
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

test('createHintAwareFetch triggers detached background refresh only on strictly higher server hint', async t => {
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

  // Strictly higher JSON hint triggers non-blocking detached background refresh.
  const upgradeFetch = createHintAwareFetch({
    activeVersion: '2.2.0',
    env,
    baseFetch: async () => new Response(JSON.stringify({ ok: true, latest_runtime_client: '2.9.0' }), {
      status: 200,
      headers: { 'content-type': 'application/json' },
    }),
  });
  const res = await upgradeFetch('https://runtime.promptdriven.ai/v1/capacity');
  assert.equal((await res.json()).ok, true);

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
});

test('refreshManagedRuntimeClient fails open offline without breaking existing managed copy', t => {
  const work = makeTmp(t);
  const managedHome = join(work, 'managed');
  const existing = join(managedHome, 'current', 'node_modules', '@promptdriven', 'runtime-client');
  writeFakeClient(existing, '2.3.0');

  const failingNpm = join(work, 'fail-npm');
  writeFileSync(failingNpm, '#!/bin/sh\necho "ENOTFOUND registry.npmjs.org" >&2\nexit 1\n');
  chmodSync(failingNpm, 0o755);

  const outcome = refreshManagedRuntimeClient({
    env: { ...process.env, PDD_RUNTIME_CLIENT_HOME: managedHome, PDD_NPM_BIN: failingNpm },
  });
  assert.equal(outcome.ok, false);
  assert.equal(outcome.active?.version, '2.3.0');
  assert.equal(resolveRuntimeClientLocation({ PDD_RUNTIME_CLIENT_HOME: managedHome })?.version, '2.3.0');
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
  } finally {
    restore();
  }

  // Original Short-JSON file on disk is untouched and reads return rawShort again.
  assert.equal(readFileSync(scenarioPath, 'utf8'), rawShort);
});
const RUNNER_PATH = join(dirname(fileURLToPath(import.meta.url)), '..', 'runtime-jit', 'runtime-runner.mjs');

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

function runRunnerSubprocess(subcommand, { clientDir, payload, delayReadMs = 0, destroyStdoutOnFirstData = false }) {
  return new Promise((resolvePromise, rejectPromise) => {
    const child = spawn(process.execPath, [RUNNER_PATH, subcommand], {
      env: {
        ...process.env,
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
