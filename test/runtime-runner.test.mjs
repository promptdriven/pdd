import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import {
  classifyInterpreterAccountError,
  compareSemver,
  createHintAwareFetch,
  extractServerHintFromHeaders,
  extractServerHintFromJson,
  installCompiledScenarioOverlay,
  INTERPRETER_ACCOUNT_HEADER,
  isHigherSemver,
  isInterpreterPostPath,
  parseSemver,
  refreshManagedRuntimeClient,
  resolveRuntimeClientLocation,
  validateInterpreterAccount,
} from '../runtime-jit/runtime-runner.mjs';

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

test('private interpreter account validation, JSON/multipart injection, and safe error classification', async () => {
  for (const bad of ['', ' \t ', 'alice\r\nbob', 'alice\0bob']) {
    assert.throws(() => validateInterpreterAccount(bad), err => err?.exitCode === 2);
  }
  assert.equal(validateInterpreterAccount(' work-codex '), 'work-codex');
  assert.equal(validateInterpreterAccount('bob+codex'), 'bob+codex');
  assert.equal(isInterpreterPostPath('/v1/check'), true);
  assert.equal(isInterpreterPostPath('/v1/lint'), true);
  assert.equal(isInterpreterPostPath('/v1/try'), true);
  assert.equal(isInterpreterPostPath('/v1/try/s1/call'), true);
  assert.equal(isInterpreterPostPath('/v1/try/s1/reopen'), true);
  assert.equal(isInterpreterPostPath('/v1/try/s1/screen/api/act'), true);
  assert.equal(isInterpreterPostPath('/v1/blobs'), false);
  assert.equal(isInterpreterPostPath('/v1/trees'), false);

  const errorCases = [
    [409, 'reauth_required', 'pdd accounts add --provider codex --label work-codex --replace'],
    [429, 'usage_limit_reached', 'Try again after 2030-01-02T03:04:05Z'],
    [409, 'account_paused', 'is paused'],
    [403, 'interpreter_disabled', 'is disabled'],
    [404, 'not_found', 'is inaccessible'],
    [403, 'access_denied', 'is inaccessible'],
    [409, 'ambiguous_account_label', 'Multiple accessible Codex accounts'],
  ];

  // JSON POST preserves nested input.interpreter_account and translates structured errors safely.
  const seen = [];
  let idx = 0;
  const fetchWithAccount = createHintAwareFetch({
    activeVersion: '2.2.0',
    env: { PDD_INTERPRETER_ACCOUNT: ' work-codex ' },
    baseFetch: async (url, init) => {
      const headers = new Headers(init?.headers);
      seen.push({
        url: String(url),
        header: headers.get(INTERPRETER_ACCOUNT_HEADER),
        body: init?.body,
      });
      const entry = errorCases[idx++];
      if (entry) {
        const [status, code] = entry;
        return new Response(JSON.stringify({
          detail: {
            error: {
              code,
              message: 'credential-from-server-message',
              cooling_until: '2030-01-02T03:04:05Z',
            },
          },
        }), { status, headers: { 'content-type': 'application/json' } });
      }
      return new Response(JSON.stringify({ ok: true }), {
        status: 200,
        headers: { 'content-type': 'application/json' },
      });
    },
  });

  const payload = JSON.stringify({ input: { interpreter_account: 'program argument' } });
  for (const [, code, expectedText] of errorCases) {
    const res = await fetchWithAccount('https://runtime.promptdriven.ai/v1/try/session-1/call', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: payload,
    });
    assert.equal(res.status, 403);
    const body = await res.json();
    assert.equal(body.error.code, 'no-cloud-access');
    assert.equal(body.error.interpreter_account_code, code);
    assert.ok(body.error.message.includes(expectedText), body.error.message);
    assert.ok(!body.error.message.includes('credential-from-server-message'));
  }

  for (const record of seen) {
    assert.equal(record.header, 'work-codex');
    assert.deepEqual(JSON.parse(record.body), {
      interpreter_account: 'work-codex',
      input: { interpreter_account: 'program argument' },
    });
  }

  // Multipart FormData POST injects interpreter_account into the request JSON part.
  const form = new FormData();
  form.set('request', new Blob([JSON.stringify({ requestId: 'r1' })], { type: 'application/json' }), 'request.json');
  form.set('source', new Blob(['tar-bytes'], { type: 'application/x-tar' }), 'source.tar');
  const mpRes = await fetchWithAccount('https://runtime.promptdriven.ai/v1/check', {
    method: 'POST',
    body: form,
  });
  assert.equal(mpRes.status, 200);
  const mpRecord = seen.at(-1);
  assert.equal(mpRecord.header, 'work-codex');
  const mpText = Buffer.from(mpRecord.body).toString('utf8');
  assert.ok(mpText.includes('"interpreter_account":"work-codex"'), mpText);
  assert.ok(mpText.includes('tar-bytes'), mpText);

  // Without selection, omit header and leave JSON body untouched.
  const seenDefault = [];
  const defaultFetch = createHintAwareFetch({
    activeVersion: '2.2.0',
    env: {},
    baseFetch: async (_url, init) => {
      seenDefault.push({
        header: new Headers(init?.headers).get(INTERPRETER_ACCOUNT_HEADER),
        body: init?.body,
      });
      return new Response(JSON.stringify({ ok: true }), { status: 200 });
    },
  });
  await defaultFetch('https://runtime.promptdriven.ai/v1/try/session-1/call', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: payload,
  });
  assert.equal(seenDefault[0].header, null);
  assert.equal(seenDefault[0].body, payload);

  // Shell quoting for labels with spaces or apostrophes in reauth_required guidance.
  const quoted = classifyInterpreterAccountError("bob's work", 409, { error: { code: 'reauth_required' } });
  assert.ok(quoted.message.includes("--label 'bob'\\''s work' --replace"), quoted.message);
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
