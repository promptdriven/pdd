import assert from 'node:assert/strict';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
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
