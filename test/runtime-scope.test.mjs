import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import {
  accessSync,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readFileSync,
  rmSync,
  statSync,
  symlinkSync,
  writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  DEPRECATED_SOURCE_IGNORED_WARNING,
  DEPRECATED_SOURCE_WARNING,
  RuntimeScopeError,
  allowsUploadPath,
  assertCaptureAllowed,
  checkRegularNoSymlink,
  installIgnoredBindingsOverlay,
  installRuntimeScopeOverlay,
  loadRuntimeInclude,
  loadRuntimeUploadPolicy,
  parseRuntimeUploadPolicy,
  resolveRuntimeIncludeFromJson,
  validateUploadEntries,
  withRuntimeScopeFetchGuard,
} from '../runtime-jit/runtime-scope.mjs';
import {
  buildHostPorts,
  buildTarArchive,
  resolveRuntimeClientLocation,
} from '../runtime-jit/runtime-runner.mjs';
import { captureRepository } from '../runtime-jit/operations.mjs';

function makeTmp(t) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-runtime-scope-test-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function writeRel(root, rel, content) {
  const full = join(root, rel);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, content, 'utf8');
}

function initGit(root) {
  const res = spawnSync('git', ['init', '-q'], { cwd: root, encoding: 'utf8' });
  assert.equal(res.status, 0, res.stderr);
}

test('parseRuntimeUploadPolicy and allowsUploadPath enforce fail-closed rules', () => {
  const policy = parseRuntimeUploadPolicy(JSON.stringify({
    runtime: {
      root: 'runtime',
      upload_allowlist: ['runtime/prompts/**', 'runtime/tests/*.json'],
    },
  }));
  assert.equal(policy.configured, true);
  assert.equal(policy.root, 'runtime/');
  assert.deepEqual(policy.upload_allowlist, ['runtime/prompts/**', 'runtime/tests/*.json']);

  assert.deepEqual(allowsUploadPath(policy, 'runtime/prompts/app.prompt.md'), { allowed: true });
  assert.deepEqual(allowsUploadPath(policy, 'src/billing.py'), { allowed: false, reason: 'outside-runtime-root' });
  assert.deepEqual(allowsUploadPath(policy, 'runtime/notes/draft.md'), { allowed: false, reason: 'outside-upload-allowlist' });
  assert.deepEqual(allowsUploadPath(policy, 'runtime/.env'), { allowed: false, reason: 'protected-path' });
  assert.deepEqual(allowsUploadPath(policy, '.pdd/cache/test/run.json'), { allowed: false, reason: 'protected-path' });
  assert.deepEqual(allowsUploadPath(policy, 'runtime/prompts/app.prompt.svg'), { allowed: false, reason: 'protected-path' });
  assert.deepEqual(allowsUploadPath(policy, 'runtime/product/arch.arch.svg'), { allowed: false, reason: 'protected-path' });

  // Intersection with workspace allowed_paths
  const broad = parseRuntimeUploadPolicy(JSON.stringify({ runtime: { upload_allowlist: ['runtime/**'] } }));
  assert.deepEqual(allowsUploadPath(broad, 'runtime/prompts/a.prompt.md', ['runtime/prompts/']), { allowed: true });
  assert.deepEqual(
    allowsUploadPath(broad, 'runtime/tests/a.json', ['runtime/prompts/']),
    { allowed: false, reason: 'outside-workspace' },
  );

  for (const bad of [
    '{"runtime":{"allowlist":["runtime/**"]}}',
    '{"runtime":{"root":"../outside"}}',
    '{"runtime":{}}',
    '{"runtime":{"upload_allowlist":["runtime/../src/**"]}}',
    '{"runtime":{"upload_allowlist":[".git/**"]}}',
    '{"runtime":{"upload_allowlist":["a/*/*/*/*/*/*/*/*/*/*/*/*/*"]}}',
  ]) {
    assert.throws(
      () => parseRuntimeUploadPolicy(bad),
      err => err instanceof RuntimeScopeError && err.code === 'runtime-config-invalid' && err.exitCode === 4,
    );
  }
});

test('validateUploadEntries and checkRegularNoSymlink fail closed on symlinks and ancestors', t => {
  const root = makeTmp(t);
  writeRel(root, 'src/secret.py', 'SECRET=1\n');
  writeRel(root, 'runtime/prompts/app.prompt.md', '# App\n');
  symlinkSync(join(root, 'src/secret.py'), join(root, 'runtime/prompts/leak.prompt.md'));
  symlinkSync(join(root, 'src'), join(root, 'runtime/linked'));

  const policy = parseRuntimeUploadPolicy(JSON.stringify({
    runtime: { root: 'runtime', upload_allowlist: ['runtime/**'] },
  }));

  const validated = validateUploadEntries(policy, [
    { path: 'runtime/prompts/app.prompt.md', is_symlink: false, has_symlink_ancestor: false },
    { path: 'runtime/prompts/leak.prompt.md', is_symlink: true, has_symlink_ancestor: false },
  ]);
  assert.equal(validated.ok, false);
  assert.deepEqual(validated.allowed_paths, []);
  assert.deepEqual(validated.rejected, [{ path: 'runtime/prompts/leak.prompt.md', code: 'runtime-upload-symlink' }]);

  assert.deepEqual(checkRegularNoSymlink(root, 'runtime/prompts/app.prompt.md'), { exists: true });
  assert.throws(
    () => checkRegularNoSymlink(root, 'runtime/prompts/leak.prompt.md'),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );
  assert.throws(
    () => checkRegularNoSymlink(root, 'runtime/linked/secret.py'),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );

  // Symlinked pdd.json fails closed
  const ext = makeTmp(t);
  writeRel(ext, 'real.json', '{"runtime":{"root":"runtime"}}');
  symlinkSync(join(ext, 'real.json'), join(root, 'pdd.json'));
  assert.throws(
    () => loadRuntimeUploadPolicy(root),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-config-unsafe' && err.exitCode === 4,
  );
});

test('withRuntimeScopeFetchGuard blocks unallowlisted files, symlinks, and malformed uploads before network egress', async t => {
  const root = makeTmp(t);
  writeRel(root, 'runtime/prompts/app.prompt.md', '# App\n');
  writeRel(root, 'src/secret.py', 'SECRET=1\n');
  symlinkSync(join(root, 'src/secret.py'), join(root, 'runtime/prompts/leak.prompt.md'));

  const policy = parseRuntimeUploadPolicy(JSON.stringify({
    runtime: { root: 'runtime', upload_allowlist: ['runtime/prompts/**'] },
  }));

  let called = 0;
  const guarded = withRuntimeScopeFetchGuard(
    async () => { called += 1; return new Response('{}', { status: 200 }); },
    { root, policy },
  );

  // Allowed /v1/trees passes
  await guarded('https://runtime.promptdriven.ai/v1/trees', {
    method: 'POST',
    body: JSON.stringify({ source_sha256: 'abc', files: { 'runtime/prompts/app.prompt.md': '# App\n' } }),
  });
  assert.equal(called, 1);

  // Unallowlisted file in /v1/trees is blocked BEFORE fetchFn runs
  await assert.rejects(
    guarded('https://runtime.promptdriven.ai/v1/trees', {
      method: 'POST',
      body: JSON.stringify({ source_sha256: 'abc', files: { 'src/secret.py': 'SECRET=1\n' } }),
    }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-outside-allowlist' && err.exitCode === 4,
  );
  assert.equal(called, 1);

  // Symlink inside allowlist in /v1/sources tar is blocked BEFORE fetchFn runs
  const symlinkTar = buildTarArchive([{ path: 'runtime/prompts/leak.prompt.md', bytes: Buffer.from('SECRET=1\n') }]);
  await assert.rejects(
    guarded('https://runtime.promptdriven.ai/v1/sources', { method: 'POST', body: symlinkTar }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );
  assert.equal(called, 1);

  // Unallowlisted file in FormData /v1/check is blocked BEFORE fetchFn runs
  const badTar = buildTarArchive([{ path: 'src/secret.py', bytes: Buffer.from('SECRET=1\n') }]);
  const form = new FormData();
  form.set('source', new Blob([badTar]));
  await assert.rejects(
    guarded('https://runtime.promptdriven.ai/v1/check', { method: 'POST', body: form }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-outside-allowlist' && err.exitCode === 4,
  );
  assert.equal(called, 1);

  // Synthetic direct-program setup files are allowed ONLY when not on disk and entry_path is allowlisted
  const directTar = buildTarArchive([
    { path: 'runtime/prompts/app.prompt.md', bytes: Buffer.from('# App\n') },
    { path: 'user_stories/pdd-direct-program.md', bytes: Buffer.from('# Direct program setup\n\n## Acceptance criteria\n\n1. Generated CLI setup; not behavioral evidence.\n') },
    {
      path: 'test/pdd-direct-program.json',
      bytes: Buffer.from(JSON.stringify({
        story_path: 'user_stories/pdd-direct-program.md',
        steps: [{ step_id: 'direct-program', entry_path: 'runtime/prompts/app.prompt.md' }],
      })),
    },
  ]);
  await guarded('https://runtime.promptdriven.ai/v1/sources', { method: 'POST', body: directTar });
  assert.equal(called, 2);

  // assertCaptureAllowed blocks unallowlisted tar entries too
  assert.throws(
    () => assertCaptureAllowed(root, policy, null, { files: [{ path: 'src/secret.py' }], sources: [], tar: badTar }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-outside-allowlist',
  );
});

test('captureRepository and real runtime-client captureSource enforce pdd.json runtime scope and preserve pdd-bindings.json', async t => {
  const root = makeTmp(t);
  initGit(root);
  writeRel(root, 'pdd.json', JSON.stringify({
    runtime: {
      root: 'runtime',
      upload_allowlist: [
        'runtime/prompts/**',
        'runtime/user_stories/**',
        'runtime/tests/**',
      ],
    },
  }));
  writeRel(root, 'src/billing.py', 'def charge(): return 1\n');
  writeRel(root, 'prompts/modules/billing.prompt.md', '# Billing\n\nPrivate.\n');
  writeRel(root, 'user_stories/internal.md', '# Internal\n\n## Acceptance criteria\n\n1. **ok** Private.\n');
  writeRel(root, 'tests/internal.json', JSON.stringify({
    entry_path: 'prompts/modules/billing.prompt.md',
    steps: [],
  }));
  writeRel(
    root,
    'runtime/prompts/app.prompt.md',
    '# App\n\nSee [billing](../../prompts/modules/billing.prompt.md).\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Ping\n\n### `ping`\n\n**Returns `ok: true`.**\n',
  );
  writeRel(
    root,
    'runtime/user_stories/app.md',
    '# Ping app\n\n## Acceptance criteria\n\n1. **ping-ok** Returns `ok: true`.\n',
  );
  writeRel(
    root,
    'runtime/tests/app.json',
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'runtime/user_stories/app.md',
      criteria: [{ id: 'AC1', text: '**ping-ok** Returns `ok: true`.' }],
      initial_world: {},
      steps: [{
        step_id: 's1',
        entry_path: 'runtime/prompts/app.prompt.md',
        operation: 'ping',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
      }],
    }),
  );
  writeRel(root, 'pdd-bindings.json', JSON.stringify({
    schema_version: 'pdd.bindings.v1',
    modules: [{
      module: 'src/billing.py',
      prompt: 'runtime/prompts/app.prompt.md',
      stories: ['runtime/user_stories/app.md'],
    }],
  }));

  // 1. Client JIT captureRepository only collects allowlisted runtime/ files
  const jitCapture = captureRepository(root);
  const jitPaths = jitCapture.sources.map(s => s.path).sort();
  assert.deepEqual(jitPaths, [
    'runtime/prompts/app.prompt.md',
    'runtime/tests/app.json',
    'runtime/user_stories/app.md',
  ]);

  // 2. Virtual pdd-workspace.json overlay never leaves any file in the repository
  const overlay = installRuntimeScopeOverlay(root);
  try {
    assert.equal(overlay.configured, true);
    const virtualDoc = JSON.parse(readFileSync(join(root, 'pdd-workspace.json'), 'utf8'));
    assert.deepEqual(virtualDoc.allowed_paths, [
      'runtime/prompts/app.prompt.md',
      'runtime/tests/app.json',
      'runtime/user_stories/app.md',
    ]);
  } finally {
    overlay.cleanup();
  }
  assert.equal(existsSync(join(root, 'pdd-workspace.json')), false);

  // 3. When real @promptdriven/runtime-client is available, test real runCheck --files + pdd-bindings.json coverage!
  const located = resolveRuntimeClientLocation(process.env);
  if (located) {
    const mod = await import(`file://${join(located.dir, 'src', 'runtime', 'index.mjs')}`);
    const scopeOverlay = installRuntimeScopeOverlay(root);
    try {
      let stdout = '';
      let stderr = '';
      const ports = {
        ...buildHostPorts({
          env: process.env,
          activeVersion: located.version,
          runtimeMod: mod,
          payloadCwd: root,
          runtimeScope: { ...scopeOverlay, root },
        }),
        stdout: { isTTY: false, write: chunk => { stdout += String(chunk); return true; } },
        stderr: { isTTY: false, write: chunk => { stderr += String(chunk); return true; } },
      };
      const code = await mod.runCheck({ cwd: root, words: [], options: { '--files': true, '--json': true } }, ports);
      assert.equal(code, 0, `runCheck --files failed: stdout=${stdout}\nstderr=${stderr}`);
      const report = JSON.parse(stdout);
      const uploadedPaths = (report.files ?? []).map(f => typeof f === 'string' ? f : f.path).sort();
      assert.deepEqual(uploadedPaths, [
        'runtime/prompts/app.prompt.md',
        'runtime/tests/app.json',
        'runtime/user_stories/app.md',
      ]);
      // Binding coverage at repo root is preserved!
      assert.equal(report.coverage?.available, true, JSON.stringify(report.coverage));
      assert.equal(report.coverage?.bound, 1, JSON.stringify(report.coverage));
    } finally {
      scopeOverlay.cleanup();
    }

    // 4. Adding a ## Dependencies link to an unallowlisted file fails closed (exit 4)
    writeRel(
      root,
      'runtime/prompts/app.prompt.md',
      '# App\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n## Dependencies\n\n- [secret](../../src/billing.py)\n\n</details>\n\n## Ping\n\n### `ping`\n\n**Returns `ok: true`.**\n',
    );
    const scopeOverlay2 = installRuntimeScopeOverlay(root);
    try {
      let stdout = '';
      let stderr = '';
      const ports = {
        ...buildHostPorts({
          env: process.env,
          activeVersion: located.version,
          runtimeMod: mod,
          payloadCwd: root,
          runtimeScope: { ...scopeOverlay2, root },
        }),
        stdout: { isTTY: false, write: chunk => { stdout += String(chunk); return true; } },
        stderr: { isTTY: false, write: chunk => { stderr += String(chunk); return true; } },
      };
      const code = await mod.runCheck({ cwd: root, words: [], options: { '--files': true } }, ports);
      assert.equal(code, 4, `expected exit 4 for unallowlisted dependency; stdout=${stdout}\nstderr=${stderr}`);
    } finally {
      scopeOverlay2.cleanup();
    }
  }

  // 5. A symlink inside an allowlisted directory fails closed in both overlay and Client JIT capture
  symlinkSync(join(root, 'src/billing.py'), join(root, 'runtime/prompts/escape.prompt.md'));
  assert.throws(
    () => installRuntimeScopeOverlay(root),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );
  assert.throws(
    () => captureRepository(root),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );
});

test('runtime.include replaces pdd-source.json via virtual overlay with backward-compatible fallback and warnings', async t => {
  const root = makeTmp(t);
  initGit(root);
  writeRel(
    root,
    'prompts/app.prompt.md',
    '# App\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Ping\n\n### `ping`\n\n**Returns `ok: true`.**\n',
  );
  writeRel(
    root,
    'user_stories/app.md',
    '# Ping app\n\n## Acceptance criteria\n\n1. **ping-ok** Returns `ok: true`.\n',
  );
  writeRel(
    root,
    'tests/app.json',
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/app.md',
      criteria: [{ id: 'AC1', text: '**ping-ok** Returns `ok: true`.' }],
      initial_world: {},
      steps: [{
        step_id: 's1',
        entry_path: 'prompts/app.prompt.md',
        operation: 'ping',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
      }],
    }),
  );
  writeRel(root, 'docs/shared-policy.md', '# Policy\n');
  writeRel(root, 'data/menu.json', '{"items":["tea"]}\n');

  // 1. Standard repo without pdd.json or pdd-source.json: zero warnings, no overlay
  const nonePolicy = loadRuntimeUploadPolicy(root);
  assert.equal(nonePolicy.configured, false);
  assert.equal(nonePolicy.include, null);
  assert.deepEqual(loadRuntimeInclude(root, nonePolicy), { include: null, source: 'none', warning: null });

  // 2. Canonical pdd.json runtime.include (without root/upload_allowlist): virtual pdd-source.json, zero warnings, no disk mutation
  writeRel(root, 'pdd.json', JSON.stringify({
    runtime: { include: ['docs/shared-policy.md', 'data/menu.json'] },
  }));
  const incPolicy = loadRuntimeUploadPolicy(root);
  assert.equal(incPolicy.configured, false);
  assert.deepEqual(incPolicy.include, ['docs/shared-policy.md', 'data/menu.json']);
  assert.deepEqual(resolveRuntimeIncludeFromJson(incPolicy, null), {
    include: ['docs/shared-policy.md', 'data/menu.json'],
    source: 'pdd.json',
    warning: null,
  });

  const warnings = [];
  const overlay = installRuntimeScopeOverlay(root, { onWarning: w => warnings.push(w) });
  try {
    assert.equal(overlay.configured, false);
    assert.equal(overlay.includeSource, 'pdd.json');
    assert.equal(overlay.deprecationWarning, null);
    assert.deepEqual(warnings, []);
    const virtualSource = JSON.parse(readFileSync(join(root, 'pdd-source.json'), 'utf8'));
    assert.deepEqual(virtualSource, { include: ['docs/shared-policy.md', 'data/menu.json'] });
  } finally {
    overlay.cleanup();
  }
  assert.equal(existsSync(join(root, 'pdd-source.json')), false);

  // Client JIT captureRepository captures included files too
  const jitPaths = captureRepository(root).sources.map(s => s.path).sort();
  assert.ok(jitPaths.includes('docs/shared-policy.md'), `expected docs/shared-policy.md in ${jitPaths}`);
  assert.ok(jitPaths.includes('data/menu.json'), `expected data/menu.json in ${jitPaths}`);

  // Real runtime-client runCheck --files includes runtime.include files without physical pdd-source.json!
  const located = resolveRuntimeClientLocation(process.env);
  if (located) {
    const mod = await import(`file://${join(located.dir, 'src', 'runtime', 'index.mjs')}`);
    const runFiles = async onWarn => {
      const ov = installRuntimeScopeOverlay(root, { onWarning: onWarn });
      try {
        let stdout = '';
        let stderr = '';
        const ports = {
          ...buildHostPorts({
            env: process.env,
            activeVersion: located.version,
            runtimeMod: mod,
            payloadCwd: root,
            runtimeScope: { ...ov, root },
          }),
          stdout: { isTTY: false, write: chunk => { stdout += String(chunk); return true; } },
          stderr: { isTTY: false, write: chunk => { stderr += String(chunk); return true; } },
        };
        const code = await mod.runCheck({ cwd: root, words: [], options: { '--files': true, '--json': true } }, ports);
        return { code, stdout, stderr, ov };
      } finally {
        ov.cleanup();
      }
    };

    const warnCanonical = [];
    const r1 = await runFiles(w => warnCanonical.push(w));
    assert.equal(r1.code, 0, `canonical runtime.include failed: ${r1.stdout}\n${r1.stderr}`);
    assert.deepEqual(warnCanonical, []);
    const files1 = (JSON.parse(r1.stdout).files ?? []).map(f => typeof f === 'string' ? f : f.path).sort();
    assert.ok(files1.includes('docs/shared-policy.md'), JSON.stringify(files1));
    assert.ok(files1.includes('data/menu.json'), JSON.stringify(files1));
    assert.equal(existsSync(join(root, 'pdd-source.json')), false);

    // 3. Both pdd.json runtime.include and pdd-source.json: pdd.json wins with deprecation warning
    writeRel(root, 'pdd-source.json', JSON.stringify({ include: ['docs/shared-policy.md'] }));
    writeRel(root, 'pdd.json', JSON.stringify({ runtime: { include: ['data/menu.json'] } }));
    const warnBoth = [];
    const r2 = await runFiles(w => warnBoth.push(w));
    assert.equal(r2.code, 0, `coexistence failed: ${r2.stdout}\n${r2.stderr}`);
    assert.deepEqual(warnBoth, [DEPRECATED_SOURCE_IGNORED_WARNING]);
    const files2 = (JSON.parse(r2.stdout).files ?? []).map(f => typeof f === 'string' ? f : f.path).sort();
    assert.ok(files2.includes('data/menu.json'), JSON.stringify(files2));
    assert.ok(!files2.includes('docs/shared-policy.md'), `pdd.json should win over pdd-source.json: ${files2}`);

    // 4. Legacy pdd-source.json only (no pdd.json): backward-compatible read + soft deprecation warning
    rmSync(join(root, 'pdd.json'));
    const warnLegacy = [];
    const r3 = await runFiles(w => warnLegacy.push(w));
    assert.equal(r3.code, 0, `legacy pdd-source.json failed: ${r3.stdout}\n${r3.stderr}`);
    assert.deepEqual(warnLegacy, [DEPRECATED_SOURCE_WARNING]);
    const files3 = (JSON.parse(r3.stdout).files ?? []).map(f => typeof f === 'string' ? f : f.path).sort();
    assert.ok(files3.includes('docs/shared-policy.md'), JSON.stringify(files3));
    assert.ok(!files3.includes('data/menu.json'), JSON.stringify(files3));
  }

  // 4b. Combined runtime.root + runtime.upload_allowlist + in-scope runtime.include happy path
  rmSync(join(root, 'pdd-source.json'), { force: true });
  writeRel(
    root,
    'runtime/prompts/app.prompt.md',
    '# App\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Ping\n\n### `ping`\n\n**Returns `ok: true`.**\n',
  );
  writeRel(
    root,
    'runtime/user_stories/app.md',
    '# Scoped ping\n\n## Acceptance criteria\n\n1. **ping-ok** Returns `ok: true`.\n',
  );
  writeRel(
    root,
    'runtime/tests/app.json',
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'runtime/user_stories/app.md',
      criteria: [{ id: 'AC1', text: '**ping-ok** Returns `ok: true`.' }],
      initial_world: {},
      steps: [{
        step_id: 's1',
        entry_path: 'runtime/prompts/app.prompt.md',
        operation: 'ping',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
      }],
    }),
  );
  writeRel(root, 'runtime/data/menu.json', '{"items":["chai"]}\n');
  writeRel(root, 'src/secret.py', 'PRIVATE = True\n');
  writeRel(root, 'pdd.json', JSON.stringify({
    runtime: {
      root: 'runtime',
      upload_allowlist: ['runtime/**'],
      include: ['runtime/data/menu.json'],
    },
  }));
  const scopedJitPaths = captureRepository(root).sources.map(s => s.path).sort();
  assert.ok(scopedJitPaths.includes('runtime/data/menu.json'), `expected runtime/data/menu.json in ${scopedJitPaths}`);
  assert.ok(!scopedJitPaths.includes('src/secret.py'), `src/secret.py must be excluded: ${scopedJitPaths}`);
  if (located) {
    const mod = await import(`file://${join(located.dir, 'src', 'runtime', 'index.mjs')}`);
    const warnScoped = [];
    const ov = installRuntimeScopeOverlay(root, { onWarning: w => warnScoped.push(w) });
    try {
      let stdout = '';
      let stderr = '';
      const ports = {
        ...buildHostPorts({
          env: process.env,
          activeVersion: located.version,
          runtimeMod: mod,
          payloadCwd: root,
          runtimeScope: { ...ov, root },
        }),
        stdout: { isTTY: false, write: chunk => { stdout += String(chunk); return true; } },
        stderr: { isTTY: false, write: chunk => { stderr += String(chunk); return true; } },
      };
      const code = await mod.runCheck({ cwd: root, words: [], options: { '--files': true, '--json': true } }, ports);
      assert.equal(code, 0, `combined scoped runtime.include failed: ${stdout}\n${stderr}`);
      assert.deepEqual(warnScoped, []);
      const filesScoped = (JSON.parse(stdout).files ?? []).map(f => typeof f === 'string' ? f : f.path).sort();
      assert.ok(filesScoped.includes('runtime/data/menu.json'), JSON.stringify(filesScoped));
      assert.ok(!filesScoped.includes('src/secret.py'), JSON.stringify(filesScoped));
      assert.ok(!filesScoped.includes('data/menu.json'), JSON.stringify(filesScoped));
    } finally {
      ov.cleanup();
    }
    assert.equal(existsSync(join(root, 'pdd-source.json')), false);
    assert.equal(existsSync(join(root, 'pdd-workspace.json')), false);
  }

  // 5. runtime.include combined with runtime.root/upload_allowlist rejects out-of-scope include fail-closed
  rmSync(join(root, 'pdd-source.json'), { force: true });
  writeRel(root, 'pdd.json', JSON.stringify({
    runtime: {
      root: 'runtime',
      upload_allowlist: ['runtime/**'],
      include: ['docs/shared-policy.md'],
    },
  }));
  assert.throws(
    () => installRuntimeScopeOverlay(root, { emitWarning: false }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-outside-allowlist' && err.exitCode === 4,
  );
  assert.throws(
    () => captureRepository(root),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-outside-allowlist' && err.exitCode === 4,
  );

  // 6. Unscoped (configured: false) runtime.include fails closed on symlinked file and symlinked ancestor
  const outside = makeTmp(t);
  writeRel(outside, 'secret.txt', 'SECRET=1\n');
  symlinkSync(join(outside, 'secret.txt'), join(root, 'data/leak.txt'));
  writeRel(root, 'pdd.json', JSON.stringify({ runtime: { include: ['data/leak.txt'] } }));
  assert.throws(
    () => installRuntimeScopeOverlay(root, { emitWarning: false }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );
  assert.throws(
    () => captureRepository(root),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );

  symlinkSync(outside, join(root, 'linked_dir'));
  writeRel(root, 'pdd.json', JSON.stringify({ runtime: { include: ['linked_dir/secret.txt'] } }));
  assert.throws(
    () => installRuntimeScopeOverlay(root, { emitWarning: false }),
    err => err instanceof RuntimeScopeError && err.code === 'runtime-upload-symlink' && err.exitCode === 4,
  );

  // 7. Invalid runtime.include patterns fail closed
  for (const bad of [
    '{"runtime":{"include":["../secret.txt"]}}',
    '{"runtime":{"include":["docs/*.md"]}}',
    '{"runtime":{"include":[".env"]}}',
    '{"runtime":{"include":["pdd-source.json"]}}',
    '{"runtime":{"include":["docs/"]}}',
  ]) {
    assert.throws(
      () => parseRuntimeUploadPolicy(bad),
      err => err instanceof RuntimeScopeError && err.code === 'runtime-config-invalid' && err.exitCode === 4,
    );
  }
});

test('installIgnoredBindingsOverlay hides leftover root pdd-bindings.json across fs/git/symlinks and stacks cleanly over runtime scope', t => {
  const root = makeTmp(t);
  initGit(root);
  writeRel(root, 'pdd-bindings.json', '{not-json');
  writeRel(root, 'prompts/app.prompt.md', '# App\n');
  spawnSync('git', ['add', '-A'], { cwd: root, encoding: 'utf8' });
  spawnSync('git', ['commit', '-q', '-m', 'seed'], { cwd: root, encoding: 'utf8' });

  const aliasParent = makeTmp(t);
  const rootAlias = join(aliasParent, 'repo-link');
  symlinkSync(root, rootAlias);

  const bindingsPath = join(root, 'pdd-bindings.json');
  const aliasBindingsPath = join(rootAlias, 'pdd-bindings.json');
  const promptPath = join(root, 'prompts/app.prompt.md');

  // Install after scope overlay so scopeOverlay.origIo stays raw.
  const scopeOverlay = installRuntimeScopeOverlay(root);
  const overlay = installIgnoredBindingsOverlay(root);
  try {
    // scopeOverlay.origIo retains raw disk access
    assert.equal(scopeOverlay.origIo.readFileSync(bindingsPath, 'utf8'), '{not-json');

    // String, URL, Buffer, and symlinked-root alias paths are all hidden
    for (const candidate of [
      bindingsPath,
      pathToFileURL(bindingsPath),
      Buffer.from(bindingsPath, 'utf8'),
      aliasBindingsPath,
    ]) {
      assert.equal(existsSync(candidate), false);
      assert.throws(() => accessSync(candidate), err => err?.code === 'ENOENT');
      assert.equal(lstatSync(candidate, { throwIfNoEntry: false }), undefined);
      assert.equal(statSync(candidate, { throwIfNoEntry: false }), undefined);
      assert.throws(() => lstatSync(candidate), err => err?.code === 'ENOENT');
      assert.throws(() => statSync(candidate), err => err?.code === 'ENOENT');
      assert.throws(() => openSync(candidate, 'r'), err => err?.code === 'ENOENT');
      assert.throws(() => readFileSync(candidate, 'utf8'), err => err?.code === 'ENOENT');
    }

    // git ls-files (-z and newline) drops root pdd-bindings.json while keeping prompts
    const nulList = spawnSync('git', ['ls-files', '-z'], { cwd: root, encoding: 'utf8' });
    assert.equal(nulList.status, 0);
    const nulEntries = nulList.stdout.split('\0').filter(Boolean);
    assert.ok(!nulEntries.includes('pdd-bindings.json'), JSON.stringify(nulEntries));
    assert.ok(nulEntries.includes('prompts/app.prompt.md'), JSON.stringify(nulEntries));

    const lineList = spawnSync('git', ['-c', 'core.fsmonitor=false', 'ls-files'], { cwd: root, encoding: 'utf8' });
    assert.equal(lineList.status, 0);
    const lineEntries = lineList.stdout.split('\n').filter(Boolean);
    assert.ok(!lineEntries.includes('pdd-bindings.json'), JSON.stringify(lineEntries));
    assert.ok(lineEntries.includes('prompts/app.prompt.md'), JSON.stringify(lineEntries));
    assert.equal(lineList.output[1], lineList.stdout);

    // Other files pass through untouched
    assert.equal(existsSync(promptPath), true);
    assert.equal(readFileSync(promptPath, 'utf8'), '# App\n');
  } finally {
    overlay.cleanup();
    scopeOverlay.cleanup();
  }

  // Cleanup restores both fs and git ls-files cleanly
  assert.equal(existsSync(bindingsPath), true);
  assert.equal(readFileSync(bindingsPath, 'utf8'), '{not-json');
  const afterList = spawnSync('git', ['ls-files', '-z'], { cwd: root, encoding: 'utf8' });
  assert.ok(afterList.stdout.split('\0').includes('pdd-bindings.json'));
});

test('runtime-runner capture-source succeeds on a tracked malformed pdd-bindings.json and omits it', t => {
  const located = resolveRuntimeClientLocation(process.env);
  if (!located) { t.skip('runtime-client not available'); return; }
  const root = makeTmp(t);
  initGit(root);
  writeRel(
    root,
    'prompts/app.prompt.md',
    '# App\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `ping` | `{}` | `{ ok: bool }` | — | — |\n\n</details>\n\n## Ping\n\n### `ping`\n\n**Returns `ok: true`.**\n',
  );
  writeRel(
    root,
    'user_stories/app.md',
    '# Ping app\n\n## Acceptance criteria\n\n1. **ping-ok** Returns `ok: true`.\n',
  );
  writeRel(
    root,
    'tests/app.json',
    JSON.stringify({
      schema_version: 'prompt-runtime.program-scenario.v1',
      story_path: 'user_stories/app.md',
      criteria: [{ id: 'AC1', text: '**ping-ok** Returns `ok: true`.' }],
      initial_world: {},
      steps: [{
        step_id: 's1',
        entry_path: 'prompts/app.prompt.md',
        operation: 'ping',
        input: {},
        checks: [{ criterion_id: 'AC1', target: 'result', path: '/ok', op: 'equals', value: true }],
      }],
    }),
  );
  writeRel(root, 'pdd-bindings.json', '{not-json');
  spawnSync('git', ['add', '-A'], { cwd: root, encoding: 'utf8' });
  spawnSync('git', ['commit', '-q', '-m', 'seed'], { cwd: root, encoding: 'utf8' });

  const runnerPath = resolve(dirname(fileURLToPath(import.meta.url)), '..', 'runtime-jit', 'runtime-runner.mjs');
  const res = spawnSync(process.execPath, [runnerPath, 'capture-source'], {
    cwd: root,
    encoding: 'utf8',
    env: {
      ...process.env,
      PDD_RUNTIME_CLIENT_PATH: located.dir,
      PDD_RUNTIME_PAYLOAD: JSON.stringify({ root, tests: ['tests/app.json'] }),
    },
  });
  assert.equal(res.status, 0, `capture-source failed: stdout=${res.stdout}\nstderr=${res.stderr}`);
  const out = JSON.parse(res.stdout);
  assert.ok(Array.isArray(out.files) && out.files.includes('tests/app.json'), res.stdout);
  assert.ok(out.files.includes('prompts/app.prompt.md'), res.stdout);
  assert.ok(!out.files.includes('pdd-bindings.json'), res.stdout);
});

test('installIgnoredBindingsOverlay tracks git -C effective cwd across single, chained, and symlinked -C flags', t => {
  const root = makeTmp(t);
  initGit(root);
  writeRel(root, 'pdd-bindings.json', '{root-bad');
  writeRel(root, 'prompts/app.prompt.md', '# App\n');
  writeRel(root, 'subdir/pdd-bindings.json', '{"sub":true}');
  writeRel(root, 'subdir/nested/pdd-bindings.json', '{"nested":true}');
  spawnSync('git', ['add', '-A'], { cwd: root, encoding: 'utf8' });
  spawnSync('git', ['commit', '-q', '-m', 'seed'], { cwd: root, encoding: 'utf8' });

  const subdir = join(root, 'subdir');
  const nested = join(subdir, 'nested');
  const dirLinkType = process.platform === 'win32' ? 'junction' : 'dir';
  symlinkSync(subdir, join(subdir, 'self-link'), dirLinkType);

  const overlay = installIgnoredBindingsOverlay(root);
  try {
    // git -C subdir ls-files must NOT hide subdir/pdd-bindings.json
    const subNewline = spawnSync('git', ['-C', 'subdir', 'ls-files'], { cwd: root, encoding: 'utf8' });
    assert.equal(subNewline.status, 0);
    const subEntries = subNewline.stdout.split('\n').filter(Boolean);
    assert.ok(subEntries.includes('pdd-bindings.json'), JSON.stringify(subEntries));
    assert.ok(subEntries.includes('nested/pdd-bindings.json'), JSON.stringify(subEntries));

    const subNul = spawnSync('git', ['-C', 'subdir', 'ls-files', '-z'], { cwd: root, encoding: 'utf8' });
    assert.equal(subNul.status, 0);
    assert.ok(subNul.stdout.split('\0').includes('pdd-bindings.json'));

    // git -C .. ls-files from subdir MUST hide root pdd-bindings.json while keeping subdir/pdd-bindings.json
    const parentNewline = spawnSync('git', ['-C', '..', 'ls-files'], { cwd: subdir, encoding: 'utf8' });
    assert.equal(parentNewline.status, 0);
    const parentEntries = parentNewline.stdout.split('\n').filter(Boolean);
    assert.ok(!parentEntries.includes('pdd-bindings.json'), JSON.stringify(parentEntries));
    assert.ok(parentEntries.includes('subdir/pdd-bindings.json'), JSON.stringify(parentEntries));
    assert.ok(parentEntries.includes('prompts/app.prompt.md'), JSON.stringify(parentEntries));

    const parentNul = spawnSync('git', ['-C', '..', 'ls-files', '-z'], { cwd: subdir, encoding: 'utf8' });
    assert.equal(parentNul.status, 0);
    const parentNulEntries = parentNul.stdout.split('\0').filter(Boolean);
    assert.ok(!parentNulEntries.includes('pdd-bindings.json'), JSON.stringify(parentNulEntries));
    assert.ok(parentNulEntries.includes('subdir/pdd-bindings.json'), JSON.stringify(parentNulEntries));

    // Binary Buffer stdout preserves raw bytes (e.g. non-UTF-8 POSIX filenames) when stripping pdd-bindings.json
    const rawBufRes = spawnSync('git', ['-C', '..', 'ls-files', '-z'], { cwd: subdir });
    assert.equal(rawBufRes.status, 0);
    assert.ok(Buffer.isBuffer(rawBufRes.stdout));
    assert.ok(!rawBufRes.stdout.toString('utf8').split('\0').includes('pdd-bindings.json'));
    assert.ok(rawBufRes.stdout.toString('utf8').split('\0').includes('prompts/app.prompt.md'));

    // Chained -C flags
    const chainedNested = spawnSync('git', ['-C', 'subdir', '-C', 'nested', 'ls-files'], { cwd: root, encoding: 'utf8' });
    assert.equal(chainedNested.status, 0);
    assert.ok(chainedNested.stdout.split('\n').includes('pdd-bindings.json'));

    const chainedBackToRoot = spawnSync('git', ['-C', 'subdir', '-C', '..', 'ls-files'], { cwd: root, encoding: 'utf8' });
    assert.equal(chainedBackToRoot.status, 0);
    const chainedRootEntries = chainedBackToRoot.stdout.split('\n').filter(Boolean);
    assert.ok(!chainedRootEntries.includes('pdd-bindings.json'), JSON.stringify(chainedRootEntries));
    assert.ok(chainedRootEntries.includes('subdir/pdd-bindings.json'), JSON.stringify(chainedRootEntries));

    const chainedUpTwo = spawnSync('git', ['-C', '..', '-C', '..', 'ls-files'], { cwd: nested, encoding: 'utf8' });
    assert.equal(chainedUpTwo.status, 0);
    const upTwoEntries = chainedUpTwo.stdout.split('\n').filter(Boolean);
    assert.ok(!upTwoEntries.includes('pdd-bindings.json'), JSON.stringify(upTwoEntries));
    assert.ok(upTwoEntries.includes('subdir/nested/pdd-bindings.json'), JSON.stringify(upTwoEntries));

    // Symlinked -C traversal to repo root (subdir/self-link -> subdir, then .. -> root)
    const symChained = spawnSync('git', ['-C', 'subdir/self-link', '-C', '..', 'ls-files'], { cwd: root, encoding: 'utf8' });
    assert.equal(symChained.status, 0);
    assert.ok(!symChained.stdout.split('\n').includes('pdd-bindings.json'));
    if (process.platform !== 'win32') {
      const symSingle = spawnSync('git', ['-C', 'subdir/self-link/..', 'ls-files'], { cwd: root, encoding: 'utf8' });
      assert.equal(symSingle.status, 0);
      assert.ok(!symSingle.stdout.split('\n').includes('pdd-bindings.json'));
    }
  } finally {
    overlay.cleanup();
  }

  // Cleanup restores root visibility from git -C .. ls-files
  const after = spawnSync('git', ['-C', '..', 'ls-files'], { cwd: subdir, encoding: 'utf8' });
  assert.ok(after.stdout.split('\n').includes('pdd-bindings.json'));
});

test('installIgnoredBindingsOverlay blocks symlink dot-dot traversal and normalizes case on win32', t => {
  const root = makeTmp(t);
  writeRel(root, 'pdd-bindings.json', '{root-bad');
  writeRel(root, 'sub/pdd-bindings.json', '{"sub":true}');
  const subDir = join(root, 'sub');
  const dirLinkType = process.platform === 'win32' ? 'junction' : 'dir';
  symlinkSync(subDir, join(subDir, 'link'), dirLinkType);

  const outside = makeTmp(t);
  writeRel(outside, 'pdd-bindings.json', '{"outside":true}');
  writeRel(outside, 'deep/keep.txt', 'ok');
  symlinkSync(join(outside, 'deep'), join(root, 'outside-link'), dirLinkType);

  const subBindings = join(root, 'sub/pdd-bindings.json');
  const subViaLink = join(root, 'sub', 'link', 'pdd-bindings.json');

  const overlay = installIgnoredBindingsOverlay(root);
  const prevCwd = process.cwd();
  try {
    if (process.platform !== 'win32') {
      // On POSIX, sub/link/../pdd-bindings.json resolves through sub/link -> sub -> .. -> root/pdd-bindings.json
      const traversalAbs = `${root}/sub/link/../pdd-bindings.json`;
      for (const candidate of [traversalAbs, Buffer.from(traversalAbs, 'utf8')]) {
        assert.equal(existsSync(candidate), false);
        assert.throws(() => accessSync(candidate), err => err?.code === 'ENOENT');
        assert.equal(lstatSync(candidate, { throwIfNoEntry: false }), undefined);
        assert.equal(statSync(candidate, { throwIfNoEntry: false }), undefined);
        assert.throws(() => openSync(candidate, 'r'), err => err?.code === 'ENOENT');
        assert.throws(() => readFileSync(candidate, 'utf8'), err => err?.code === 'ENOENT');
      }

      // Relative symlink traversal from repo root is also hidden
      process.chdir(root);
      assert.equal(existsSync('sub/link/../pdd-bindings.json'), false);
      assert.throws(() => readFileSync('sub/link/../pdd-bindings.json', 'utf8'), err => err?.code === 'ENOENT');

      // Outside-repo symlink traversal (realizes to outside/pdd-bindings.json, not root) remains visible
      const outsideViaLink = `${root}/outside-link/../pdd-bindings.json`;
      assert.equal(existsSync(outsideViaLink), true);
      assert.equal(readFileSync(outsideViaLink, 'utf8'), '{"outside":true}');
    }

    // Subdirectory pdd-bindings.json remains visible on all platforms
    assert.equal(existsSync(subBindings), true);
    assert.equal(readFileSync(subBindings, 'utf8'), '{"sub":true}');
    assert.equal(existsSync(subViaLink), true);
    assert.equal(readFileSync(subViaLink, 'utf8'), '{"sub":true}');
  } finally {
    process.chdir(prevCwd);
    overlay.cleanup();
  }

  if (process.platform !== 'win32') {
    assert.equal(readFileSync(`${root}/sub/link/../pdd-bindings.json`, 'utf8'), '{root-bad');
  }

  // Windows case-insensitive path matching with real positive pre-install and post-cleanup controls
  const mixedParent = makeTmp(t);
  const mixedRoot = join(mixedParent, 'MyRepo');
  const upperBindings = join(mixedRoot, 'PDD-BINDINGS.JSON');
  writeRel(mixedRoot, 'PDD-BINDINGS.JSON', '{upper-bad');
  writeRel(mixedRoot, 'prompts/app.prompt.md', '# App\n');
  assert.equal(existsSync(upperBindings), true);
  assert.equal(readFileSync(upperBindings, 'utf8'), '{upper-bad');
  const winOverlay = installIgnoredBindingsOverlay(mixedRoot, { platform: 'win32' });
  try {
    assert.equal(existsSync(upperBindings), false);
    assert.throws(() => readFileSync(upperBindings, 'utf8'), err => err?.code === 'ENOENT');
    assert.equal(existsSync(join(mixedRoot, 'prompts/app.prompt.md')), true);
  } finally {
    winOverlay.cleanup();
  }
  assert.equal(existsSync(upperBindings), true);
  assert.equal(readFileSync(upperBindings, 'utf8'), '{upper-bad');
});
