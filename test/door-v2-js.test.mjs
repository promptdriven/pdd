// Prompt: prompts/cli/code-space-jit.prompt.md

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { spawn, spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, realpathSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const pythonDoor = new URL('../node_modules/@promptdriven/runtime-client/src/runtime/door-v2.mjs', import.meta.url);
const host = fileURLToPath(new URL('../runtime-jit/door-v2-js.mjs', import.meta.url));
const call = (id, op = 'render') => ({ v: 'pdd.door.v2', id, call: { prompt: 'app.prompt.md', op, input: 9 } });
function run(t, frames, pythonSource) {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  writeFileSync(join(cwd, 'app.mjs'), `
    console.log('loading');
    let counter = 0;
    export function render() { console.error('noise'); return ++counter }
    export async function handle_event(input, ports) {
      const price = await ports.invoke('tax.prompt.md', 'price', input);
      return ports.call('sql.execute', { statement: 'save', params: [price] });
    }
    export function other() { throw Error('private data') }
  `);
  writeFileSync(join(cwd, 'app.py'), `
counter = 0
def dispatch(prompt, op, value, ports):
    global counter
    print("noise")
    if op == "render":
        counter += 1
        return counter
    price = ports.invoke("tax.prompt.md", "price", value)
    return ports.call("sql.execute", {"statement":"save","params":[price]})
  `);
  const result = spawnSync(pythonSource !== undefined ? 'python3' : process.execPath,
    pythonSource !== undefined ? ['-c', pythonSource, 'app'] : [host, 'app.mjs'], {
      cwd, encoding: 'utf8', timeout: 5000, input: frames.map(x => JSON.stringify(x) + '\n').join(''),
    });
  assert.ifError(result.error);
  return result;
}

for (const python of [false, true]) {
  test(`${python ? 'Python' : 'JS'} persists and forwards nested calls and parameterized actions`, async t => {
    if (python && !existsSync(pythonDoor)) return t.skip('runtime-client is not installed');
    const source = python ? (await import(pythonDoor)).pythonDoorRunnerSource() : undefined;
    if (python) assert.equal(typeof source, 'string');
    const prefix = python ? [] : [{ v: 'pdd.door.v2', setup: {} }];
    const result = run(t, [...prefix, call(1), call(2), call(3, 'handle_event'),
      { id: 3, invoke_result: 1000 }, { id: 3, reply: 'stored' }], source);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stderr, /noise/);
    const expectedPrefix = python ? [] : [{ v: 'pdd.door.v2', setup_ok: true }];
    assert.deepEqual(result.stdout.trim().split('\n').map(x => JSON.parse(x)), [
      ...expectedPrefix,
      { id: 1, result: 1 }, { id: 2, result: 2 },
      { id: 3, invoke: { prompt: 'tax.prompt.md', op: 'price', input: 9 } },
      { id: 3, port: { op: 'sql.execute', args: { statement: 'save', params: [1000] } } },
      { id: 3, result: 'stored' },
    ]);
  });
}

test('a program that waits for a prompt answers another call first', t => {
  const setup = { v: 'pdd.door.v2', setup: {} };
  const result = run(t, [setup, call(1), call(2, 'handle_event'), call(3), { id: 2, invoke_result: 1000 }, { id: 2, reply: 'stored' }]);
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(result.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: 1 },
    { id: 2, invoke: { prompt: 'tax.prompt.md', op: 'price', input: 9 } },
    { id: 3, result: 2 },
    { id: 2, port: { op: 'sql.execute', args: { statement: 'save', params: [1000] } } },
    { id: 2, result: 'stored' },
  ]);
});

test('call before setup, invalid IDs, duplicate calls and mismatched replies terminate the wire', t => {
  const setup = { v: 'pdd.door.v2', setup: {} };
  for (const frames of [
    [call(1)],
    [setup, call('1')],
    [setup, call(0)],
    [setup, call(2.3)],
    [setup, call(1), call(1)],
    [setup, call(1, 'handle_event'), { id: 2, invoke_result: 10 }],
  ]) {
    assert.equal(run(t, frames).status, 1);
  }
});

test('operation errors do not expose exception details', t => {
  const result = run(t, [{ v: 'pdd.door.v2', setup: {} }, call(1, 'other')]);
  assert.equal(result.status, 0, result.stderr);
  const out = result.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(out, [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, error: { code: 'door-application-error' } },
  ]);
});

test('setup frame pins file hashes, fixed clock, metadata and handles declared errors', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-setup-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'app.mjs');
  writeFileSync(appPath, `
    import { writeFileSync } from 'node:fs';
    const loadedAt = Date.now();
    const dateFnType = typeof Date();
    if (process.env.TOUCH_MARKER) writeFileSync(process.env.TOUCH_MARKER, 'executed');
    export async function inspect(_input, ports) {
      let caught = null;
      try {
        await ports.invoke('inventory.prompt.md', 'reserve', { sku: 'a' });
      } catch (err) {
        caught = { code: err.code, declared: err.declared, message: err.message, details: err.details };
      }
      return {
        file: ports.setup?.file,
        exportName: ports.setup?.export,
        params: ports.setup?.params,
        loadedAt,
        dateFnType,
        nowIso: new Date().toISOString(),
        nowMs: Date.now(),
        otherIso: new Date('2025-05-01T00:00:00Z').toISOString(),
        caught,
      };
    }
    export function failDeclared() {
      const err = new Error('No stock left');
      err.code = 'OUT_OF_STOCK';
      err.details = { sku: 'a' };
      throw err;
    }
  `);
  const appHash = createHash('sha256').update(readFileSync(appPath)).digest('hex');
  const setupFrame = {
    v: 'pdd.door.v2',
    setup: {
      file: 'app.mjs',
      export: 'inspect',
      params: ['cart', 'coupon'],
      imports: { './tax': 'tax.mjs' },
      substitutions: { './tax': { kind: 'prompt', prompt: 'tax.prompt.md' } },
      file_hashes: { 'app.mjs': appHash },
      fixed_time: '2026-01-15T12:00:00Z',
      record: true,
      declared_errors: ['OUT_OF_STOCK'],
    },
  };
  const frames = [
    setupFrame,
    { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'inspect', input: {} } },
    { id: 1, error: { code: 'OUT_OF_STOCK', declared: true, message: 'Out of stock', details: { sku: 'a' } } },
    { v: 'pdd.door.v2', id: 2, call: { prompt: 'app.prompt.md', op: 'failDeclared', input: {} } },
  ];
  const result = spawnSync(process.execPath, [host, appPath], {
    cwd, encoding: 'utf8', timeout: 5000, input: frames.map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stderr);
  const out = result.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
  assert.deepEqual(out[1], { id: 1, invoke: { prompt: 'inventory.prompt.md', op: 'reserve', input: { sku: 'a' } } });
  assert.deepEqual(out[2], {
    id: 1,
    result: {
      file: 'app.mjs',
      exportName: 'inspect',
      params: ['cart', 'coupon'],
      loadedAt: Date.parse('2026-01-15T12:00:00Z'),
      dateFnType: 'string',
      nowIso: '2026-01-15T12:00:00.000Z',
      nowMs: Date.parse('2026-01-15T12:00:00Z'),
      otherIso: '2025-05-01T00:00:00.000Z',
      caught: { code: 'OUT_OF_STOCK', declared: true, message: 'Out of stock', details: { sku: 'a' } },
    },
  });
  assert.deepEqual(out[3], {
    id: 2,
    error: { code: 'OUT_OF_STOCK', message: 'No stock left', details: { sku: 'a' } },
  });

  // Bad file hash returns door-hash-mismatch BEFORE importing/executing any module top-level code
  const markerPath = join(cwd, 'executed.marker');
  const badHashFrames = [
    { v: 'pdd.door.v2', setup: { file: 'app.mjs', file_hashes: { 'app.mjs': '0'.repeat(64) } } },
    { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'inspect', input: {} } },
  ];
  const badRes = spawnSync(process.execPath, [host, appPath], {
    cwd,
    env: { ...process.env, TOUCH_MARKER: markerPath },
    encoding: 'utf8',
    timeout: 5000,
    input: badHashFrames.map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.ifError(badRes.error);
  assert.equal(badRes.status, 0);
  assert.deepEqual(JSON.parse(badRes.stdout.trim()), { v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } });
  assert.equal(existsSync(markerPath), false, 'module must not execute before file_hashes verification');

  // Duplicate setup or setup after call terminates the wire with door-invalid-frame
  const plainSetup = { v: 'pdd.door.v2', setup: { file: 'app.mjs' } };
  for (const invalidSeq of [
    [plainSetup, plainSetup],
    [call(1, 'render'), plainSetup],
  ]) {
    const res = run(t, invalidSeq);
    assert.equal(res.status, 1);
  }
});

import { mkdirSync, symlinkSync } from 'node:fs';

test('file_hashes rejects absolute paths, .. escapes, symlink escapes, and unpinned module imports', t => {
  const outer = mkdtempSync(join(tmpdir(), 'pdd-door-contain-'));
  t.after(() => rmSync(outer, { recursive: true, force: true }));
  const root = join(outer, 'proj');
  mkdirSync(root);
  const outsidePath = join(outer, 'outside.mjs');
  const appPath = join(root, 'app.mjs');
  const otherPath = join(root, 'other.mjs');
  const markerPath = join(outer, 'imported.marker');
  writeFileSync(outsidePath, 'export const secret = "outside";\n');
  writeFileSync(appPath, `
    import { writeFileSync } from 'node:fs';
    if (process.env.TOUCH_MARKER) writeFileSync(process.env.TOUCH_MARKER, 'imported');
    export function ok() { return 'ok'; }
  `);
  writeFileSync(otherPath, 'export const x = 1;\n');
  const outsideHash = createHash('sha256').update(readFileSync(outsidePath)).digest('hex');
  const appHash = createHash('sha256').update(readFileSync(appPath)).digest('hex');
  const otherHash = createHash('sha256').update(readFileSync(otherPath)).digest('hex');

  const symlinkEscape = join(root, 'escape-link.mjs');
  symlinkSync(outsidePath, symlinkEscape);

  const cases = [
    // 1. Absolute path in file_hashes must be rejected (even with matching hash!)
    {
      label: 'absolute file_hashes path',
      target: appPath,
      setup: { file: 'app.mjs', file_hashes: { 'app.mjs': appHash, [outsidePath]: outsideHash } },
    },
    // 2. Relative .. traversal in file_hashes must be rejected
    {
      label: 'dotdot traversal in file_hashes',
      target: appPath,
      setup: { file: 'app.mjs', file_hashes: { 'app.mjs': appHash, '../outside.mjs': outsideHash } },
    },
    // 3. Relative symlink escaping root must be rejected
    {
      label: 'symlink escape in file_hashes',
      target: appPath,
      setup: { file: 'app.mjs', file_hashes: { 'app.mjs': appHash, 'escape-link.mjs': outsideHash } },
    },
    // 4. Verifying another file while importing an unpinned module must be rejected
    {
      label: 'unpinned imported module (no setup.file)',
      target: appPath,
      setup: { file_hashes: { 'other.mjs': otherHash } },
    },
    // 5. setup.file pointing to a different file than the CLI modulePath must be rejected
    {
      label: 'setup.file disagrees with imported module',
      target: appPath,
      setup: { file: 'other.mjs', file_hashes: { 'other.mjs': otherHash } },
    },
    // 6. Symlinked CLI modulePath escaping root must be rejected
    {
      label: 'symlinked modulePath escaping root',
      target: symlinkEscape,
      setup: { file_hashes: {} },
    },
  ];

  for (const tc of cases) {
    const res = spawnSync(process.execPath, [host, tc.target], {
      cwd: root,
      env: { ...process.env, TOUCH_MARKER: markerPath },
      encoding: 'utf8',
      timeout: 5000,
      input: JSON.stringify({ v: 'pdd.door.v2', setup: tc.setup }) + '\n',
    });
    assert.ifError(res.error);
    assert.equal(res.status, 0, `${tc.label}: stderr=${res.stderr}`);
    assert.deepEqual(
      JSON.parse(res.stdout.trim()),
      { v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } },
      tc.label,
    );
    assert.equal(existsSync(markerPath), false, `${tc.label}: module must not execute`);
  }

  // Valid relative symlink INSIDE root pointing to a pinned file INSIDE root succeeds
  const internalLink = join(root, 'alias.mjs');
  symlinkSync(appPath, internalLink);
  const okRes = spawnSync(process.execPath, [host, internalLink], {
    cwd: root,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { file: 'app.mjs', file_hashes: { 'app.mjs': appHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'ok', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.ifError(okRes.error);
  assert.equal(okRes.status, 0, okRes.stderr);
  const okOut = okRes.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(okOut, [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: 'ok' },
  ]);
});

test('undeclared filesystem and Node runtime exceptions never leak private paths or details to stdout', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-err-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'errors.mjs');
  writeFileSync(appPath, `
    import { readFileSync } from 'node:fs';
    export function fsLeak() {
      readFileSync('/private/home/alice/.ssh/id_ed25519_secret_test');
    }
    export function urlErr() {
      return new URL('not a valid url');
    }
    export async function rethrowUndeclared(_input, ports) {
      await ports.invoke('sub.prompt.md', 'boom', {});
    }
    export function undeclaredCustomCode() {
      const err = new Error('internal secret /etc/passwd');
      err.code = 'CUSTOM_INTERNAL_CRASH';
      err.details = { token: 'secret-token' };
      throw err;
    }
    export function domainNonJsonDetails() {
      const err = new Error('Quota reached');
      err.code = 'QUOTA_EXCEEDED';
      err.details = { bad: undefined, inf: Infinity };
      throw err;
    }
  `);

  const frames = [
    { v: 'pdd.door.v2', setup: { declared_errors: ['QUOTA_EXCEEDED'] } },
    { v: 'pdd.door.v2', id: 1, call: { prompt: 'errors.prompt.md', op: 'fsLeak', input: {} } },
    { v: 'pdd.door.v2', id: 2, call: { prompt: 'errors.prompt.md', op: 'urlErr', input: {} } },
    { v: 'pdd.door.v2', id: 3, call: { prompt: 'errors.prompt.md', op: 'rethrowUndeclared', input: {} } },
    { id: 3, error: { code: 'INTERNAL_SECRET', declared: false, message: 'secret /etc/shadow' } },
    { v: 'pdd.door.v2', id: 4, call: { prompt: 'errors.prompt.md', op: 'domainNonJsonDetails', input: {} } },
    { v: 'pdd.door.v2', id: 5, call: { prompt: 'errors.prompt.md', op: 'undeclaredCustomCode', input: {} } },
  ];

  const res = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: frames.map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.ifError(res.error);
  assert.equal(res.status, 0, res.stderr);
  assert.equal(res.stdout.includes('/private/home/alice'), false, 'filesystem path must never leak');
  assert.equal(res.stdout.includes('ENOENT'), false, 'POSIX errno code must never leak');
  assert.equal(res.stdout.includes('ERR_INVALID_URL'), false, 'Node ERR_* code must never leak');
  assert.equal(res.stdout.includes('/etc/shadow'), false, 'undeclared invoke message must never leak');
  assert.equal(res.stdout.includes('CUSTOM_INTERNAL_CRASH'), false, 'undeclared custom code must never leak');
  assert.equal(res.stdout.includes('secret-token'), false, 'undeclared custom details must never leak');

  const out = res.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(out, [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, error: { code: 'door-application-error' } },
    { id: 2, error: { code: 'door-application-error' } },
    { id: 3, invoke: { prompt: 'sub.prompt.md', op: 'boom', input: {} } },
    { id: 3, error: { code: 'door-application-error' } },
    { id: 4, error: { code: 'QUOTA_EXCEEDED', message: 'Quota reached' } },
    { id: 5, error: { code: 'door-application-error' } },
  ]);
});

test('setup.file cannot widen containment root to / or /tmp, and UTF-8 error messages truncate by byte length', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-widen-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'app.mjs');
  writeFileSync(appPath, `
    export function bigUtf8() {
      const err = new Error('🔥'.repeat(500));
      err.code = 'UTF8_LIMIT';
      throw err;
    }
  `);
  const appHash = createHash('sha256').update(readFileSync(appPath)).digest('hex');

  // Attempt to widen root all the way up to '/' by encoding the full path without leading '/'
  const relFromFsRoot = appPath.replace(/^\/+/, '');
  const widenRes = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: JSON.stringify({
      v: 'pdd.door.v2',
      setup: { file: relFromFsRoot, file_hashes: { [relFromFsRoot]: appHash } },
    }) + '\n',
  });
  assert.ifError(widenRes.error);
  assert.equal(widenRes.status, 0, widenRes.stderr);
  assert.deepEqual(
    JSON.parse(widenRes.stdout.trim()),
    { v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } },
  );

  // Multibyte UTF-8 error message truncates cleanly to <= 1024 UTF-8 bytes at code-point boundary
  const utf8Res = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { declared_errors: ['UTF8_LIMIT'] } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'bigUtf8', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.ifError(utf8Res.error);
  assert.equal(utf8Res.status, 0, utf8Res.stderr);
  const utf8Frames = utf8Res.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(utf8Frames[0], { v: 'pdd.door.v2', setup_ok: true });
  const frame = utf8Frames[1];
  assert.equal(frame.id, 1);
  assert.equal(frame.error.code, 'UTF8_LIMIT');
  assert.ok(Buffer.byteLength(frame.error.message, 'utf8') <= 1024);
  assert.equal(Buffer.byteLength(frame.error.message, 'utf8'), 1024); // 256 * 4-byte '🔥'
});

test('envelope id validation does not reject nested application data fields named id', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-nested-id-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'echo.mjs');
  writeFileSync(appPath, `export function echo(input) { return input; }\n`);
  // Raw JSON line contains nested `"id": 1e2` (non-canonical number text) inside `input`,
  // while envelope `id` is canonical safe integer `1`.
  const lines = '{"v":"pdd.door.v2","setup":{}}\n'
    + '{"v":"pdd.door.v2","id":1,"call":{"prompt":"echo.prompt.md","op":"echo","input":{"nested":{"id":1e2}}}}\n';
  const res = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: lines,
  });
  assert.ifError(res.error);
  assert.equal(res.status, 0, res.stderr);
  assert.deepEqual(
    res.stdout.trim().split('\n').map(x => JSON.parse(x)),
    [{ v: 'pdd.door.v2', setup_ok: true }, { id: 1, result: { nested: { id: 100 } } }],
  );
});

test('fixed JS clock covers Date.prototype.constructor, derived Date subclasses, and Intl.DateTimeFormat', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-clock-ext-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'clock_ext.mjs');
  writeFileSync(appPath, `
    class SubDate extends Date {}
    export function check() {
      const d = new Date();
      const sub = new SubDate();
      const fmt = new Intl.DateTimeFormat('en-US', {
        timeZone: 'UTC',
        year: 'numeric',
        month: '2-digit',
        day: '2-digit',
      });
      const detached = fmt.format;
      const parts = fmt.formatToParts();
      return {
        nowStable: Date.now === Date.now,
        ctorIso: new (d.constructor)().toISOString(),
        ctorNow: d.constructor.now(),
        subIso: sub.toISOString(),
        subIsSubDate: sub instanceof SubDate,
        subIsDate: sub instanceof Date,
        intlFormatted: fmt.format(),
        intlDetached: detached(),
        intlExplicit: fmt.format(Date.UTC(2020, 4, 1)),
        intlYearPart: parts.find(p => p.type === 'year')?.value,
      };
    }
  `);
  const frames = [
    { v: 'pdd.door.v2', setup: { fixed_time: '2026-01-15T12:00:00Z' } },
    { v: 'pdd.door.v2', id: 1, call: { prompt: 'clock.prompt.md', op: 'check', input: {} } },
  ];
  const res = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: frames.map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.ifError(res.error);
  assert.equal(res.status, 0, res.stderr);
  const out = res.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(out, [
    { v: 'pdd.door.v2', setup_ok: true },
    {
      id: 1,
      result: {
        nowStable: true,
        ctorIso: '2026-01-15T12:00:00.000Z',
        ctorNow: Date.parse('2026-01-15T12:00:00Z'),
        subIso: '2026-01-15T12:00:00.000Z',
        subIsSubDate: true,
        subIsDate: true,
        intlFormatted: '01/15/2026',
        intlDetached: '01/15/2026',
        intlExplicit: '05/01/2020',
        intlYearPart: '2026',
      },
    },
  ]);
});

test('pinned file_hashes load verified bytes atomically without re-reading modified disk files and honor --root', async t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-atomic-'));
  const outside = mkdtempSync(join(tmpdir(), 'pdd-door-outside-'));
  t.after(() => {
    rmSync(cwd, { recursive: true, force: true });
    rmSync(outside, { recursive: true, force: true });
  });
  const appPath = join(cwd, 'app.mjs');
  const helperPath = join(cwd, 'helper.mjs');
  const outsidePath = join(outside, 'secret.mjs');
  writeFileSync(helperPath, `export const revision = 'pinned-v1';\n`);
  writeFileSync(appPath, `
    export async function loadHelper() {
      const h = await import('./helper.mjs');
      return h.revision;
    }
  `);
  writeFileSync(outsidePath, `export const secret = true;\n`);
  const appHash = createHash('sha256').update(readFileSync(appPath)).digest('hex');
  const helperHash = createHash('sha256').update(readFileSync(helperPath)).digest('hex');

  // Interactive child: send setup -> wait for setup_ok -> tamper helper.mjs on disk -> send call!
  const child = spawn(process.execPath, [host, '--root', cwd, appPath], {
    cwd: outside, // deliberately run from outside cwd to prove --root is authoritative!
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  t.after(() => {
    if (!child.killed) child.kill('SIGKILL');
  });

  let stdoutBuf = '';
  const nextLine = () => new Promise((resolveLine, rejectLine) => {
    const check = () => {
      const idx = stdoutBuf.indexOf('\n');
      if (idx >= 0) {
        const line = stdoutBuf.slice(0, idx);
        stdoutBuf = stdoutBuf.slice(idx + 1);
        cleanup();
        resolveLine(JSON.parse(line));
      }
    };
    const onData = chunk => {
      stdoutBuf += chunk.toString('utf8');
      check();
    };
    const onExit = code => {
      cleanup();
      rejectLine(new Error(`child exited early: ${code}`));
    };
    const cleanup = () => {
      child.stdout.off('data', onData);
      child.off('exit', onExit);
    };
    child.stdout.on('data', onData);
    child.on('exit', onExit);
    check();
  });

  child.stdin.write(JSON.stringify({
    v: 'pdd.door.v2',
    setup: {
      file: 'app.mjs',
      file_hashes: { 'app.mjs': appHash, 'helper.mjs': helperHash },
    },
  }) + '\n');
  const ack = await nextLine();
  assert.deepEqual(ack, { v: 'pdd.door.v2', setup_ok: true });

  // Overwrite helper.mjs AFTER setup_ok and BEFORE dynamic import('./helper.mjs')!
  writeFileSync(helperPath, `export const revision = 'TAMPERED-v2';\n`);

  child.stdin.write(JSON.stringify({
    v: 'pdd.door.v2',
    id: 1,
    call: { prompt: 'app.prompt.md', op: 'loadHelper', input: {} },
  }) + '\n');
  const reply = await nextLine();
  assert.deepEqual(reply, { id: 1, result: 'pinned-v1' });
  child.stdin.end();
  const exitCode = await new Promise(r => child.on('exit', r));
  assert.equal(exitCode, 0);

  // Authoritative --root rejects a target module outside --root immediately.
  const badRoot = spawnSync(process.execPath, [host, '--root', cwd, outsidePath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: JSON.stringify({ v: 'pdd.door.v2', setup: {} }) + '\n',
  });
  assert.equal(badRoot.status, 1);
});

test('bounded JSON serializer rejects oversized output frames and drops oversized error details', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-json-bound-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'big.mjs');
  writeFileSync(appPath, `
    export function bigDetails() {
      const err = new Error('oversized details');
      err.code = 'BIG_DETAILS';
      err.details = { blob: 'x'.repeat(64 * 1024) };
      throw err;
    }
    export function bigResult() {
      return { payload: 'y'.repeat(300 * 1024) };
    }
  `);

  const detailsRes = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { declared_errors: ['BIG_DETAILS'] } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'big.prompt.md', op: 'bigDetails', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(detailsRes.status, 0, detailsRes.stderr);
  assert.deepEqual(
    detailsRes.stdout.trim().split('\n').map(x => JSON.parse(x)),
    [
      { v: 'pdd.door.v2', setup_ok: true },
      { id: 1, error: { code: 'BIG_DETAILS', message: 'oversized details' } },
    ],
  );

  const resultRes = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: {} },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'big.prompt.md', op: 'bigResult', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(resultRes.status, 1);
});

test('multibyte UTF-8 characters split across pipe chunk boundaries never corrupt', async t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-utf8-split-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'echo.mjs');
  writeFileSync(appPath, `export function echo(input) { return input; }\n`);

  const child = spawn(process.execPath, [host, appPath], {
    cwd,
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  t.after(() => {
    if (!child.killed) child.kill('SIGKILL');
  });

  const payloadText = 'café € 🔥 '.repeat(1200);
  const fullBytes = Buffer.from(
    JSON.stringify({ v: 'pdd.door.v2', setup: {} }) + '\n'
    + JSON.stringify({ v: 'pdd.door.v2', id: 1, call: { prompt: 'e.prompt.md', op: 'echo', input: payloadText } }) + '\n',
    'utf8',
  );

  let out = '';
  child.stdout.on('data', chunk => { out += chunk.toString('utf8'); });
  // Drip 1-byte and 3-byte slices across multibyte boundaries (splitting 2-, 3-, and 4-byte UTF-8 chars!).
  for (let i = 0; i < fullBytes.length; ) {
    const step = (i % 2 === 0) ? 1 : 3;
    child.stdin.write(fullBytes.subarray(i, Math.min(i + step, fullBytes.length)));
    i += step;
  }
  child.stdin.end();
  const code = await new Promise(r => child.on('exit', r));
  assert.equal(code, 0);
  const lines = out.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(lines[0], { v: 'pdd.door.v2', setup_ok: true });
  assert.equal(lines[1].id, 1);
  assert.equal(lines[1].result, payloadText);
  assert.equal(lines[1].result.includes('\uFFFD'), false);
});

test('undefined handler returns serialize as null, undefined object props are omitted, and invalid fixed_time fails closed', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-undef-clock-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const appPath = join(cwd, 'app.mjs');
  writeFileSync(appPath, `
    export function noop() {}
    export function sparse() { return { a: 1, b: undefined, nested: { ok: true, omit: undefined } }; }
  `);

  const res = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: {} },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'a.prompt.md', op: 'noop', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'a.prompt.md', op: 'sparse', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(res.status, 0, res.stderr);
  assert.deepEqual(res.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: null },
    { id: 2, result: { a: 1, nested: { ok: true } } },
  ]);

  // Reject non-RFC3339, date-only, nonzero-offset, leap-second, and impossible calendar dates in JS too.
  for (const badTs of [
    '2026-01-15',
    '2026-01-15 12:00:00Z',
    '2026-01-15T12:00:00+02:00',
    '2026-02-30T00:00:00Z',
    '2026-01-15T23:59:60Z',
  ]) {
    const bad = spawnSync(process.execPath, [host, appPath], {
      cwd,
      encoding: 'utf8',
      timeout: 5000,
      input: JSON.stringify({ v: 'pdd.door.v2', setup: { fixed_time: badTs } }) + '\n',
    });
    assert.equal(bad.status, 1, `expected fixed_time=${badTs} to be rejected`);
  }

  // Empty file_hashes: {} fails closed with door-hash-mismatch.
  const emptyHashes = spawnSync(process.execPath, [host, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: JSON.stringify({ v: 'pdd.door.v2', setup: { file_hashes: {} } }) + '\n',
  });
  assert.equal(emptyHashes.status, 0, emptyHashes.stderr);
  assert.deepEqual(JSON.parse(emptyHashes.stdout.trim()), {
    v: 'pdd.door.v2',
    error: { code: 'door-hash-mismatch' },
  });
});

test('module substitutions replace prompt and database imports live and pinned TypeScript modules load', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-sub-ts-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));

  // 1. Module substitutions for nonexistent ./tax (prompt) and ./db (database)
  const appPath = join(cwd, 'checkout.mjs');
  writeFileSync(appPath, `
    import tax from './tax';
    import db from './db';
    export async function buy(input) {
      const taxCents = await tax.compute({ amount: input.amount });
      const saved = await db.execute('save_order', [input.amount + taxCents]);
      return { total: input.amount + taxCents, saved };
    }
  `);
  const appHash = createHash('sha256').update(readFileSync(appPath)).digest('hex');
  const subRes = spawnSync(process.execPath, [host, '--root', cwd, appPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      {
        v: 'pdd.door.v2',
        setup: {
          file: 'checkout.mjs',
          file_hashes: { 'checkout.mjs': appHash },
          substitutions: {
            './tax': { kind: 'prompt', prompt: 'tax.prompt.md' },
            './db': { kind: 'database', resource: 'orders' },
          },
        },
      },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'checkout.prompt.md', op: 'buy', input: { amount: 1000 } } },
      { id: 1, invoke_result: 85 },
      { id: 1, reply: { affectedRows: 1 } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(subRes.status, 0, subRes.stderr);
  assert.deepEqual(subRes.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, invoke: { prompt: 'tax.prompt.md', op: 'compute', input: { amount: 1000 } } },
    { id: 1, port: { op: 'sql.execute', args: { resource: 'orders', statement: 'save_order', params: [1085] } } },
    { id: 1, result: { total: 1085, saved: { affectedRows: 1 } } },
  ]);

  // 2. Hash-pinned TypeScript (.ts) module preserves module-typescript format under Node 22 type stripping.
  const tsPath = join(cwd, 'typed.ts');
  writeFileSync(tsPath, `
    interface OrderInput { qty: number; price: number; }
    export function total(input: OrderInput): number {
      return input.qty * input.price;
    }
  `);
  const tsHash = createHash('sha256').update(readFileSync(tsPath)).digest('hex');
  const tsRes = spawnSync(process.execPath, [host, '--root', cwd, tsPath], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { file: 'typed.ts', file_hashes: { 'typed.ts': tsHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'typed.prompt.md', op: 'total', input: { qty: 3, price: 250 } } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(tsRes.status, 0, tsRes.stderr);
  assert.deepEqual(tsRes.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: 750 },
  ]);
});

test('round-6: symlink-swap lazy import blocked, unpinned file blocked, pinned CJS .js, year 0042, huge Buffer preflight, and strict envelope validation', async t => {
  const rootDir = mkdtempSync(join(tmpdir(), 'pdd-door-r6-'));
  const outsideDir = mkdtempSync(join(tmpdir(), 'pdd-door-r6-out-'));
  t.after(() => {
    rmSync(rootDir, { recursive: true, force: true });
    rmSync(outsideDir, { recursive: true, force: true });
  });

  // 1. Symlink swap of pinned file before lazy dynamic import must fail closed with door-hash-mismatch
  //    and NEVER execute attacker code (even if handler wraps import() in try/catch!).
  const markerPath = join(outsideDir, 'pwned.txt');
  const evilPath = join(outsideDir, 'evil.mjs');
  writeFileSync(evilPath, `
    import { writeFileSync } from 'node:fs';
    writeFileSync(${JSON.stringify(markerPath)}, 'executed');
    export const value = 'evil';
  `);
  const helperPath = join(rootDir, 'lazy_dep.mjs');
  writeFileSync(helperPath, `export const value = 'safe';\n`);
  const entryPath = join(rootDir, 'lazy_entry.mjs');
  writeFileSync(entryPath, `
    import { unlinkSync, symlinkSync } from 'node:fs';
    export async function swapAndImport() {
      unlinkSync(${JSON.stringify(helperPath)});
      symlinkSync(${JSON.stringify(evilPath)}, ${JSON.stringify(helperPath)});
      try {
        const mod = await import('./lazy_dep.mjs');
        return { loaded: mod.value };
      } catch {
        return { swallowed: true };
      }
    }
  `);
  const entryHash = createHash('sha256').update(readFileSync(entryPath)).digest('hex');
  const helperHash = createHash('sha256').update(readFileSync(helperPath)).digest('hex');
  const swapRes = spawnSync(process.execPath, [host, '--root', rootDir, entryPath], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { file: 'lazy_entry.mjs', file_hashes: { 'lazy_entry.mjs': entryHash, 'lazy_dep.mjs': helperHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'lazy.prompt.md', op: 'swapAndImport', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(existsSync(markerPath), false, 'symlink-swapped evil module must NEVER execute');
  const swapFrames = swapRes.stdout.trim().split('\n').filter(Boolean).map(x => JSON.parse(x));
  assert.deepEqual(swapFrames, [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, error: { code: 'door-hash-mismatch', declared: false } },
  ]);

  // 2. Unpinned transitive/lazy file: module import while file_hashes is active must fail closed.
  const unpinnedPath = join(rootDir, 'unpinned.mjs');
  writeFileSync(unpinnedPath, `export const secret = 'nope';\n`);
  const unpinnedEntry = join(rootDir, 'only_entry_pinned.mjs');
  writeFileSync(unpinnedEntry, `
    export async function loadUnpinned() {
      const m = await import('./unpinned.mjs');
      return m.secret;
    }
  `);
  const unpinnedEntryHash = createHash('sha256').update(readFileSync(unpinnedEntry)).digest('hex');
  const unpinnedRes = spawnSync(process.execPath, [host, '--root', rootDir, unpinnedEntry], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { file: 'only_entry_pinned.mjs', file_hashes: { 'only_entry_pinned.mjs': unpinnedEntryHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'unpinned.prompt.md', op: 'loadUnpinned', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.deepEqual(unpinnedRes.stdout.trim().split('\n').filter(Boolean).map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, error: { code: 'door-hash-mismatch', declared: false } },
  ]);

  // 3. Pinned ambiguous .js CommonJS module (no package.json "type") executes as CommonJS.
  const cjsDir = join(rootDir, 'cjs_pkg');
  mkdirSync(cjsDir, { recursive: true });
  const cjsPath = join(cjsDir, 'legacy.js');
  writeFileSync(cjsPath, `
    const path = require('node:path');
    module.exports = {
      joinName(input) { return path.posix.join(input.a, input.b); }
    };
  `);
  const cjsHash = createHash('sha256').update(readFileSync(cjsPath)).digest('hex');
  const cjsRes = spawnSync(process.execPath, [host, '--root', rootDir, cjsPath], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { file: 'cjs_pkg/legacy.js', file_hashes: { 'cjs_pkg/legacy.js': cjsHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'legacy.prompt.md', op: 'joinName', input: { a: 'orders', b: '42' } } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(cjsRes.status, 0, cjsRes.stderr);
  assert.deepEqual(cjsRes.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: 'orders/42' },
  ]);

  // 4. Early calendar year 0042 stays 0042 (never shifts to 1942), huge 10 MiB Buffer and
  //    spoofed Date.toJSON are preflight-bounded without OOM.
  const miscPath = join(rootDir, 'misc.mjs');
  writeFileSync(miscPath, `
    export function earlyDate() { return new Date().toISOString(); }
    export function hugeBuf() { return Buffer.alloc(10 * 1024 * 1024); }
    export function spoofedDate() {
      const d = new Date();
      d.toJSON = () => 'x'.repeat(5_000_000);
      return d;
    }
  `);
  const earlyRes = spawnSync(process.execPath, [host, '--root', rootDir, miscPath], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { fixed_time: '0042-01-01T00:00:00Z' } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'misc.prompt.md', op: 'earlyDate', input: {} } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'misc.prompt.md', op: 'spoofedDate', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(earlyRes.status, 0, earlyRes.stderr);
  assert.deepEqual(earlyRes.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: '0042-01-01T00:00:00.000Z' },
    { id: 2, result: '0042-01-01T00:00:00.000Z' },
  ]);

  const hugeBufRes = spawnSync(process.execPath, [host, '--root', rootDir, miscPath], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: {} },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'misc.prompt.md', op: 'hugeBuf', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.notEqual(hugeBufRes.status, 0, '10 MiB Buffer response must fail closed at serializer limit');
  assert.match(hugeBufRes.stderr, /door-invalid-frame/);

  // 5. Duplicate top-level keys and fractional/unsafe IDs rejected before JSON.parse.
  for (const badLine of [
    '{"v":"pdd.door.v2","id":1,"id":2,"call":{"op":"earlyDate","input":{}}}',
    '{"v":"pdd.door.v2","id":1.0,"call":{"op":"earlyDate","input":{}}}',
    '{"v":"pdd.door.v2","id":9007199254740993,"call":{"op":"earlyDate","input":{}}}',
  ]) {
    const badRes = spawnSync(process.execPath, [host, '--root', rootDir, miscPath], {
      cwd: rootDir,
      encoding: 'utf8',
      timeout: 5000,
      input: JSON.stringify({ v: 'pdd.door.v2', setup: {} }) + '\n' + badLine + '\n',
    });
    assert.notEqual(badRes.status, 0, `expected rejection for ${badLine}`);
    assert.match(badRes.stderr, /door-invalid-frame/);
  }
});

test('round-7: aggregate file_hashes budget, root package.json CJS/ESM format, reflective/frozen Date.now, and serveDoor clock restoration', async t => {
  const rootDir = mkdtempSync(join(tmpdir(), 'pdd-door-r7-'));
  t.after(() => rmSync(rootDir, { recursive: true, force: true }));

  // 1. P1-06: Manifest exceeding MAX_HASHED_FILES (256) is rejected before reading.
  const entry = join(rootDir, 'entry.mjs');
  writeFileSync(entry, 'export function ping() { return "ok"; }\n');
  const entryHash = createHash('sha256').update(readFileSync(entry)).digest('hex');
  const tooMany = { 'entry.mjs': entryHash };
  for (let i = 0; i < 260; i += 1) {
    tooMany[`f_${i}.mjs`] = entryHash;
  }
  const manyRes = spawnSync(process.execPath, [host, '--root', rootDir, entry], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: JSON.stringify({ v: 'pdd.door.v2', setup: { file: 'entry.mjs', file_hashes: tooMany } }) + '\n',
  });
  assert.equal(manyRes.status, 0, manyRes.stderr);
  assert.deepEqual(JSON.parse(manyRes.stdout.trim()), {
    v: 'pdd.door.v2',
    error: { code: 'door-hash-mismatch' },
  });

  // 2. P2-01: Root-level package.json `"type": "module"` governs pinned .js entry at root.
  const pkgRoot = join(rootDir, 'esm_root');
  mkdirSync(pkgRoot, { recursive: true });
  writeFileSync(join(pkgRoot, 'package.json'), JSON.stringify({ type: 'module' }));
  const rootJs = join(pkgRoot, 'mod.js');
  writeFileSync(rootJs, 'export function greet(x) { return `hi:${x.name}`; }\n');
  const rootJsHash = createHash('sha256').update(readFileSync(rootJs)).digest('hex');
  const rootJsRes = spawnSync(process.execPath, [host, '--root', pkgRoot, rootJs], {
    cwd: pkgRoot,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { file: 'mod.js', file_hashes: { 'mod.js': rootJsHash } } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'mod.prompt.md', op: 'greet', input: { name: 'pdd' } } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(rootJsRes.status, 0, rootJsRes.stderr);
  assert.deepEqual(rootJsRes.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: 'hi:pdd' },
  ]);

  // 3. P2-02: Reflective descriptor access and Object.freeze(Date) preserve fixed Date.now.
  const clockMod = join(rootDir, 'clock_reflect.mjs');
  writeFileSync(clockMod, `
    export function checkClock() {
      const descNow = Object.getOwnPropertyDescriptor(Date, 'now').value();
      Object.freeze(Date);
      const frozenNow = Date.now();
      return { descNow, frozenNow };
    }
  `);
  const fixedIso = '2026-05-01T00:00:00Z';
  const expectedMs = Date.parse(fixedIso);
  const clkRes = spawnSync(process.execPath, [host, '--root', rootDir, clockMod], {
    cwd: rootDir,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup: { fixed_time: fixedIso } },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'clk.prompt.md', op: 'checkClock', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(clkRes.status, 0, clkRes.stderr);
  assert.deepEqual(clkRes.stdout.trim().split('\n').map(x => JSON.parse(x)), [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, result: { descNow: expectedMs, frozenNow: expectedMs } },
  ]);

  // 4. P2-03: Embedded serveDoor() restores Date / Date.now / Intl after completion.
  const { pathToFileURL } = await import('node:url');
  const { serveDoor } = await import(pathToFileURL(host).href);
  const origDateRef = globalThis.Date;
  const beforeYear = new Date().getUTCFullYear();
  const out = [];
  async function* oneTurn() {
    yield Buffer.from(JSON.stringify({ v: 'pdd.door.v2', setup: { fixed_time: '2020-02-02T00:00:00Z' } }) + '\n');
    yield Buffer.from(JSON.stringify({ v: 'pdd.door.v2', id: 1, call: { op: 'now', input: {} } }) + '\n');
  }
  await serveDoor({ now: () => new Date().toISOString() }, oneTurn(), async line => out.push(JSON.parse(line)));
  assert.equal(out[1].result, '2020-02-02T00:00:00.000Z');
  assert.equal(globalThis.Date, origDateRef, 'globalThis.Date must be restored after serveDoor');
  assert.equal(new Date().getUTCFullYear(), beforeYear, 'real clock must be restored after serveDoor');
});

test('door-v2-js supports setup.modules swap and typed error class round-trip scoped per route', async t => {
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-door-modules-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const rootDir = realpathSync(tmp);
  const srcDir = join(rootDir, 'src');
  mkdirSync(srcDir, { recursive: true });

  writeFileSync(join(srcDir, 'errors.mjs'), `
export class OutOfStock extends Error {
  constructor(msg) { super(msg); this.name = 'OutOfStock'; }
}
export class PricingOnlyError extends Error {
  constructor(msg) { super(msg); this.name = 'PricingOnlyError'; }
}
`);
  writeFileSync(join(srcDir, 'pricing.mjs'), `
export async function quote(sku) {
  return { from: 'real-disk-pricing', sku };
}
`);
  writeFileSync(join(srcDir, 'basket.mjs'), `
import { quote } from './pricing.mjs';
import { OutOfStock, PricingOnlyError } from './errors.mjs';

export async function buy(input) {
  if (input.mode === 'throw-typed') {
    throw new OutOfStock('sold out');
  }
  if (input.mode === 'throw-other-route') {
    throw new PricingOnlyError('secret pricing detail');
  }
  try {
    return await quote(input.sku);
  } catch (err) {
    return {
      caughtOutOfStock: err instanceof OutOfStock,
      code: err.code ?? null,
      message: err.message ?? null,
    };
  }
}
`);

  const setup = {
    file: 'src/basket.mjs',
    modules: {
      'prompts/basket.prompt.md': {
        file: 'src/basket.mjs',
        operations: { buy: ['input'] },
        errors: { OUT_OF_STOCK: 'src/errors.mjs#OutOfStock' },
      },
      'prompts/pricing.prompt.md': {
        file: 'src/pricing.mjs',
        operations: { quote: ['sku'] },
        swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
        errors: {
          OUT_OF_STOCK: 'src/errors.mjs#OutOfStock',
          PRICING_ONLY: 'src/errors.mjs#PricingOnlyError',
        },
      },
    },
  };

  const child = spawn(process.execPath, [host, '--root', rootDir, join(srcDir, 'basket.mjs')], {
    cwd: rootDir,
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  t.after(() => child.kill());

  let buf = '';
  const pendingResolvers = [];
  const lines = [];
  child.stdout.setEncoding('utf8');
  child.stdout.on('data', chunk => {
    buf += chunk;
    let nl;
    while ((nl = buf.indexOf('\n')) !== -1) {
      const line = buf.slice(0, nl);
      buf = buf.slice(nl + 1);
      if (!line) continue;
      const parsed = JSON.parse(line);
      if (pendingResolvers.length > 0) {
        pendingResolvers.shift()(parsed);
      } else {
        lines.push(parsed);
      }
    }
  });
  const nextFrame = () => lines.length > 0
    ? Promise.resolve(lines.shift())
    : new Promise(r => pendingResolvers.push(r));
  const send = obj => child.stdin.write(JSON.stringify(obj) + '\n');

  send({ v: 'pdd.door.v2', setup });
  assert.deepEqual(await nextFrame(), { v: 'pdd.door.v2', setup_ok: true });

  // 1. Module swap intercepts src/pricing.mjs and invokes prompts/pricing.prompt.md instead of disk module.
  send({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/basket.prompt.md', op: 'buy', input: { sku: 'tea' } } });
  const inv1 = await nextFrame();
  assert.deepEqual(inv1, {
    id: 1,
    invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'tea' } },
  });
  send({ id: 1, invoke_result: { from: 'swapped-prompt', total: 500 } });
  assert.deepEqual(await nextFrame(), { id: 1, result: { from: 'swapped-prompt', total: 500 } });

  // 2. Inbound typed error: invoke error OUT_OF_STOCK reconstructs OutOfStock instance.
  send({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/basket.prompt.md', op: 'buy', input: { sku: 'rare' } } });
  const inv2 = await nextFrame();
  assert.equal(inv2.invoke.prompt, 'prompts/pricing.prompt.md');
  send({ id: 2, error: { code: 'OUT_OF_STOCK', declared: true, message: 'empty shelf' } });
  assert.deepEqual(await nextFrame(), {
    id: 2,
    result: { caughtOutOfStock: true, code: 'OUT_OF_STOCK', message: 'empty shelf' },
  });

  // 3. Outbound typed error: throwing new OutOfStock() without .code serializes OUT_OF_STOCK.
  send({ v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/basket.prompt.md', op: 'buy', input: { mode: 'throw-typed' } } });
  assert.deepEqual(await nextFrame(), {
    id: 3,
    error: { code: 'OUT_OF_STOCK', message: 'sold out' },
  });

  // 4. Route scoping: throwing another module's error class on basket route fails closed.
  send({ v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/basket.prompt.md', op: 'buy', input: { mode: 'throw-other-route' } } });
  assert.deepEqual(await nextFrame(), {
    id: 4,
    error: { code: 'door-application-error' },
  });

  child.stdin.end();
  await new Promise(resolve => child.once('exit', resolve));
});

test('door-v2-js R3: multi-module dispatch, extensionless CJS swap, colliding op names, swapped self-errors, and typed error precedence', async t => {
  const tmp = mkdtempSync(join(tmpdir(), 'pdd-door-r3-'));
  t.after(() => rmSync(tmp, { recursive: true, force: true }));
  const rootDir = realpathSync(tmp);
  const srcDir = join(rootDir, 'src');
  mkdirSync(srcDir, { recursive: true });

  writeFileSync(join(srcDir, 'pricing.js'), `
class LocalPricingError extends Error {
  constructor(sku) { super('no ' + sku); this.name = 'LocalPricingError'; }
  get code() { return 'OUT_OF_STOCK'; }
}
class SubPricingError extends LocalPricingError {
  constructor(msg) { super(msg); this.name = 'SubPricingError'; }
}
function getPorts() { return { from: 'real-disk-cjs' }; }
function promptName() { return { from: 'real-disk-cjs' }; }
function quote() { return { from: 'real-disk-cjs' }; }
module.exports = { getPorts, promptName, quote, LocalPricingError, SubPricingError };
`);

  writeFileSync(join(srcDir, 'cart.mjs'), `
import { createRequire } from 'node:module';
import pricingDefault from './pricing.js';
const require = createRequire(import.meta.url);
const pricing = require('./pricing');

export async function total(input) {
  if (input.mode === 'swap-colliding') {
    const a = await pricing.getPorts(input.x);
    const b = await pricing.promptName(input.y);
    const q = await pricingDefault.quote('tea', 2);
    return {
      a,
      b,
      q,
      hasOwnErrorClass: typeof pricing.LocalPricingError === 'function'
        && pricingDefault.LocalPricingError === pricing.LocalPricingError,
    };
  }
  if (input.mode === 'catch-readonly-error') {
    try {
      await pricingDefault.quote('rare', 1);
    } catch (err) {
      return {
        isTyped: err instanceof pricingDefault.LocalPricingError,
        code: err.code,
        message: err.message,
      };
    }
  }
  if (input.mode === 'shared-class-code') {
    const err = new pricing.LocalPricingError('gone');
    Object.defineProperty(err, 'code', { value: 'OUT_OF_STOCK', configurable: true });
    Object.defineProperty(err, 'message', { value: 'gone', configurable: true });
    throw err;
  }
  if (input.mode === 'subclass') {
    const err = new pricing.SubPricingError('sub-specific');
    Object.defineProperty(err, 'message', { value: 'sub-specific', configurable: true });
    throw err;
  }
  return { module: 'cart', amount: 100 };
}
`);

  writeFileSync(join(srcDir, 'tax.mjs'), `
export function total(amount, rate = 0.1) {
  return { module: 'tax', rate, amount };
}
`);

  const setup = {
    file: 'src/cart.mjs',
    modules: {
      'prompts/cart.prompt.md': {
        file: 'src/cart.mjs',
        operations: { total: ['input'] },
        errors: {
          EXPIRED: 'src/pricing.js#LocalPricingError',
          OUT_OF_STOCK: 'src/pricing.js#LocalPricingError',
          SUB_ERR: 'src/pricing.js#SubPricingError',
        },
      },
      'prompts/tax.prompt.md': {
        file: 'src/tax.mjs',
        operations: { total: ['amount', 'rate'] },
      },
      'prompts/pricing.prompt.md': {
        file: 'src/pricing.js',
        operations: {
          getPorts: ['x'],
          promptName: ['y'],
          quote: ['sku', 'qty'],
        },
        swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' },
        errors: {
          OUT_OF_STOCK: 'src/pricing.js#LocalPricingError',
        },
      },
    },
  };

  const child = spawn(process.execPath, [host, '--root', rootDir, join(srcDir, 'cart.mjs')], {
    cwd: rootDir,
    stdio: ['pipe', 'pipe', 'pipe'],
  });
  t.after(() => child.kill());

  let buf = '';
  const pendingResolvers = [];
  const lines = [];
  child.stdout.setEncoding('utf8');
  child.stdout.on('data', chunk => {
    buf += chunk;
    let nl;
    while ((nl = buf.indexOf('\n')) !== -1) {
      const line = buf.slice(0, nl);
      buf = buf.slice(nl + 1);
      if (!line) continue;
      const parsed = JSON.parse(line);
      if (pendingResolvers.length > 0) pendingResolvers.shift()(parsed);
      else lines.push(parsed);
    }
  });
  const nextFrame = () => lines.length > 0
    ? Promise.resolve(lines.shift())
    : new Promise(r => pendingResolvers.push(r));
  const send = obj => child.stdin.write(JSON.stringify(obj) + '\n');

  send({ v: 'pdd.door.v2', setup });
  assert.deepEqual(await nextFrame(), { v: 'pdd.door.v2', setup_ok: true });

  // 1. Multi-module dispatch: prompts/tax.prompt.md runs tax.total, NOT cart.total!
  send({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/tax.prompt.md', op: 'total', input: { amount: 50 } } });
  assert.deepEqual(await nextFrame(), { id: 1, result: { module: 'tax', rate: 0.1, amount: 50 } });

  // 2. Unknown prompt fails closed when setup.modules is configured.
  send({ v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/unknown.prompt.md', op: 'total', input: {} } });
  assert.deepEqual(await nextFrame(), { id: 2, error: { code: 'door-application-error' } });

  // 3. Extensionless CJS require('./pricing') hits swap + colliding op names (getPorts/promptName)
  //    work + swapped module re-exports its own LocalPricingError class!
  send({ v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/cart.prompt.md', op: 'total', input: { mode: 'swap-colliding', x: 1, y: 2 } } });
  const invA = await nextFrame();
  assert.deepEqual(invA, { id: 3, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'getPorts', input: { x: 1 } } });
  send({ id: 3, invoke_result: 'a-ok' });
  const invB = await nextFrame();
  assert.deepEqual(invB, { id: 3, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'promptName', input: { y: 2 } } });
  send({ id: 3, invoke_result: 'b-ok' });
  const invQ = await nextFrame();
  assert.deepEqual(invQ, { id: 3, invoke: { prompt: 'prompts/pricing.prompt.md', op: 'quote', input: { sku: 'tea', qty: 2 } } });
  send({ id: 3, invoke_result: 'q-ok' });
  assert.deepEqual(await nextFrame(), { id: 3, result: { a: 'a-ok', b: 'b-ok', q: 'q-ok', hasOwnErrorClass: true } });

  // 3b. Read-only `get code()` and custom `constructor(sku) { super('no ' + sku) }` reconstruct
  //     cleanly preserving instanceof AND exact wire message without double-prefixing!
  send({ v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/cart.prompt.md', op: 'total', input: { mode: 'catch-readonly-error' } } });
  const invErr = await nextFrame();
  assert.equal(invErr.invoke.op, 'quote');
  send({ id: 4, error: { code: 'OUT_OF_STOCK', declared: true, message: 'no rare' } });
  assert.deepEqual(await nextFrame(), {
    id: 4,
    result: { isTyped: true, code: 'OUT_OF_STOCK', message: 'no rare' },
  });

  // 4. Shared class with explicit error.code preserves OUT_OF_STOCK instead of alphabetical EXPIRED!
  send({ v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/cart.prompt.md', op: 'total', input: { mode: 'shared-class-code' } } });
  assert.deepEqual(await nextFrame(), { id: 5, error: { code: 'OUT_OF_STOCK', message: 'gone' } });

  // 5. Subclass SubPricingError matches most-derived SUB_ERR instead of base class EXPIRED!
  send({ v: 'pdd.door.v2', id: 6, call: { prompt: 'prompts/cart.prompt.md', op: 'total', input: { mode: 'subclass' } } });
  assert.deepEqual(await nextFrame(), { id: 6, error: { code: 'SUB_ERR', message: 'sub-specific' } });

  child.stdin.end();
  await new Promise(resolve => child.once('exit', resolve));
});

test('door-v2-js (#4448): database swap.returns shapes, duplicate-column refusal, undescribed op refusal, and invalid setup rejection', async t => {
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-door-js-returns-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  mkdirSync(join(cwd, 'src'), { recursive: true });
  writeFileSync(join(cwd, 'src', 'db.mjs'), 'export async function query() {}\nexport async function get() {}\nexport async function run() {}\nexport async function extra() {}\n');
  writeFileSync(join(cwd, 'src', 'shop.mjs'), `
    import { query, get, run, extra } from './db.mjs';
    export async function allItems() { return await query('select sku, stock from items'); }
    export async function oneItem(sku) { return await get('select sku, stock from items where sku = ?', [sku]); }
    export async function insertOrder(sku) { return await run('insert into orders (sku) values (?)', [sku]); }
    export async function dupCols() { return await query('select a.sku, b.sku from items a join items b'); }
    export async function callUndescribed() { return await extra('select 1'); }
  `);
  const hashes = {
    'src/db.mjs': createHash('sha256').update(readFileSync(join(cwd, 'src', 'db.mjs'))).digest('hex'),
    'src/shop.mjs': createHash('sha256').update(readFileSync(join(cwd, 'src', 'shop.mjs'))).digest('hex'),
  };
  const setup = {
    file: 'src/shop.mjs',
    modules: {
      'prompts/shop.prompt.md': {
        file: 'src/shop.mjs',
        operations: { allItems: [], oneItem: ['sku'], insertOrder: ['sku'], dupCols: [], callUndescribed: [] },
      },
      'prompts/db.prompt.md': {
        file: 'src/db.mjs',
        operations: { query: [], get: [], run: [], extra: [] },
        swap: {
          kind: 'database',
          resource: 'shop',
          returns: {
            query: 'rows',
            get: 'row',
            run: { changes: 'changes', lastInsertRowid: 'last_insert_id' },
          },
        },
      },
    },
    file_hashes: hashes,
  };
  const res = spawnSync(process.execPath, [host, '--root', cwd, join(cwd, 'src', 'shop.mjs')], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/shop.prompt.md', op: 'allItems', input: {} } },
      { id: 1, reply: { columns: ['sku', 'stock'], rows: [['jam', 9], ['tea', 1]], rowCount: 2, affectedRows: 0, lastInsertId: null } },
      { v: 'pdd.door.v2', id: 2, call: { prompt: 'prompts/shop.prompt.md', op: 'oneItem', input: { sku: 'coffee' } } },
      { id: 2, reply: { columns: ['sku', 'stock'], rows: [], rowCount: 0, affectedRows: 0, lastInsertId: null } },
      { v: 'pdd.door.v2', id: 3, call: { prompt: 'prompts/shop.prompt.md', op: 'insertOrder', input: { sku: 'tea' } } },
      { id: 3, reply: { columns: [], rows: [], rowCount: 0, affectedRows: 1, lastInsertId: 42 } },
      { v: 'pdd.door.v2', id: 4, call: { prompt: 'prompts/shop.prompt.md', op: 'dupCols', input: {} } },
      { id: 4, reply: { columns: ['sku', 'sku'], rows: [['jam', 'jam']], rowCount: 1, affectedRows: 0, lastInsertId: null } },
      { v: 'pdd.door.v2', id: 5, call: { prompt: 'prompts/shop.prompt.md', op: 'callUndescribed', input: {} } },
    ].map(x => JSON.stringify(x) + '\n').join(''),
  });
  assert.equal(res.status, 0, res.stderr);
  const out = res.stdout.trim().split('\n').map(x => JSON.parse(x));
  assert.deepEqual(out[0], { v: 'pdd.door.v2', setup_ok: true });
  assert.deepEqual(out[2], { id: 1, result: [{ sku: 'jam', stock: 9 }, { sku: 'tea', stock: 1 }] });
  assert.deepEqual(out[4], { id: 2, result: null });
  assert.deepEqual(out[6], { id: 3, result: { changes: 1, lastInsertRowid: 42 } });
  assert.deepEqual(out[8], { id: 4, error: { code: 'door-application-error' } });
  assert.deepEqual(out[9], { id: 5, error: { code: 'door-application-error' } });

  // Invalid `returns` on prompt swap fails closed at setup.
  const bad = spawnSync(process.execPath, [host, '--root', cwd, join(cwd, 'src', 'shop.mjs')], {
    cwd,
    encoding: 'utf8',
    timeout: 5000,
    input: JSON.stringify({
      v: 'pdd.door.v2',
      setup: {
        file: 'src/shop.mjs',
        substitutions: { './db.mjs': { kind: 'prompt', prompt: 'prompts/db.prompt.md', returns: { query: 'rows' } } },
        file_hashes: hashes,
      },
    }) + '\n',
  });
  assert.notEqual(bad.status, 0);
});

test('safe read-only node_modules npm loading works with pinned file_hashes while blocking all escapes (#4452)', t => {
  const outer = mkdtempSync(join(tmpdir(), 'pdd-door-npm-'));
  t.after(() => rmSync(outer, { recursive: true, force: true }));

  // Ancestor ../node_modules outside --root MUST NEVER be loadable!
  const parentNm = join(outer, 'node_modules', 'parent-only-pkg');
  mkdirSync(parentNm, { recursive: true });
  writeFileSync(join(parentNm, 'package.json'), JSON.stringify({ name: 'parent-only-pkg', type: 'module', main: 'index.js' }));
  writeFileSync(join(parentNm, 'index.js'), 'export const leaked = "from-parent";\n');

  // External file outside --root for symlink escape attack
  const outsideFile = join(outer, 'outside-evil.mjs');
  writeFileSync(outsideFile, 'export const evil = "escaped";\n');

  const root = join(outer, 'proj');
  const srcDir = join(root, 'src');
  const nm = join(root, 'node_modules');
  mkdirSync(srcDir, { recursive: true });
  mkdirSync(join(nm, 'cjs-pkg'), { recursive: true });
  mkdirSync(join(nm, 'esm-pkg', 'node_modules', 'nested-dep'), { recursive: true });
  mkdirSync(join(nm, '@acme', 'dual'), { recursive: true });
  mkdirSync(join(nm, '.pnpm', 'pnpm-pkg@1.0.0', 'node_modules', 'pnpm-pkg'), { recursive: true });
  mkdirSync(join(nm, 'pg'), { recursive: true });
  mkdirSync(join(nm, 'pinned-pkg'), { recursive: true });
  mkdirSync(join(nm, 'sneaky-pkg'), { recursive: true });
  mkdirSync(join(nm, 'escape-pkg'), { recursive: true });
  mkdirSync(join(nm, 'native-pkg'), { recursive: true });

  writeFileSync(join(root, 'package.json'), JSON.stringify({ name: 'shop-app', type: 'module' }));
  writeFileSync(join(nm, 'cjs-pkg', 'package.json'), JSON.stringify({ name: 'cjs-pkg', main: 'index.js' }));
  writeFileSync(join(nm, 'cjs-pkg', 'data.json'), JSON.stringify({ factor: 3 }));
  writeFileSync(join(nm, 'cjs-pkg', 'index.js'), 'const d = require("./data.json"); exports.mul = x => x * d.factor;\n');

  writeFileSync(join(nm, 'esm-pkg', 'node_modules', 'nested-dep', 'package.json'), JSON.stringify({ name: 'nested-dep', type: 'module', main: 'index.js' }));
  writeFileSync(join(nm, 'esm-pkg', 'node_modules', 'nested-dep', 'index.js'), 'export const extra = 5;\n');
  writeFileSync(join(nm, 'esm-pkg', 'package.json'), JSON.stringify({ name: 'esm-pkg', type: 'module', exports: { '.': './index.js' } }));
  writeFileSync(join(nm, 'esm-pkg', 'index.js'), 'import { extra } from "nested-dep"; export const boost = x => x + extra;\n');

  writeFileSync(join(nm, '@acme', 'dual', 'package.json'), JSON.stringify({
    name: '@acme/dual',
    exports: { '.': { import: './esm.mjs', require: './cjs.cjs' } },
  }));
  writeFileSync(join(nm, '@acme', 'dual', 'esm.mjs'), 'export const tag = "scoped-esm";\n');
  writeFileSync(join(nm, '@acme', 'dual', 'cjs.cjs'), 'exports.tag = "scoped-cjs";\n');

  // pnpm-style internal symlink STILL contained inside node_modules
  writeFileSync(join(nm, '.pnpm', 'pnpm-pkg@1.0.0', 'node_modules', 'pnpm-pkg', 'package.json'), JSON.stringify({ name: 'pnpm-pkg', type: 'module', main: 'index.js' }));
  writeFileSync(join(nm, '.pnpm', 'pnpm-pkg@1.0.0', 'node_modules', 'pnpm-pkg', 'index.js'), 'export const pnpmVal = "pnpm-ok";\n');
  symlinkSync(join('.pnpm', 'pnpm-pkg@1.0.0', 'node_modules', 'pnpm-pkg'), join(nm, 'pnpm-pkg'));

  // Substituted package on disk: setup.substitutions MUST win over node_modules/pg
  writeFileSync(join(nm, 'pg', 'package.json'), JSON.stringify({ name: 'pg', type: 'module', main: 'index.js' }));
  writeFileSync(join(nm, 'pg', 'index.js'), 'export function query() { return "REAL_PG_SHOULD_NOT_RUN"; }\n');

  // Explicitly pinned node_modules file
  writeFileSync(join(nm, 'pinned-pkg', 'package.json'), JSON.stringify({ name: 'pinned-pkg', type: 'module', main: 'index.js' }));
  const pinnedPkgPath = join(nm, 'pinned-pkg', 'index.js');
  writeFileSync(pinnedPkgPath, 'export const ver = "pinned-v1";\n');

  // Unpinned project source file (MUST remain blocked under file_hashes)
  const unpinnedSrc = join(srcDir, 'unpinned.mjs');
  writeFileSync(unpinnedSrc, 'export const secret = "unpinned-src";\n');

  // Adversarial symlinks inside node_modules
  writeFileSync(join(nm, 'sneaky-pkg', 'package.json'), JSON.stringify({ name: 'sneaky-pkg', type: 'module', main: 'index.mjs' }));
  symlinkSync(unpinnedSrc, join(nm, 'sneaky-pkg', 'index.mjs'));

  writeFileSync(join(nm, 'escape-pkg', 'package.json'), JSON.stringify({ name: 'escape-pkg', type: 'module', main: 'index.mjs' }));
  symlinkSync(outsideFile, join(nm, 'escape-pkg', 'index.mjs'));

  writeFileSync(join(nm, 'native-pkg', 'package.json'), JSON.stringify({ name: 'native-pkg', main: 'addon.node' }));
  writeFileSync(join(nm, 'native-pkg', 'addon.node'), 'not-a-real-addon');

  const appPath = join(srcDir, 'app.mjs');
  writeFileSync(appPath, `
    import { createRequire } from 'node:module';
    import cjsPkg from 'cjs-pkg';
    import { boost } from 'esm-pkg';
    import { tag as esmTag } from '@acme/dual';
    import { pnpmVal } from 'pnpm-pkg';
    import { ver } from 'pinned-pkg';
    import * as pg from 'pg';

    const req = createRequire(import.meta.url);
    const dualCjs = req('@acme/dual');

    export async function compute(input) {
      const dbReply = await pg.query('select 1', []);
      return {
        mul: cjsPkg.mul(input.n),
        boost: boost(input.n),
        esmTag,
        cjsTag: dualCjs.tag,
        pnpmVal,
        ver,
        dbReply,
      };
    }

    export async function tryImport(input) {
      const m = await import(input.spec);
      return Object.keys(m);
    }
  `);

  const hashOf = p => createHash('sha256').update(readFileSync(p)).digest('hex');
  const setup = {
    file: 'src/app.mjs',
    substitutions: { pg: { kind: 'database', resource: 'orders' } },
    file_hashes: {
      'src/app.mjs': hashOf(appPath),
      'node_modules/pinned-pkg/index.js': hashOf(pinnedPkgPath),
    },
  };

  // 1. Legitimate npm packages (CJS + JSON, ESM + nested dep, scoped dual exports, pnpm symlink,
  //    explicitly pinned pkg, and substituted `pg`) all work cleanly!
  const okFrames = [
    { v: 'pdd.door.v2', setup },
    { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'compute', input: { n: 4 } } },
    { id: 1, reply: { rows: [[1]] } },
  ];
  const okRes = spawnSync(process.execPath, [host, '--root', root, appPath], {
    cwd: root,
    encoding: 'utf8',
    timeout: 5000,
    input: okFrames.map(f => JSON.stringify(f) + '\n').join(''),
  });
  assert.ifError(okRes.error);
  assert.equal(okRes.status, 0, okRes.stderr);
  const okOut = okRes.stdout.trim().split('\n').map(l => JSON.parse(l));
  assert.deepEqual(okOut, [
    { v: 'pdd.door.v2', setup_ok: true },
    { id: 1, port: { op: 'sql.local_query', args: { resource: 'orders', sql: 'select 1', params: [] } } },
    {
      id: 1,
      result: {
        mul: 12,
        boost: 9,
        esmTag: 'scoped-esm',
        cjsTag: 'scoped-cjs',
        pnpmVal: 'pnpm-ok',
        ver: 'pinned-v1',
        dbReply: { rows: [[1]] },
      },
    },
  ]);

  // 2. Explicit file_hashes pin inside node_modules still rejects tampering!
  const badPinSetup = {
    ...setup,
    file_hashes: {
      'src/app.mjs': hashOf(appPath),
      'node_modules/pinned-pkg/index.js': '0'.repeat(64),
    },
  };
  const badPinRes = spawnSync(process.execPath, [host, '--root', root, appPath], {
    cwd: root,
    encoding: 'utf8',
    timeout: 5000,
    input: JSON.stringify({ v: 'pdd.door.v2', setup: badPinSetup }) + '\n',
  });
  assert.equal(badPinRes.status, 0, badPinRes.stderr);
  assert.deepEqual(JSON.parse(badPinRes.stdout.trim()), { v: 'pdd.door.v2', error: { code: 'door-hash-mismatch' } });

  // 3. All adversarial escapes fail closed with door-hash-mismatch!
  for (const [label, spec] of [
    ['unpinned project source file', './unpinned.mjs'],
    ['node_modules symlink escaping --root', 'escape-pkg'],
    ['node_modules symlink pointing into unpinned src/', 'sneaky-pkg'],
    ['ancestor ../node_modules outside --root', 'parent-only-pkg'],
    ['native .node binary addon', 'native-pkg'],
  ]) {
    const attackFrames = [
      { v: 'pdd.door.v2', setup },
      { v: 'pdd.door.v2', id: 1, call: { prompt: 'app.prompt.md', op: 'tryImport', input: { spec } } },
    ];
    const attackRes = spawnSync(process.execPath, [host, '--root', root, appPath], {
      cwd: root,
      encoding: 'utf8',
      timeout: 5000,
      input: attackFrames.map(f => JSON.stringify(f) + '\n').join(''),
    });
    assert.ifError(attackRes.error);
    assert.equal(attackRes.status, 0, `${label}: ${attackRes.stderr}`);
    const out = attackRes.stdout.trim().split('\n').map(l => JSON.parse(l));
    assert.deepEqual(
      out,
      [
        { v: 'pdd.door.v2', setup_ok: true },
        { id: 1, error: { code: 'door-hash-mismatch', declared: false } },
      ],
      `${label} must fail closed with door-hash-mismatch`,
    );
  }
});
