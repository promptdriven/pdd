// Prompt: prompts/cli/code-space-jit.prompt.md

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync, rmSync } from 'node:fs';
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
    const result = run(t, [call(1), call(2), call(3, 'handle_event'),
      { id: 3, invoke_result: 1000 }, { id: 3, reply: 'stored' }], source);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stderr, /noise/);
    assert.deepEqual(result.stdout.trim().split('\n').map(x => JSON.parse(x)), [
      { id: 1, result: 1 }, { id: 2, result: 2 },
      { id: 3, invoke: { prompt: 'tax.prompt.md', op: 'price', input: 9 } },
      { id: 3, port: { op: 'sql.execute', args: { statement: 'save', params: [1000] } } },
      { id: 3, result: 'stored' },
    ]);
  });
}

test('invalid IDs, duplicate calls and mismatched replies terminate the wire', t => {
  for (const frames of [[call('1')], [call(0)], [call(2.3)], [call(1), call(1)],
    [call(1, 'handle_event'), { id: 2, invoke_result: 10 }]]) {
    assert.equal(run(t, frames).status, 1);
  }
});

test('operation errors do not expose exception details', t => {
  const result = run(t, [call(1, 'other')]);
  assert.deepEqual(JSON.parse(result.stdout), { id: 1, error: { code: 'door-application-error' } });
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
