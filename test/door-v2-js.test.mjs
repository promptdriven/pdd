// Prompt: prompts/cli/code-space-jit.prompt.md

import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs';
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
