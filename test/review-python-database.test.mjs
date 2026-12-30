// Existing Python code that gets a wrong answer, with no error, when door-v2-py.py replaces its database module.
// Each case may refuse. It must not give an answer that the real code does not give.
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { DatabaseSync } from 'node:sqlite';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { createInterface } from 'node:readline';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const ADAPTER = fileURLToPath(new URL('../runtime-jit/door-v2-py.py', import.meta.url));
// In this project, query gives a list of dicts, get gives one dict or None, and run gives the number of changed rows.
const DB = ['query', 'get', 'run'].map(name => `def ${name}(sql, params=()):\n    raise RuntimeError('no database')\n`).join('\n');
const SQL = ['sql', 'params'];

/** One call of `shop/code.py`, with a small stand-in for the Host that answers `sql.local_query`. */
async function run(t, source, op, params, input) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-door-python-')));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const files = { 'shop/__init__.py': '', 'shop/db.py': DB, 'shop/code.py': source };
  for (const [path, text] of Object.entries(files)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  const db = new DatabaseSync(':memory:');
  db.exec("create table items (sku, stock); insert into items values ('jam', 9), ('tea', 1)");
  const child = spawn('python3', [ADAPTER, '--root', root, 'shop/code.py'], { cwd: root, stdio: ['pipe', 'pipe', 'ignore'] });
  t.after(() => { child.kill('SIGKILL'); db.close(); });
  const lines = createInterface({ input: child.stdout })[Symbol.asyncIterator]();
  const read = async () => JSON.parse((await lines.next()).value);
  const send = frame => child.stdin.write(JSON.stringify(frame) + '\n');
  send({ v: 'pdd.door.v2', setup: {
    file: 'shop/code.py',
    modules: {
      'prompts/code.prompt.md': { file: 'shop/code.py', operations: { [op]: params } },
      'prompts/db.prompt.md': { file: 'shop/db.py', operations: { query: SQL, get: SQL, run: SQL }, swap: { kind: 'database', resource: 'shop' } },
    },
    file_hashes: Object.fromEntries(Object.entries(files).map(([path, text]) => [path, createHash('sha256').update(text).digest('hex')])),
    declared_errors: ['OUT_OF_STOCK'],
  } });
  assert.equal((await read()).setup_ok, true);
  send({ v: 'pdd.door.v2', id: 1, call: { prompt: 'prompts/code.prompt.md', op, input } });
  let frame = await read();
  while (frame.port) {
    const statement = db.prepare(frame.port.args.sql);
    const list = frame.port.args.params ?? [];
    const columns = statement.columns().map(column => column.name);
    const rows = columns.length ? statement.all(...list).map(row => columns.map(column => row[column])) : [];
    const affectedRows = columns.length ? 0 : Number(statement.run(...list).changes);
    send({ id: frame.id, reply: { columns, rows, rowCount: rows.length, affectedRows, lastInsertId: null } });
    frame = await read();
  }
  return 'result' in frame ? { result: frame.result } : { error: frame.error.code };
}

const realOrRefused = (outcome, real) => {
  if (outcome.error !== 'door-application-error') assert.deepEqual(outcome, real);
};

test('counting rows', async t => {
  realOrRefused(await run(t, `from shop.db import query

def count():
    return len(query('select sku from items'))
`, 'count', [], {}), { result: 2 });
});

test('a missing row', async t => {
  realOrRefused(await run(t, `from shop.db import get, run

def reserve(sku):
    if not get('select sku from items where sku = ? and stock > 0', [sku]):
        raise ValueError('OUT_OF_STOCK')
    run('update items set stock = stock - 1 where sku = ?', [sku])
    return 'reserved'
`, 'reserve', ['sku'], { sku: 'coffee' }), { error: 'OUT_OF_STOCK' });
});

test('an update that changes no row', async t => {
  realOrRefused(await run(t, `from shop.db import run

def take(sku, qty):
    if run('update items set stock = stock - ? where sku = ? and stock >= ?', [qty, sku, qty]) == 0:
        raise ValueError('OUT_OF_STOCK')
    return 'taken'
`, 'take', ['sku', 'qty'], { sku: 'tea', qty: 5 }), { error: 'OUT_OF_STOCK' });
});
