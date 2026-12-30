// #4256: existing JavaScript and TypeScript code gets the answers it gets today when the door replaces its database.
// Each case may refuse. It must not give an answer that the real code does not give.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { runDoor } from './helpers/door-host.mjs';

const DB = 'export async function query() {}\nexport async function all() {}\nexport async function get() {}\nexport async function run() {}\nexport async function transaction() {}\nexport const PAGE = 1;\n';
const REFUSED = { error: { code: 'door-application-error' } };
const SQL = ['sql', 'params'];

/** Runs one module's functions, in one program, with `src/db.js` answered by a database of two rows. */
async function run(t, source, operations, calls, { files = {}, modules = {}, prompts = {}, grants = { read: true, write: true }, ...extra } = {}) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-door-code-')));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const all = { 'package.json': '{"type":"module"}\n', 'src/db.js': DB, 'src/shop.js': source, ...files };
  for (const [path, text] of Object.entries(all)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  const setup = {
    file: 'src/shop.js',
    modules: {
      'prompts/shop.prompt.md': { file: 'src/shop.js', operations },
      'prompts/db.prompt.md': {
        file: 'src/db.js', operations: { query: SQL, all: SQL, get: SQL, run: SQL, transaction: ['work'] },
        swap: { kind: 'database', resource: 'shop' },
      },
      ...modules,
    },
    file_hashes: Object.fromEntries(Object.entries(all).map(([path, text]) => [path, createHash('sha256').update(text).digest('hex')])),
    declared_errors: ['OUT_OF_STOCK'],
    ...extra,
  };
  const seed = "create table items (sku, stock); insert into items values ('jam', 9), ('tea', 1)";
  return runDoor(root, { setup, databases: { shop: { seed, grants } } }, calls.map(([op, input]) => ['prompts/shop.prompt.md', op, input]), prompts);
}

test('query and all give rows with named fields', async t => {
  const outcomes = await run(t, `import { all, query } from './db.js';
export async function count() { return (await query('select sku from items', [])).length; }
export async function names() { return (await all('select sku, stock from items order by sku')).map(row => row.sku + row.stock); }
`, { count: [], names: [] }, [['count', {}], ['names', {}]]);
  assert.deepEqual(outcomes, [{ result: 2 }, { result: ['jam9', 'tea1'] }]);
});

test('get gives one row or null, and run gives the number of changes', async t => {
  const outcomes = await run(t, `import { get, run } from './db.js';
export async function stock(sku) { const row = await get('select stock from items where sku = ?', [sku]); return row === null ? 'none' : row.stock; }
export async function add(sku) { return (await get('insert into items values (?, 0) returning sku, stock', [sku])).stock; }
export async function take(sku) { return run('update items set stock = stock - 1 where sku = ?', [sku]); }
`, { stock: ['sku'], add: ['sku'], take: ['sku'] }, [['stock', { sku: 'tea' }], ['stock', { sku: 'none' }], ['add', { sku: 'new' }], ['take', { sku: 'tea' }], ['stock', { sku: 'tea' }]]);
  assert.deepEqual(outcomes, [{ result: 1 }, { result: 'none' }, { result: 0 }, { result: { changes: 1 } }, { result: 0 }]);
});

test('SQL parameters may come one by one', async t => {
  const outcomes = await run(t, `import { all } from './db.js';
export async function low(sku, max) { return (await all('select sku from items where sku = ? and stock < ?', sku, max)).length; }
`, { low: ['sku', 'max'] }, [['low', { sku: 'tea', max: 5 }]]);
  assert.deepEqual(outcomes, [{ result: 1 }]);
});

test('two columns with one name are refused, because a named row keeps only one', async t => {
  const outcomes = await run(t, `import { query } from './db.js';
export async function twice() { return query('select sku as a, stock as a from items', []); }
`, { twice: [] }, [['twice', {}]]);
  assert.deepEqual(outcomes, [REFUSED]);
});

test('code that does not wait for its database is refused', async t => {
  const outcomes = await run(t, `import { get, query, run } from './db.js';
export function reserve(sku, qty) {
  const row = get('select stock from items where sku = ?', [sku]);
  if (!row || row.stock < qty) throw new Error('OUT_OF_STOCK');
  run('update items set stock = stock - ? where sku = ?', [qty, sku]);
}
export async function stock(sku) {
  const row = get('select stock from items where sku = ?', [sku]);
  await query('select 1', []);
  return row.stock ?? 'unknown';
}
export async function fields(sku) {
  const row = get('select stock from items where sku = ?', [sku]);
  await query('select 1', []);
  return Object.keys(row).length;
}
export async function waits(sku) { return (await get('select stock from items where sku = ?', [sku])).stock; }
export async function together() { return (await Promise.all([query('select 1 as n'), query('select 2 as n')])).map(([row]) => row.n); }
`, { reserve: ['sku', 'qty'], stock: ['sku'], fields: ['sku'], waits: ['sku'], together: [] },
  [['reserve', { sku: 'tea', qty: 5 }], ['stock', { sku: 'tea' }], ['fields', { sku: 'tea' }], ['waits', { sku: 'jam' }], ['together', {}]]);
  assert.deepEqual(outcomes, [REFUSED, REFUSED, REFUSED, { result: 9 }, { result: [1, 2] }], 'and the calls after it still work');
});

test('code that does not wait for a prompt is refused', async t => {
  const outcomes = await run(t, `import { quote } from './pricing.js';
export function label(n) { return 'total ' + quote(n); }
export async function total(n) { return (await quote(n)) + 1; }
`, { label: ['n'], total: ['n'] }, [['label', { n: 2 }], ['total', { n: 2 }]], {
    files: { 'src/pricing.js': 'export function quote(n) { return n; }\n' },
    modules: { 'prompts/pricing.prompt.md': { file: 'src/pricing.js', operations: { quote: ['n'] }, swap: { kind: 'prompt', prompt: 'prompts/pricing.prompt.md' } } },
    prompts: { 'prompts/pricing.prompt.md#quote': input => input.n * 10 },
  });
  assert.deepEqual(outcomes, [REFUSED, { result: 21 }]);
});

test('a constant from the database module stops only the code that imports it', async t => {
  const outcomes = await run(t, `import { PAGE, query } from './db.js';
export async function page() { return (await query('select sku from items', [])).slice(0, PAGE); }
`, { page: [] }, [['page', {}]]);
  assert.deepEqual(outcomes, [REFUSED]);
});

test('another function of the database module is refused only when it is called', async t => {
  const outcomes = await run(t, `import { all, transaction } from './db.js';
export async function names() { return (await all('select sku from items order by sku')).length; }
export async function move() { return transaction(async () => 1); }
export async function hidden() { try { return await transaction(async () => 1); } catch { return 'moved'; } }
`, { names: [], move: [], hidden: [] }, [['names', {}], ['move', {}], ['hidden', {}], ['names', {}]]);
  assert.deepEqual(outcomes, [{ result: 2 }, REFUSED, REFUSED, { result: 2 }]);
});

test('a function gets the arguments its caller gave, and nothing after them', async t => {
  const outcomes = await run(t, `export function count(a, b, c) { return arguments.length; }
export function none() { return arguments.length; }
export function middle(a, b, c = 3) { return [a, b ?? -1, c]; }
export function door(a, ports) { return typeof ports.invoke; }
`, { count: ['a', 'b', 'c'], none: [], middle: ['a', 'b', 'c'], door: ['a'] }, [['count', { a: 1 }], ['none', {}], ['middle', { a: 1, c: 5 }], ['middle', { a: 1 }], ['door', { a: 1 }]]);
  assert.deepEqual(outcomes, [{ result: 1 }, { result: 0 }, { result: [1, -1, 5] }, { result: [1, -1, 3] }, { result: 'function' }]);
});

test('a number that JSON cannot hold is refused, not turned into null', async t => {
  const outcomes = await run(t, `export function average(values) { return values.reduce((a, b) => a + b, 0) / values.length; }
export function nested() { return { rate: Infinity }; }
export function holes() { return [1, undefined]; }
export function nothing() {}
export function shared() { let node = { n: 1 }; for (let i = 0; i < 40; i += 1) node = { left: node, right: node }; return { node, rate: NaN }; }
`, { average: ['values'], nested: [], holes: [], nothing: [], shared: [] }, [['average', { values: [] }], ['nested', {}], ['holes', {}], ['average', { values: [1, 3] }], ['nothing', {}], ['shared', {}]]);
  assert.deepEqual(outcomes, [REFUSED, REFUSED, REFUSED, { result: 2 }, { result: null }, REFUSED]);
});

test('an expected error may be the message of a plain error', async t => {
  const outcomes = await run(t, `export function plain() { throw new Error('OUT_OF_STOCK'); }
export function coded() { throw Object.assign(new Error('no tea'), { code: 'OUT_OF_STOCK' }); }
export function other() { throw new Error('secret'); }
export function broken() { throw new TypeError('OUT_OF_STOCK'); }
`, { plain: [], coded: [], other: [], broken: [] }, [['plain', {}], ['coded', {}], ['other', {}], ['broken', {}]]);
  assert.deepEqual(outcomes, [{ error: { code: 'OUT_OF_STOCK' } }, { error: { code: 'OUT_OF_STOCK', message: 'no tea' } }, REFUSED, REFUSED]);
});

test('an import that only the project can resolve loads the pinned file', async t => {
  const source = `import { query } from '@/db';
import { double } from './math';
import { half } from './half.js';
import { one } from './parts';
export async function count() { return one + half(double((await query('select sku from items', [])).length)); }
`;
  const files = {
    'src/math.ts': 'export const double = (n: number): number => n * 2;\n', 'src/half.ts': 'export const half = (n: number): number => n / 2;\n',
    'src/parts/index.js': "import { base } from './base';\nexport const one = base;\n", 'src/parts/base.js': 'export const base = 1;\n',
  };
  const imports = { '@/db': 'src/db.js' };
  assert.deepEqual(await run(t, source, { count: [] }, [['count', {}]], { files, imports }), [{ result: 3 }]);
  const twice = { ...files, 'src/math.js': 'export const double = n => n * 3;\n' };
  assert.deepEqual(await run(t, source, { count: [] }, [['count', {}]], { files: twice, imports }), [REFUSED], 'two files fit');
});
