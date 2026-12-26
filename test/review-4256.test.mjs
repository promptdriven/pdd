// Review of #4256 at 32539aaff. Every numbered test fails on that commit. The controls at the end pass, and should keep passing.
// Run: node --test test/review-4256.test.mjs
import assert from 'node:assert/strict';
import { createSocket } from 'node:dgram';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { DatabaseSync } from 'node:sqlite';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { createCodeExecutor, isolationLevel, resolveHybrid } from '../runtime-jit/hybrid-host.mjs';

const skip = isolationLevel() ? false : 'this Node has no permission model';
const stub = name => `export async function ${name}(sql, params) { throw new Error('no database'); }\n`;
const FILES = {
  'package.json': '{ "name": "review", "type": "module" }\n',
  'src/db.js': ['query', 'all', 'get', 'run'].map(stub).join('') + 'export async function transaction(work) { throw new Error(\'no database\'); }\nexport const PAGE = 1;\n',
  'src/args.ts': `export function total(price: number, qty: number = 1): number { return price * qty; }
export function label(amount: number, currency?: string): string { return currency === undefined ? amount.toFixed(2) : amount.toFixed(2) + ' ' + currency; }
export function middle(a: number, b?: number, c = 3): number[] { return [a, b ?? -1, c]; }
export function scaled(this: void, a: number, b: number): number { return a * 10 + b; }
`,
  'src/stock.js': `import { all, get, query, run, transaction } from './db.js';
export async function place(sku) {
  try {
    await run('BEGIN');
    await run('update items set stock = stock - 1 where sku = ?', [sku]);
    await run('COMMIT');
    return 'placed';
  } catch (error) { await run('ROLLBACK'); throw error; }
}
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
export async function low(sku, max) { return (await all('select sku from items where sku = ? and stock < ?', sku, max)).length; }
export async function add(sku) {
  const row = await get('insert into items values (?, 0) returning sku, stock', [sku]);
  return row.stock === 0 ? 'added' : 'not added';
}
export async function count() { return (await all('/* report */ select sku from items', [])).length ?? 0; }
export async function clear() {
  await query('with old as (select sku from items where stock < 5) delete from items where sku in (select sku from old)', []);
  return (await query('select sku from items', [])).length;
}
export async function names() {
  const rows = await query("with x as (select replace(sku, 'e', 'E') as sku from items) select sku from x order by sku", []);
  return rows.map(row => row.sku);
}
export async function move() { return transaction(async () => 1); }
`,
  'src/page.js': "import { all, PAGE } from './db.js';\nexport async function page() { return (await all('select sku from items order by sku', [])).slice(0, PAGE).map(row => row.sku); }\n",
  'src/net.js': `export async function rate() { try { return await (await fetch('http://127.0.0.1:9/')).json(); } catch { return { rate: 1 }; } }
export async function pay() { try { await fetch('http://127.0.0.1:9/'); } catch { throw new Error('PAYMENT_FAILED'); } return 'paid'; }
`,
  'src/lookup.js': `import { Resolver } from 'node:dns';
import { query } from './db.js';
export async function lookup(port) {
  await query('select 1', []);
  const resolver = new Resolver();
  resolver.setServers(['127.0.0.1:' + port]);
  return new Promise(done => resolver.resolveMx('customer.example', () => done('asked')));
}
`,
  'src/audit.js': "import { DatabaseSync } from 'node:sqlite';\nimport { query } from './db.js';\nconst log = new DatabaseSync('data/audit.db');\nexport async function audit(line) { await query('select 1', []); log.prepare('insert into log values (?)').run(line); return 'ok'; }\n",
  'src/big.js': "export function big(size) { return 'x'.repeat(size); }\n",
  'src/forms.js': 'const cache = work => work;\nfunction later(n) { return n * 2; }\nexport { later };\nexport const wrapped = cache(async n => n * 2);\nexport function rest(...n) { return n.length; }\nexport class Quote { constructor(n) { this.n = n; } }\nexport const TAX = 2;\nexport function plain(n) { return n * TAX; }\n',
  'src/barrel.js': "export * from './big.js';\n",
  'src/root.js': `import { label, middle, scaled, total } from './args.ts';
import { add, clear, count, low, move, names, place, reserve, stock } from './stock.js';
import { page } from './page.js';
import { pay, rate } from './net.js';
import { lookup } from './lookup.js';
import { audit } from './audit.js';
import { big } from './big.js';
import { later, plain, Quote, rest, TAX, wrapped } from './forms.js';
import { big as again } from './barrel.js';
export function root() { return [label, middle, scaled, total, add, clear, count, low, move, names, place, reserve, stock, page, lookup, pay, rate, audit, big, later, plain, Quote, rest, TAX, wrapped, again]; }
`,
  // Two batches: checkout waits for pricing, which reads a file the plan did not declare.
  'src/pricing.js': "import { readFileSync } from 'node:fs';\nexport function quote(n) { return n * JSON.parse(readFileSync('rates.json', 'utf8')).rate; }\n",
  'src/checkout.js': "import { quote } from './pricing.js';\nexport function checkout(n) { return quote(n); }\n",
  'rates.json': '{ "rate": 2 }\n',
  // dashboard becomes a prompt, report stays code, and tax is already a prompt.
  'src/tax.js': 'export function tax(n) { return n / 10; }\n',
  'src/report.js': "import { tax } from './tax.js';\nexport function report(n) { return n + tax(n); }\n",
  'src/dashboard.js': "import { report } from './report.js';\nexport function dashboard(n) { return report(n); }\n",
};
// Real planner output for these files, saved so that the tests need no Rust build.
const SAVED = new URL('./fixtures/review-4256-plans.json', import.meta.url);
const PLANS = JSON.parse(readFileSync(SAVED, 'utf8'));

function repo(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-review-4256-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const [path, text] of Object.entries(FILES)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  return root;
}
const items = (rows, grants = ['read', 'write']) => ({ db: { kind: 'simulation', adapter: 'src/db.js', grants, seed: { tables: { items: { columns: ['sku', 'stock'], rows } } } } });
const RESERVE_NULL = { 'src/stock.js#reserve': { undefined: 'null' } };
async function run(root, calls, { plan = PLANS.all, resources = items([['tea', 1], ['jam', 9]]), results = RESERVE_NULL, limits } = {}) {
  const hybrid = resolveHybrid({ root, plan, batch: plan.batches.at(-1).id, resources, results });
  const scenario = await createCodeExecutor({ root, hybrid, resources, limits }).openScenario();
  const outcomes = [];
  try {
    for (const [route, input] of calls) {
      const [path, operation] = route.split('#');
      outcomes.push((await scenario.call({ path, operation, input })).outcome);
    }
  } finally { scenario.close(); }
  return { hybrid, outcomes };
}

test('1. an argument that is left out stays left out', { skip }, async t => {
  const { outcomes } = await run(repo(t), [['src/args.ts#total', { price: 5 }], ['src/args.ts#label', { amount: 5 }], ['src/args.ts#middle', { a: 1, c: 5 }]]);
  assert.deepEqual(outcomes.map(o => o.result), [5, '5.00', [1, -1, 5]]);
});

test('1. a typed `this` parameter does not shift the arguments', { skip }, async t => {
  const { outcomes } = await run(repo(t), [['src/args.ts#scaled', { a: 3, b: 1 }]]);
  assert.equal(outcomes[0].result, 31);
});

test('1. the TypeScript shop runs quote(lines) the way checkout.ts calls it', { skip }, async t => {
  const shop = fileURLToPath(new URL('./fixtures/migration-plan/shop-ts/', import.meta.url));
  const root = mkdtempSync(join(tmpdir(), 'pdd-review-4256-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(shop, 'repo'), root, { recursive: true });
  const plan = JSON.parse(readFileSync(join(shop, 'expected-checkout.json'), 'utf8'));
  const { outcomes } = await run(root, [['src/lib/pricing.ts#quote', { lines: [{ sku: 'tea', qty: 2, price: 3 }] }]], { plan, resources: {}, results: {} });
  assert.deepEqual(outcomes[0], { status: 'returned', result: 6 });
});

const table = (root, path, sql) => {
  mkdirSync(join(root, 'data'), { recursive: true });
  const db = new DatabaseSync(join(root, path));
  try { return sql.startsWith('select') ? db.prepare(sql).all().map(row => ({ ...row })) : db.exec(sql); } finally { db.close(); }
};
test('2. a local SQLite file is unchanged when the code commits', { skip }, async t => {
  const root = repo(t);
  table(root, 'data/shop.db', "create table items (sku, stock); insert into items values ('tea', 10)");
  const resources = { db: { kind: 'sqlite', adapter: 'src/db.js', database: 'data/shop.db', grants: ['read', 'write'] } };
  await run(root, [['src/stock.js#place', { sku: 'tea' }], ['src/stock.js#place', { sku: 'tea' }]], { resources });
  assert.deepEqual(table(root, 'data/shop.db', 'select stock from items'), [{ stock: 10 }]);
});

test('2. code cannot write a database that nobody declared', { skip }, async t => {
  const root = repo(t);
  table(root, 'data/audit.db', 'create table log (line)');
  await run(root, [['src/audit.js#audit', { line: 'reserved tea' }]]);
  assert.deepEqual(table(root, 'data/audit.db', 'select * from log'), []);
});

test('2. a DNS lookup through its own resolver does not leave the process', { skip }, async t => {
  const socket = createSocket('udp4');
  t.after(() => socket.close());
  let packets = 0;
  socket.on('message', () => { packets += 1; });
  await new Promise(ready => socket.bind(0, '127.0.0.1', ready));
  await run(repo(t), [['src/lookup.js#lookup', { port: socket.address().port }]], { limits: { timeMs: 1000 } });
  assert.equal(packets, 0);
});

// The executor may refuse these. It must not report `returned` with a value the real code does not give.
for (const [name, route, input, real] of [
  ['the db module is used without await, so out of stock looks like a success', 'src/stock.js#reserve', { sku: 'tea', qty: 5 }, 'throws OUT_OF_STOCK'],
  ['a field is read before the reply arrives', 'src/stock.js#stock', { sku: 'tea' }, 1],
  ['parameters are passed one by one', 'src/stock.js#low', { sku: 'tea', max: 5 }, 1],
  ['a constant comes from the db module', 'src/page.js#page', {}, ['jam']],
  ['insert ... returning', 'src/stock.js#add', { sku: 'new' }, 'added'],
  ['a comment before select', 'src/stock.js#count', {}, 2],
]) {
  test(`3. no wrong answer when ${name}`, { skip }, async t => {
    const { outcomes: [outcome] } = await run(repo(t), [[route, input]]);
    if (outcome.status === 'returned') assert.deepEqual(outcome.result, real);
  });
}

test('4. an answer that follows a refused network call is not the code\'s real answer', { skip }, async t => {
  const { outcomes } = await run(repo(t), [['src/net.js#rate', {}], ['src/net.js#pay', {}]]);
  assert.deepEqual(outcomes.map(o => o.error?.code), ['isolation-refused', 'isolation-refused']);
});

test('5. selecting pricing together with checkout does not hide that pricing reads a file', { skip }, t => {
  const plan = PLANS.prerequisite;
  const hybrid = resolveHybrid({ root: repo(t), plan, batch: 'batch:src/checkout.js' });
  assert.deepEqual(hybrid.diagnostics.map(d => d.code), ['undeclared-effect']);
});

for (const key of ['src/forms.js#later', 'src/forms.js#wrapped', 'src/forms.js#rest', 'src/forms.js#Quote', 'src/forms.js#TAX', 'src/barrel.js#big']) {
  test(`6. ${key} is not offered to the prompt when every call to it is refused`, { skip }, async t => {
    const { hybrid, outcomes: [outcome] } = await run(repo(t), [[key, { n: 3 }]]);
    const offered = Object.hasOwn(hybrid.operations[0].called_interfaces, key);
    assert.ok(!offered || outcome.status === 'returned', `offered with params ${JSON.stringify(hybrid.operations[0].called_interfaces[key]?.params)}, then ${outcome.error?.code}`);
  });
}

test('7. a delete that starts with WITH needs the write grant', { skip }, async t => {
  const { outcomes } = await run(repo(t), [['src/stock.js#clear', {}]], { resources: items([['tea', 3], ['jam', 9]], ['read']) });
  assert.equal(outcomes[0].status, 'refused', `a read-only binding deleted a row, ${outcomes[0].result} left`);
});

// The process can exit before a large message is sent, so one call sometimes works. Ten show it.
test('8. a 200 KB result arrives, ten times', { skip }, async t => {
  const { outcomes } = await run(repo(t), Array(10).fill(['src/big.js#big', { size: 200_000 }]));
  assert.deepEqual(outcomes.map(o => o.result?.length ?? o.error.code), Array(10).fill(200_000));
});

test('9. local code that calls a prompt is not reported as changed source', { skip }, async t => {
  const { outcomes } = await run(repo(t), [['src/report.js#report', { n: 100 }]], { plan: PLANS.prompt, resources: {}, results: {} });
  assert.notEqual(outcomes[0].error?.code, 'source-changed', 'nothing changed: src/tax.js is a prompt now, and local code cannot call one yet');
});

// --- Controls. These pass today and guard against a fix that refuses too much. ---
test('control: a select that uses replace() returns its rows', { skip }, async t => {
  assert.deepEqual((await run(repo(t), [['src/stock.js#names', {}]])).outcomes[0], { status: 'returned', result: ['jam', 'tEa'] });
});
test('control: importing a constant does not block the caller or its other calls', { skip }, async t => {
  const { hybrid, outcomes } = await run(repo(t), [['src/forms.js#plain', { n: 3 }]]);
  assert.deepEqual([hybrid.operations[0].blocked, outcomes[0]], [undefined, { status: 'returned', result: 6 }]);
});
test('control: another function in the db module is refused only when it is called', { skip }, async t => {
  const { outcomes } = await run(repo(t), [['src/stock.js#names', {}], ['src/stock.js#move', {}]]);
  assert.deepEqual(outcomes.map(o => o.status), ['returned', 'refused']);
});
