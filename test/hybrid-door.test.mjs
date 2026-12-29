// #4256: the code routes of a migration plan, as a setup for the shared pdd.door.v2 Host, and the review cases run through it.
import assert from 'node:assert/strict';
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { doorSetup, resolveHybrid } from '../runtime-jit/hybrid-host.mjs';
import { runDoor } from './helpers/door-host.mjs';
import { items, PLANS, repo } from './helpers/review-4256-repo.mjs';

const DB = items([['tea', 1], ['jam', 9]]);
const REFUSED = 'door-application-error';
const build = (root, { plan = PLANS.all, resources = DB, batch = plan.batches.at(-1).id } = {}) =>
  doorSetup({ root, resources, hybrid: resolveHybrid({ root, plan, batch, resources }) });
async function run(root, calls, options) {
  const door = build(root, options);
  assert.deepEqual(door.diagnostics, []);
  return runDoor(root, door, calls.map(([op, input]) => [door.routes.find(route => route.op === op).prompt, op, input]));
}
const shop = (t, name) => {
  const from = fileURLToPath(new URL(`./fixtures/migration-plan/${name}/`, import.meta.url));
  const root = mkdtempSync(join(tmpdir(), 'pdd-hybrid-door-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(from, 'repo'), root, { recursive: true });
  return { root, plan: file => JSON.parse(readFileSync(join(from, file), 'utf8')) };
};
const stockDb = grants => ({ 'inventory-db': { kind: 'simulation', adapter: 'src/db.js', grants, seed: { tables: { items: { columns: ['sku', 'stock'], rows: [["O'Neil tea", 3], [null, 0.5]] } } } } });

test('the plan of the shop gives one setup, its database and its routes', t => {
  const { root, plan } = shop(t, 'shop');
  const record = plan('expected-checkout-active-pricing.json');
  const door = build(root, { plan: record, resources: stockDb(['read', 'write']), batch: 'batch:src/checkout.js' });
  assert.deepEqual(door.diagnostics, []);
  assert.deepEqual(door.setup.modules['prompts/inventory.prompt.md'], { file: 'src/inventory.js', operations: { reserve: ['sku', 'qty'] } });
  assert.deepEqual(door.setup.modules['prompts/db.prompt.md'].swap, { kind: 'database', resource: 'inventory-db' });
  assert.equal(door.setup.file, 'src/inventory.js');
  assert.deepEqual(door.setup.declared_errors, ['OUT_OF_STOCK']);
  assert.ok(door.setup.file_hashes['src/inventory.js'] && door.setup.file_hashes['src/db.js']);
  assert.deepEqual(door.databases, { 'inventory-db': {
    seed: `create table "items" ("sku", "stock");\ninsert into "items" values ('O''Neil tea', 3);\ninsert into "items" values (null, 0.5);`,
    grants: { read: true, write: true },
  } });
  assert.deepEqual(door.routes, [{
    prompt: 'prompts/inventory.prompt.md', op: 'reserve', errors: ['OUT_OF_STOCK'], actions: ['sql.local_query'],
    db_grants: { 'inventory-db': { read: true, write: true } },
  }]);
});

test('a second checkout in one case finds the stock gone, and a new case starts again', async t => {
  const { root, plan } = shop(t, 'shop');
  const door = build(root, { plan: plan('expected-checkout-active-pricing.json'), resources: stockDb(['read', 'write']), batch: 'batch:src/checkout.js' });
  const reserve = ['prompts/inventory.prompt.md', 'reserve', { sku: "O'Neil tea", qty: 2 }];
  for (let i = 0; i < 2; i += 1) assert.deepEqual(await runDoor(root, door, [reserve, reserve]), [{ result: null }, { error: { code: 'OUT_OF_STOCK' } }]);
});

test('a setup that cannot be right is not given', t => {
  const root = repo(t);
  const code = change => {
    const plan = structuredClone(PLANS.all);
    change(plan);
    const door = build(root, { plan });
    assert.deepEqual([door.ok, door.setup, door.routes], [false, null, []]);
    return door.diagnostics[0].code;
  };
  const link = (path, specifier, to) => ({ from: path, to, kind: 'import', required: true, path, line: 1, specifier, names: [], target: to });
  assert.equal(code(plan => plan.edges.push(link('src/stock.js', '@/x', 'src/db.js'), link('src/page.js', '@/x', 'src/big.js'))), 'import-ambiguous');
  assert.equal(code(plan => { plan.build_inputs = Array.from({ length: 300 }, (_, i) => ({ path: `t${i}.json`, sha256: '0'.repeat(64) })); }), 'setup-too-large');
  const seed = build(root, { resources: items([[{ no: 'object' }, 1]]) });
  assert.deepEqual([seed.setup, seed.diagnostics[0].code], [null, 'resource-invalid']);
  const blocked = build(root, { plan: PLANS.prerequisite, batch: 'batch:src/checkout.js', resources: {} });
  assert.deepEqual([blocked.setup, blocked.diagnostics[0].code], [null, 'no-code-route'], 'pricing reads a file that nobody declared');
});

test('a changed file refuses the setup', async t => {
  const root = repo(t);
  const door = build(root);
  writeFileSync(join(root, 'src/db.js'), 'export {};\n');
  const [outcome] = await runDoor(root, door, [['prompts/stock.prompt.md', 'names', {}]]);
  assert.equal(outcome.error.code, 'door-hash-mismatch');
});

// What the real code gives, or a refusal. Never another answer.
for (const [name, op, input, expected] of [
  ['an argument that is left out', 'total', { price: 5 }, { result: 5 }],
  ['an optional argument that is left out', 'label', { amount: 5 }, { result: '5.00' }],
  ['an argument in the middle', 'middle', { a: 1, c: 5 }, { result: [1, -1, 5] }],
  ['a typed `this` parameter', 'scaled', { a: 3, b: 1 }, { result: 31 }],
  ['a database that is used without await', 'reserve', { sku: 'tea', qty: 5 }, REFUSED],
  ['a field that is read before the reply', 'stock', { sku: 'tea' }, REFUSED],
  ['parameters one by one', 'low', { sku: 'tea', max: 5 }, { result: 1 }],
  ['a constant from the database module', 'page', {}, REFUSED],
  ['insert ... returning', 'add', { sku: 'new' }, { result: 'added' }],
  ['a comment before select', 'count', {}, { result: 2 }],
  ['a select that uses replace()', 'names', {}, { result: ['jam', 'tEa'] }],
  ['another function of the database module', 'move', {}, REFUSED],
  ['a 200 KB result', 'big', { size: 200_000 }, { result: 'x'.repeat(200_000) }],
  ['a function that uses a constant', 'plain', { n: 3 }, { result: 6 }],
]) {
  test(`through the Host: ${name}`, async t => {
    const [outcome] = await run(repo(t), [[op, input]]);
    assert.deepEqual(outcome, expected === REFUSED ? { error: { code: REFUSED } } : expected);
  });
}

test('through the Host: the TypeScript shop', async t => {
  const { root, plan } = shop(t, 'shop-ts');
  const lines = [{ sku: 'tea', qty: 2, price: 3 }];
  assert.deepEqual(await run(root, [['quote', { lines }]], { plan: plan('expected-checkout.json'), resources: {} }), [{ result: 6 }]);
});
