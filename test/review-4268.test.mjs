// Review of #4268 at b628a681f. Every test here fails on that commit.
// Run: node --test test/review-4268.test.mjs
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { captureCases } from '../runtime-jit/case-capture.mjs';
import { isolationLevel } from '../runtime-jit/hybrid-host.mjs';
import { generatePromptBatch } from '../runtime-jit/migration-batch.mjs';
import { captureRepository, discoverOperations } from '../runtime-jit/operations.mjs';

const SHOP = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const plan = name => JSON.parse(readFileSync(join(SHOP, name), 'utf8'));
const skip = isolationLevel() ? false : 'this Node has no permission model';
const sha = text => createHash('sha256').update(text).digest('hex');
function shop(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-review-4268-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(SHOP, 'repo'), root, { recursive: true });
  return root;
}
// Replace a file and pin it again in a copy of the plan, as a fresh plan would.
function edit(root, record, path, text) {
  writeFileSync(join(root, path), text);
  const copy = structuredClone(record);
  for (const batch of copy.batches) for (const ref of batch.contract_refs) for (const pin of ref.pins ?? []) if (pin.path === path) pin.sha256 = sha(text);
  for (const module of copy.modules) for (const file of module.files) if (file.path === path) file.sha256 = sha(text);
  return copy;
}

// --- Projects that are not being migrated. These are what `pdd jit` and `pdd test --jit` read today. ---
const source = (path, value) => ({ path, bytes: Buffer.from(typeof value === 'string' ? value : JSON.stringify(value)) });
const checks = value => ({ entry_path: 'prompts/cart.prompt.md', steps: value.map(([id, input, answer]) => ({ id, op: 'add', input, checks: { 1: [['result', '', '=', answer]] } })) });
const PROMPT = source('prompts/cart.prompt.md', '# Cart\n\nAdd one item and say how many of it the cart holds.\n');

test('1. adding tea twice expects 1, then 2, so a program that always answers 1 cannot pass', () => {
  const [row] = discoverOperations({ sources: [PROMPT, source('tests/cart.json', checks([['first', { sku: 'tea' }, { count: 1 }], ['second', { sku: 'tea' }, { count: 2 }], ['cake', { sku: 'cake' }, { count: 1 }]]))] });
  const wrong = () => ({ count: 1 });
  const failed = row.vectors.filter(vector => JSON.stringify(vector.expected) !== JSON.stringify(wrong(vector.input)));
  assert.equal(failed.length, 1, `the wrong program passes all ${row.vectors.length} remaining checks`);
});

test('2. the same answer with its keys in another order is not a different answer', () => {
  const sources = [PROMPT, source('tests/a.json', checks([['one', { sku: 'tea' }, { count: 1, sku: 'tea' }]])), source('tests/b.json', checks([['one', { sku: 'tea' }, { sku: 'tea', count: 1 }]]))];
  const [row] = discoverOperations({ sources });
  assert.ok(row.vectors.length > 0, 'both tests were dropped, so nothing can be compiled');
});

// --- Capture. Nothing calls it yet. ---
const kase = (case_id, module, steps, more = {}) => ({ case_id, module, origin: 'request', ref: 'request', summary: `Case ${case_id}.`, held_out: false, steps, ...more });
const HELD = { origin: 'challenge', ref: 'challenge', held_out: true };
const quote = (step_id, qty) => ({ step_id, operation: 'quote', input: { lines: [{ qty, price: 5 }] } });
const capturePricing = (root, code, cases) => captureCases({ root, plan: edit(root, plan('expected-pricing.json'), 'src/pricing.js', code), batch: 'batch:src/pricing.js', cases });

test('3. a value the code keeps in memory between steps is not lost', { skip, todo: 'one process per case is not designed yet' }, async t => {
  const out = await capturePricing(shop(t), 'let orders = 0;\nexport function quote(lines) {\n  orders += lines.length;\n  return orders;\n}\n',
    [kase('two-orders', 'src/pricing.js', [quote('first', 1), quote('second', 2)]), kase('one-order', 'src/pricing.js', [quote('only', 3)], HELD)]);
  if (!out.ok) return; // refusing to freeze it is fine too
  assert.deepEqual(out.inventory.cases[0].steps.map(s => s.outcome.result), [1, 2]);
});

test('4. an answer that contains today\'s date is not frozen as a fact', { skip, todo: 'the second run needs a moved clock' }, async t => {
  const out = await capturePricing(shop(t), "export function quote(lines) {\n  return new Date().toISOString().slice(0, 10) + ' x' + lines.length;\n}\n",
    [kase('today', 'src/pricing.js', [quote('only', 1)]), kase('today-two', 'src/pricing.js', [quote('only', 2)], HELD)]);
  assert.equal(out.ok, false, `frozen as ${out.inventory?.cases[0].steps[0].outcome.result}`);
});

const seeded = seed => ({ 'inventory-db': { kind: 'simulation', adapter: 'src/db.js', grants: ['read', 'write'], seed } });
const buy = qty => [{ step_id: 'buy', operation: 'checkout', input: { cart: { lines: [{ sku: 'tea', qty, price: 7 }] } } }];
test('5. a 64-bit ID in a table does not crash capture', { skip }, async t => {
  const sql = "create table items (sku text, stock integer); insert into items values ('tea', 3); create table events (id integer); insert into events values (1234567890123456789);";
  await assert.doesNotReject(captureCases({ root: shop(t), plan: plan('expected-checkout.json'), batch: 'batch:src/checkout.js', resourceSets: { default: seeded({ sql }) },
    cases: [kase('one', 'src/checkout.js', buy(1)), kase('two', 'src/checkout.js', buy(2), HELD)] }));
});

test('6. once the tests are accepted, pdd jit still knows each case\'s starting stock', { skip }, async t => {
  const root = shop(t);
  const record = plan('expected-checkout.json');
  const stock = n => seeded({ tables: { items: { columns: ['sku', 'stock'], rows: [['tea', n]] } } });
  const { inventory } = await captureCases({ root, plan: record, batch: 'batch:src/checkout.js', resourceSets: { three: stock(3), one: stock(1) },
    cases: [kase('two-of-three', 'src/checkout.js', buy(2), { resource_set: 'three' }), kase('two-of-one', 'src/checkout.js', buy(2), { resource_set: 'one' }), kase('all', 'src/checkout.js', buy(3), { resource_set: 'three', ...HELD })] });
  const staged = await generatePromptBatch({ root, plan: record, batch: 'batch:src/checkout.js', cases: inventory, provider: async ({ request }) => ({ modules: request.modules.map(m => ({ module: m.module, prompt: '# Checkout\n', story: { title: 'Check out', role: 'As a shop owner, I want checkout to work, so that I get paid.' } })) }) });
  const manifest = JSON.parse(readFileSync(join(root, staged.stage_dir, 'manifest.json'), 'utf8'));
  for (const file of [...manifest.staged, ...manifest.local_comparisons]) {
    mkdirSync(dirname(join(root, file.target)), { recursive: true });
    cpSync(join(root, file.path), join(root, file.target));
  }
  const [row] = discoverOperations({ sources: captureRepository(root).sources }); // the call pdd jit makes
  const starts = row.vectors.map(v => JSON.stringify([v.input, v.world ?? null, v.resources ?? null]));
  assert.deepEqual([starts.length, new Set(starts).size], [3, 3], 'each of the three tests needs its own starting state');
});
