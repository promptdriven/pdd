// #4262: capture what the original code does, from a clean state each time, and freeze it as a
// pdd.case-inventory.v1 record that #4137 can generate from.

import assert from 'node:assert/strict';
import test from 'node:test';
import { createHash } from 'node:crypto';
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { captureCases, resolveCapture } from '../runtime-jit/case-capture.mjs';
import { generatePromptBatch, inventoryId } from '../runtime-jit/migration-batch.mjs';
import { isolationLevel } from '../runtime-jit/hybrid-host.mjs';

const SHOP = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const plan = name => JSON.parse(readFileSync(join(SHOP, name), 'utf8'));
const CHECKOUT = 'batch:src/checkout.js';
const PRICING = 'batch:src/pricing.js';
const sha = text => createHash('sha256').update(text).digest('hex');
const skip = isolationLevel() ? false : 'this Node has no permission model';

function repo(t) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-capture-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  cpSync(join(SHOP, 'repo'), dir, { recursive: true });
  return dir;
}

// Replace a file and repin it in a copy of the plan, as a fresh plan would.
function edit(root, record, path, text) {
  writeFileSync(join(root, path), text);
  const copy = structuredClone(record);
  for (const batch of copy.batches) for (const ref of batch.contract_refs) for (const pin of ref.pins ?? []) if (pin.path === path) pin.sha256 = sha(text);
  for (const module of copy.modules) for (const file of module.files) if (file.path === path) file.sha256 = sha(text);
  return copy;
}

const teas = stock => ({
  'inventory-db': {
    kind: 'simulation', adapter: 'src/db.js', grants: ['read', 'write'],
    seed: { tables: { items: { columns: ['sku', 'stock'], rows: [['tea', stock]] } } },
  },
});
const SETS = { 'three-teas': teas(3), 'one-tea': teas(1) };
const cart = (...lines) => ({ cart: { lines } });
const tea = (qty, price) => ({ sku: 'tea', qty, price });
const spec = (case_id, resource_set, steps, more = {}) => ({
  case_id, module: 'src/checkout.js', origin: 'request', ref: 'request: keep checkout working',
  summary: `Case ${case_id}.`, held_out: false, resource_set, steps, ...more,
});
const buy = (step_id, input, expect) => ({ step_id, operation: 'checkout', input, ...(expect ? { expect } : {}) });
const SPECS = [
  spec('buy-two-of-three', 'three-teas', [buy('buy', cart(tea(2, 7)))]),
  spec('buy-two-of-one', 'one-tea', [buy('buy', cart(tea(2, 7)))]),
  spec('two-single-lines', 'three-teas', [buy('buy', cart(tea(1, 7), tea(1, 7)))], { origin: 'challenge', ref: 'challenge: split lines', held_out: true }),
];
const reads = (read, write) => [{ resource: 'inventory-db', access: 'read', count: read }, { resource: 'inventory-db', access: 'write', count: write }];

test('the original checkout is captured twice from a clean state and frozen', { skip }, async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const spawns = [];
  const out = await captureCases({ root, plan: record, batch: CHECKOUT, cases: SPECS, resourceSets: SETS, onSpawn: call => spawns.push(call) });
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  const { inventory } = out;
  assert.equal(inventory.inventory_id, inventoryId(inventory));
  assert.deepEqual(inventory.cases.map(c => [c.case_id, c.runs, c.steps[0].outcome, c.steps[0].effects]), [
    ['buy-two-of-three', 2, { status: 'returned', result: { total: 14 } }, reads(1, 1)],
    ['buy-two-of-one', 2, { status: 'domain-error', error: { code: 'OUT_OF_STOCK' } }, reads(1, 0)],
    ['two-single-lines', 2, { status: 'returned', result: { total: 14 } }, reads(2, 2)],
  ]);
  assert.deepEqual(inventory.cases[0].resources.map(r => [r.resource, r.mode]), [['inventory-db', 'simulation']]);
  assert.notEqual(inventory.cases[0].resources[0].digest, inventory.cases[1].resources[0].digest, 'each seed is its own binding');
  assert.deepEqual(inventory.sources.map(s => s.path), ['package.json', 'src/checkout.js', 'src/db.js', 'src/inventory.js', 'src/pricing.js']);
  assert.equal(spawns.length, 6, 'every run of every case starts a fresh process');

  // The same code and cases freeze to the same record.
  const again = await captureCases({ root, plan: record, batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  assert.equal(again.inventory.inventory_id, inventory.inventory_id);

  // #4137 generates from it, and its provider still sees no case.
  const seen = [];
  const provider = async ({ request }) => {
    seen.push(JSON.stringify(request));
    return { modules: request.modules.map(m => ({ module: m.module, prompt: '# Checkout\n', story: { title: 'Check out', role: 'As a shop owner, I want checkout to work, so that I get paid.' } })) };
  };
  const staged = await generatePromptBatch({ root, plan: record, batch: CHECKOUT, cases: inventory, provider });
  assert.equal(staged.status, 'staged', JSON.stringify(staged.diagnostics));
  assert(!seen[0].includes('buy-two-of') && !seen[0].includes('OUT_OF_STOCK'), 'no case or answer reaches the provider');
});

test('a multi-step case keeps state between steps and starts clean on each run', { skip }, async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const steps = [buy('first', cart(tea(1, 7))), buy('second', cart(tea(1, 7)))];
  const cases = [...SPECS, spec('one-then-none', 'one-tea', steps)];
  const out = await captureCases({ root, plan: record, batch: CHECKOUT, cases, resourceSets: SETS });
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  const [, , , multi] = out.inventory.cases;
  assert.deepEqual(multi.steps.map(s => [s.step_id, s.outcome, s.effects]), [
    ['first', { status: 'returned', result: { total: 7 } }, reads(1, 1)],
    ['second', { status: 'domain-error', error: { code: 'OUT_OF_STOCK' } }, reads(1, 0)],
  ]);
});

test('time-dependent code is not frozen, and an unavailable binding blocks capture', { skip }, async t => {
  const root = repo(t);
  const pricing = plan('expected-pricing.json');
  const quote = [
    { case_id: 'quote-one', module: 'src/pricing.js', origin: 'request', ref: 'r', summary: 'One line.', held_out: false, steps: [{ step_id: 'q', operation: 'quote', input: { lines: [{ qty: 1, price: 3 }] } }] },
    { case_id: 'quote-two', module: 'src/pricing.js', origin: 'challenge', ref: 'c', summary: 'Two lines.', held_out: true, steps: [{ step_id: 'q', operation: 'quote', input: { lines: [{ qty: 1, price: 3 }, { qty: 2, price: 1 }] } }] },
  ];
  const stable = await captureCases({ root, plan: pricing, batch: PRICING, cases: quote });
  assert.equal(stable.ok, true, JSON.stringify(stable.diagnostics));
  assert.deepEqual(stable.inventory.cases.map(c => c.steps[0].outcome.result), [3, 5]);
  assert.equal(stable.inventory.cases[0].steps[0].effects, undefined, 'no resource, no effects list');

  const clock = edit(root, pricing, 'src/pricing.js', 'export function quote(lines) {\n  return lines.length + Date.now() + Math.random();\n}\n');
  const drifting = await captureCases({ root, plan: clock, batch: PRICING, cases: quote });
  assert.equal(drifting.inventory, null);
  assert.deepEqual(drifting.diagnostics.map(d => [d.code, d.case]), [['unstable-case', 'quote-one'], ['unstable-case', 'quote-two']]);

  // A local database file that is not there: capture is blocked, nothing stands in for it.
  const record = plan('expected-checkout.json');
  const missing = { gone: { 'inventory-db': { kind: 'sqlite', adapter: 'src/db.js', database: 'data/none.db', grants: ['read', 'write'] } } };
  const blocked = await captureCases({ root, plan: record, batch: CHECKOUT, resourceSets: missing,
    cases: SPECS.map(s => ({ ...s, resource_set: 'gone' })) });
  assert.equal(blocked.inventory, null);
  assert.deepEqual([...new Set(blocked.diagnostics.map(d => `${d.code} ${d.error}`))], ['capture-failed resource-unavailable']);
});

test('a broken implementation cannot overwrite an approved expectation', { skip }, async t => {
  const root = repo(t);
  const pricing = plan('expected-pricing.json');
  const broken = edit(root, pricing, 'src/pricing.js', 'export function quote(lines) {\n  return lines.reduce((sum, line) => sum + line.price * line.qty, 1);\n}\n');
  const approved = { status: 'returned', result: 0 };
  const out = await captureCases({ root, plan: broken, batch: PRICING, cases: [
    { case_id: 'quote-empty', module: 'src/pricing.js', origin: 'existing-test', ref: 'tests/runtime/pricing.json', summary: 'No lines cost 0.', held_out: false,
      steps: [{ step_id: 'q', operation: 'quote', input: { lines: [] }, expect: approved }] },
  ] });
  assert.equal(out.inventory, null);
  assert.deepEqual(out.diagnostics, [{
    code: 'observation-conflict', case: 'quote-empty', step: 'q', expected: approved, observed: { status: 'returned', result: 1 },
    message: 'Case quote-empty step q: the original code disagrees with the approved expectation. The approved value is kept; review the difference.',
  }]);
});

test('hidden I/O, a stale build, a skipped operation and a bad spec are refused', { skip }, async t => {
  const root = repo(t);
  const pricing = plan('expected-pricing.json');
  const quote = (case_id, more = {}) => ({ case_id, module: 'src/pricing.js', origin: 'request', ref: 'r', summary: 'A quote.', held_out: false,
    steps: [{ step_id: 'q', operation: 'quote', input: { lines: [] } }], ...more });

  const sneaky = edit(root, pricing, 'src/pricing.js', "import { writeFileSync } from 'node:fs';\nexport function quote(lines) {\n  writeFileSync('leak.txt', 'x');\n  return 0;\n}\n");
  const io = await captureCases({ root, plan: sneaky, batch: PRICING, cases: [quote('quote-empty')] });
  assert.deepEqual(io.diagnostics.map(d => [d.code, d.error]), [['capture-failed', 'isolation-refused']]);

  const fresh = repo(t);
  writeFileSync(join(fresh, 'package.json'), readFileSync(join(fresh, 'package.json'), 'utf8') + '\n');
  const stale = await captureCases({ root: fresh, plan: pricing, batch: PRICING, cases: [quote('quote-empty')] });
  assert.deepEqual(stale.diagnostics.map(d => [d.code, d.error]), [['capture-failed', 'source-changed']]);

  // Only one starting state and input, and no held-out challenge: the record is not frozen.
  const thin = await captureCases({ root: repo(t), plan: pricing, batch: PRICING, cases: [quote('quote-empty')] });
  assert.deepEqual(thin.diagnostics.map(d => d.code), ['thin-coverage', 'missing-challenge']);

  const bad = await captureCases({ root: repo(t), plan: pricing, batch: PRICING, cases: [quote('quote-x', { module: 'src/checkout.js' }), quote('Bad Id')] });
  assert.deepEqual(bad.diagnostics.map(d => d.code), ['case-invalid', 'case-invalid']);
  const rule = await captureCases({ root: repo(t), plan: pricing, batch: PRICING, cases: [quote('quote-empty')], results: { 'src/inventory.js#reserve': { undefined: 'null' } } });
  assert.deepEqual(rule.diagnostics.map(d => d.code), ['result-rule-invalid']);
  const once = await captureCases({ root: repo(t), plan: pricing, batch: PRICING, cases: [quote('quote-empty')], runs: 1 });
  assert.deepEqual(once.diagnostics.map(d => d.code), ['runs-invalid']);
});

test('capture routes pin the batch and every file of the code it calls', t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const capture = resolveCapture({ root, plan: record, batch: CHECKOUT, resources: teas(3) });
  assert.deepEqual(capture.original, ['src/checkout.js#checkout']);
  const route = capture.routes['src/checkout.js#checkout'];
  assert.deepEqual(route.pins.map(p => p.path), ['src/checkout.js', 'src/db.js', 'src/inventory.js', 'src/pricing.js']);
  assert.deepEqual(route.adapters, { 'src/db.js': 'inventory-db' });
  assert.deepEqual(route.domain_errors, ['OUT_OF_STOCK']);
  assert.equal(route.blocked, undefined);
  // With pricing active as a prompt, there is no whole original code to capture.
  const active = resolveCapture({ root, plan: plan('expected-checkout-active-pricing.json'), batch: CHECKOUT, resources: teas(3) });
  assert.deepEqual(active.routes['src/checkout.js#checkout'].blocked, ['prompt-dependency']);
});
