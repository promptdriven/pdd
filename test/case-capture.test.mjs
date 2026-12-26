// #4262: capture what the original code does, from a clean state each time, and freeze it as a
// pdd.case-inventory.v1 record that #4137 can generate from.

import assert from 'node:assert/strict';
import test from 'node:test';
import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { cpSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { DatabaseSync } from 'node:sqlite';
import { isDeepStrictEqual } from 'node:util';
import { fileURLToPath } from 'node:url';
import { captureCases, resolveCapture } from '../runtime-jit/case-capture.mjs';
import { generatePromptBatch, inventoryId, stagedSources } from '../runtime-jit/migration-batch.mjs';
import { isolationLevel } from '../runtime-jit/hybrid-host.mjs';
import { discoverOperations } from '../runtime-jit/operations.mjs';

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

const items = rows => ({ items: { columns: ['sku', 'stock'], rows } });
const shop = rows => ({
  'inventory-db': { kind: 'simulation', adapter: 'src/db.js', grants: ['read', 'write'], seed: { tables: items(rows) } },
});
const teas = stock => shop([['tea', stock]]);
const SETS = { 'three-teas': teas(3), 'one-tea': teas(1), 'tea-and-cake': shop([['tea', 3], ['cake', 2]]) };
const cart = (...lines) => ({ cart: { lines } });
const tea = (qty, price) => ({ sku: 'tea', qty, price });
const cake = (qty, price) => ({ sku: 'cake', qty, price });
const spec = (case_id, resource_set, steps, more = {}) => ({
  case_id, module: 'src/checkout.js', origin: 'request', ref: 'request: keep checkout working',
  summary: `Case ${case_id}.`, held_out: false, resource_set, steps, ...more,
});
const buy = (step_id, input, expect) => ({ step_id, operation: 'checkout', input, ...(expect ? { expect } : {}) });
const SPECS = [
  spec('buy-two-of-three', 'three-teas', [buy('buy', cart(tea(2, 7)))]),
  spec('buy-two-of-one', 'one-tea', [buy('buy', cart(tea(2, 7)))]),
  spec('two-single-lines', 'three-teas', [buy('buy', cart(tea(1, 7), tea(1, 7)))], { origin: 'challenge', ref: 'challenge: split lines', held_out: true }),
  spec('buy-all-three', 'three-teas', [buy('buy', cart(tea(3, 7)))]),
  spec('tea-and-cake', 'tea-and-cake', [buy('buy', cart(tea(1, 7), cake(2, 4)))]),
  spec('unknown-product', 'three-teas', [buy('buy', cart({ sku: 'coffee', qty: 1, price: 5 }))]),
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
    ['buy-all-three', 2, { status: 'returned', result: { total: 21 } }, reads(1, 1)],
    ['tea-and-cake', 2, { status: 'returned', result: { total: 15 } }, reads(2, 2)],
    ['unknown-product', 2, { status: 'domain-error', error: { code: 'OUT_OF_STOCK' } }, reads(1, 0)],
  ]);
  assert.deepEqual(inventory.cases[0].resources.map(r => [r.resource, r.mode]), [['inventory-db', 'simulation']]);
  assert.notEqual(inventory.cases[0].resources[0].digest, inventory.cases[1].resources[0].digest, 'each seed is its own binding');
  assert.deepEqual(inventory.sources.map(s => s.path), ['package.json', 'src/checkout.js', 'src/db.js', 'src/inventory.js', 'src/pricing.js']);
  assert.equal(spawns.length, 12, 'every run of every case starts a fresh process');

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
  const multi = out.inventory.cases.at(-1);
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

  // A local database file that is not there: capture is blocked before any code runs, and nothing stands in for it.
  const record = plan('expected-checkout.json');
  const missing = { gone: { 'inventory-db': { kind: 'sqlite', adapter: 'src/db.js', database: 'data/none.db', grants: ['read', 'write'] } } };
  let spawns = 0;
  const blocked = await captureCases({ root, plan: record, batch: CHECKOUT, resourceSets: missing, onSpawn: () => { spawns += 1; },
    cases: SPECS.map(s => ({ ...s, resource_set: 'gone' })) });
  assert.equal(blocked.inventory, null);
  assert.deepEqual([blocked.diagnostics.map(d => d.code), spawns], [['resource-unavailable'], 0]);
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

// #4268 review: stronger evidence, blocked batches and the starting stock of each case.

test('declining a blocked batch starts no workers', { skip }, async t => {
  const root = repo(t);
  let spawns = 0;
  const onSpawn = () => { spawns += 1; };
  const result = await captureCases({ root, plan: plan('expected-checkout-blocked.json'), batch: CHECKOUT, cases: SPECS, resourceSets: SETS, onSpawn });
  assert.deepEqual([result.ok, spawns], [false, 0]);
  assert.deepEqual(result.diagnostics.map(d => d.code), ['batch-blocked']);
  // A binding that cannot be used offline stops capture the same way.
  const remote = { live: { 'inventory-db': { kind: 'remote', adapter: 'src/db.js', url: 'postgres://shop', grants: ['read', 'write'] } } };
  const offline = await captureCases({ root, plan: plan('expected-checkout.json'), batch: CHECKOUT, resourceSets: remote, onSpawn,
    cases: SPECS.map(s => ({ ...s, resource_set: 'live' })) });
  assert.deepEqual([offline.ok, offline.diagnostics.map(d => d.code), spawns], [false, ['remote-binding-offline'], 0]);
  // So does a batch whose routes are blocked, such as one that calls an active prompt.
  const active = await captureCases({ root, plan: plan('expected-checkout-active-pricing.json'), batch: CHECKOUT, cases: SPECS, resourceSets: SETS, onSpawn });
  assert.deepEqual([active.ok, active.diagnostics.map(d => d.code), spawns], [false, ['capture-blocked'], 0]);
});

test('pricing selected with checkout runs as pinned original code', { skip }, async t => {
  const root = repo(t);
  const together = await captureCases({ root, plan: plan('expected-checkout-with-pricing.json'), batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  assert.equal(together.ok, true, JSON.stringify(together.diagnostics));
  const alone = await captureCases({ root, plan: plan('expected-checkout.json'), batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  assert.deepEqual(together.inventory.cases.map(c => c.steps), alone.inventory.cases.map(c => c.steps));
  assert.ok(together.inventory.sources.some(s => s.path === 'src/pricing.js'), 'pricing is pinned as original code');
});

test('the trace and final stock show what each purchase did', { skip }, async t => {
  const out = await captureCases({ root: repo(t), plan: plan('expected-checkout.json'), batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  const byId = Object.fromEntries(out.inventory.cases.map(c => [c.case_id, c]));
  const db = 'inventory-db';
  const bought = byId['buy-two-of-three'];
  assert.deepEqual(bought.steps[0].trace, [
    { resource: db, access: 'read', args: ['tea'], result: [{ stock: 3 }] },
    { resource: db, access: 'write', args: [2, 'tea'], result: { changes: 1 } },
  ]);
  assert.deepEqual(bought.resources[0].tables, items([['tea', 3]]));
  assert.deepEqual(bought.final_resources.map(r => [r.resource, r.mode, r.tables]), [[db, 'simulation', items([['tea', 1]])]], 'one tea remains');
  assert.notEqual(bought.final_resources[0].state_digest, bought.resources[0].state_digest);
  const refused = byId['buy-two-of-one'];
  assert.deepEqual(refused.steps[0].trace, [{ resource: db, access: 'read', args: ['tea'], result: [{ stock: 1 }] }]);
  assert.deepEqual(refused.final_resources[0].tables, refused.resources[0].tables, 'a refusal leaves the stock unchanged');
  assert.equal(refused.final_resources[0].state_digest, refused.resources[0].state_digest);
  assert.deepEqual(byId['tea-and-cake'].final_resources[0].tables, items([['tea', 2], ['cake', 0]]));
});

test('the observations distinguish subtracting one from subtracting the requested quantity', { skip }, async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const capture = p => captureCases({ root, plan: p, batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  const baseline = await capture(record);
  assert.ok(baseline.ok, JSON.stringify(baseline.diagnostics));
  const path = 'src/inventory.js';
  const original = readFileSync(join(root, path), 'utf8');
  const wrong = original.replace('[qty, sku]', '[1, sku]');
  assert.notEqual(wrong, original);
  const changed = await capture(edit(root, record, path, wrong));
  // Compare observations only. A file hash change does not identify the behavioral difference.
  if (changed.ok) {
    assert.notDeepEqual(changed.inventory.cases[0].steps, baseline.inventory.cases[0].steps,
      'buying two from three returned 14 both times, but left different stock');
  } else {
    assert.ok(changed.diagnostics.length);
  }
});

// What a reviewer compares: outcomes, resource calls and the stock left, never file hashes.
const observations = inventory => inventory.cases.map(c => ({ case_id: c.case_id, final: c.final_resources ?? null,
  steps: c.steps.map(({ step_id, outcome, effects, trace }) => ({ step_id, outcome, effects, trace: trace ?? null })) }));

test('the cases catch six simple bugs in the shop, one at a time', { skip }, async t => {
  const record = plan('expected-checkout.json');
  const baseline = await captureCases({ root: repo(t), plan: record, batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  assert.ok(baseline.ok, JSON.stringify(baseline.diagnostics));
  const bugs = [
    ['subtract one', 'src/inventory.js', '[qty, sku]', '[1, sku]'],
    ['refuse exactly the remaining stock', 'src/inventory.js', 'row.stock < qty', 'row.stock <= qty'],
    ['write the wrong product', 'src/inventory.js', '[qty, sku]', "[qty, 'tea']"],
    ['ignore the second line', 'src/checkout.js', 'of cart.lines)', 'of cart.lines.slice(0, 1))'],
    ['no OUT_OF_STOCK for an unknown product', 'src/inventory.js', '!row || row.stock < qty', 'row && row.stock < qty'],
    ['skip the write', 'src/inventory.js', "await query('update", "if (false) await query('update"],
  ];
  const missed = [];
  for (const [name, path, from, to] of bugs) {
    const root = repo(t);
    const original = readFileSync(join(root, path), 'utf8');
    const broken = original.replace(from, to);
    assert.notEqual(broken, original, `${name}: the replacement changes ${path}`);
    const out = await captureCases({ root, plan: edit(root, record, path, broken), batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
    assert.ok(out.ok, `${name}: ${JSON.stringify(out.diagnostics)}`);
    if (isDeepStrictEqual(observations(out.inventory), observations(baseline.inventory))) missed.push(name);
  }
  assert.deepEqual(missed, [], 'every bug changes what the cases observe');
});

test('each case keeps its starting stock from capture through generation to discovery', { skip }, async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const out = await captureCases({ root, plan: record, batch: CHECKOUT, cases: SPECS, resourceSets: SETS });
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  const provider = async ({ request }) => ({ modules: request.modules.map(m => ({ module: m.module, prompt: '# Checkout\n',
    story: { title: 'Check out', role: 'As a shop owner, I want checkout to work, so that I get paid.' } })) });
  const staged = await generatePromptBatch({ root, plan: record, batch: CHECKOUT, cases: out.inventory, provider });
  assert.equal(staged.status, 'staged', JSON.stringify(staged.diagnostics));
  const tests = stagedSources(root, staged.stage_dir);
  const manifest = JSON.parse(readFileSync(join(root, staged.stage_dir, 'manifest.json'), 'utf8'));
  const records = manifest.local_comparisons.filter(f => f.target.endsWith('.json'))
    .map(f => ({ path: f.target, bytes: readFileSync(join(root, f.path)) }));
  const twoTeas = cart(tea(2, 7));
  const same = row => row.vectors.filter(v => isDeepStrictEqual(v.input, twoTeas));

  // Without the local records, the same cart has two outcomes and nothing tells them apart. Both stay, so no
  // program can pass them all, and the prompt keeps running on the interpreter.
  const [bare] = discoverOperations({ sources: tests });
  assert.deepEqual(same(bare).map(v => v.expected ?? v.expected_error), [{ code: 'OUT_OF_STOCK' }, { total: 14 }]);

  // With them, each vector carries its own starting stock, its resource calls and the stock left.
  for (const row of [discoverOperations({ sources: tests, comparisons: records })[0], discoverOperations({ sources: [...tests, ...records] })[0]]) {
    const vectors = same(row);
    assert.deepEqual(vectors.map(v => [v.expected ?? v.expected_error, v.resources.map(r => r.tables)]), [
      [{ code: 'OUT_OF_STOCK' }, [items([['tea', 1]])]],
      [{ total: 14 }, [items([['tea', 3]])]],
    ]);
    assert.deepEqual(vectors[1].final_resources.map(r => r.tables), [items([['tea', 1]])]);
    assert.deepEqual(vectors[1].trace.map(e => [e.access, e.args]), [['read', ['tea']], ['write', [2, 'tea']]]);
    assert.deepEqual(vectors[1].effects, reads(1, 1));
    assert.equal(row.vectors.length, SPECS.length);
  }
});

const pricingCases = [
  { case_id: 'one', module: 'src/pricing.js', origin: 'request', ref: 'r', summary: 'One.', held_out: false, steps: [{ step_id: 'q', operation: 'quote', input: { lines: [{ qty: 1, price: 3 }] } }] },
  { case_id: 'two', module: 'src/pricing.js', origin: 'challenge', ref: 'c', summary: 'Two.', held_out: true, steps: [{ step_id: 'q', operation: 'quote', input: { lines: [] } }, { step_id: 'r', operation: 'quote', input: { lines: [] } }] },
];
const quoteWith = body => `const loaded = Date.now();\nexport function quote(lines) {\n  ${body}\n}\n`;
const capturePricing = (t, code) => {
  const root = repo(t);
  return captureCases({ root, plan: edit(root, plan('expected-pricing.json'), 'src/pricing.js', code), batch: PRICING, cases: pricingCases });
};

test('every way to read the clock is found, and the diagnostic names the clock', { skip }, async t => {
  const ways = {
    'new Date': 'return new Date().getFullYear();', 'Date()': 'return Date().slice(0, 10);', 'Date.now at load': 'return Math.floor(loaded / 6e6);',
    'a subclass': 'class D extends Date {} return new D().getUTCDay();', 'the constructor of a date': 'return new (new Date(0).constructor)().getMonth();',
    Intl: "return new Intl.DateTimeFormat('en').format();", timeOrigin: 'return Math.floor(performance.timeOrigin / 6e6);',
    ...(typeof Temporal === 'undefined' ? {} : { Temporal: 'return Temporal.Now.plainDateISO().toString();' }),
  };
  for (const [name, body] of Object.entries(ways)) {
    const out = await capturePricing(t, quoteWith(body));
    assert.deepEqual(out.diagnostics.map(d => [d.code, d.cause]), [['unstable-case', 'clock'], ['unstable-case', 'clock']], name);
  }
  const random = await capturePricing(t, quoteWith('return Math.random();'));
  assert.deepEqual(random.diagnostics.map(d => [d.code, d.cause]), [['unstable-case', undefined], ['unstable-case', undefined]]);
});

test('a date the case gives is not the clock', { skip }, async t => {
  const out = await capturePricing(t, quoteWith("const d = new Date('2026-03-01T00:00:00Z'); return [d instanceof Date, d.toISOString(), Date.UTC(2026, 0), new Intl.DateTimeFormat('en', { timeZone: 'UTC' }).format(d)];"));
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  assert.deepEqual(out.inventory.cases[0].steps[0].outcome.result, [true, '2026-03-01T00:00:00.000Z', 1767225600000, '3/1/2026']);
});

test('a program that crashes after its first answer is not frozen', { skip }, async t => {
  // The first step answers and then crashes. The second step waits long enough for the crash to reach it.
  const out = await capturePricing(t, quoteWith("if (globalThis.asked) return new Promise(done => setTimeout(done, 1000, 1)); globalThis.asked = true; setTimeout(() => { throw new Error('late'); }, 0); return 1;"));
  assert.deepEqual(out.diagnostics.map(d => [d.code, d.case, d.step, d.error]), [['capture-failed', 'two', 'r', 'executor-exited']]);
});

// `src/db.js` runs in the host, so the SQL below reaches the case's own database.
const sqlShop = (t, sql, seed) => {
  const root = repo(t);
  const record = edit(root, plan('expected-checkout.json'), 'src/inventory.js', `import { query } from './db.js';\nexport async function reserve() {\n  return (await query(${JSON.stringify(sql)}))[0].v;\n}\n`);
  const code = "import { reserve } from './inventory.js';\nexport async function checkout(cart) {\n  return { total: await reserve() };\n}\n";
  const cases = [spec('one', 'default', [buy('a', cart(tea(1, 7)))]), spec('two', 'default', [buy('a', cart(tea(2, 7)))], { origin: 'challenge', ref: 'c', held_out: true })];
  const resourceSets = { default: { 'inventory-db': { kind: 'simulation', adapter: 'src/db.js', grants: ['read', 'write'], seed } } };
  return captureCases({ root, plan: edit(root, record, 'src/checkout.js', code), batch: CHECKOUT, cases, resourceSets });
};

test('the clock of the database moves too', { skip }, async t => {
  for (const sql of ['select current_date as v', "select strftime('%Y') as v", "select date('now', '+1 day') as v", 'select at as v from log']) {
    const out = await sqlShop(t, sql, { sql: 'create table log (id integer, at text default current_date); insert into log (id) values (1)' });
    assert.deepEqual(out.diagnostics.map(d => [d.code, d.cause]).at(0), ['unstable-case', 'clock'], sql);
  }
  const fixed = await sqlShop(t, "select date('2026-01-31', '+1 day') as v", { sql: 'create table log (id integer)' });
  assert.equal(fixed.inventory?.cases[0].steps[0].outcome.result.total, '2026-02-01', JSON.stringify(fixed.diagnostics));
});

test('column types are recorded, so the recorded rows give the same answer again', { skip }, async t => {
  const sql = 'select cents / 100 as v from prices';
  const first = await sqlShop(t, sql, { sql: 'create table prices (cents integer, name text); insert into prices values (799, null)' });
  const [recorded] = first.inventory.cases[0].resources;
  assert.deepEqual(recorded.tables.prices, { columns: ['cents', 'name'], types: ['INTEGER', 'TEXT'], rows: [[799, null]] });
  const again = await sqlShop(t, sql, { tables: recorded.tables });
  assert.deepEqual([first, again].map(out => out.inventory.cases[0].steps[0].outcome.result.total), [7, 7]);
});

// --- Calls from the batch to code outside it ------------------------------------------------

const RECORD = 'expected-checkout.json';
const captured = (root, record, cases = SPECS, more = {}) => captureCases({ root, plan: record, batch: CHECKOUT, cases, resourceSets: SETS, ...more });
const callsIn = (out, id) => out.inventory.cases.find(c => c.case_id === id).steps.map(s => s.calls);
const quoteCall = (lines, total) => ({ module: 'src/pricing.js', operation: 'quote', input: { lines }, outcome: { status: 'returned', result: total } });
const reserveCall = (sku, qty, code) => ({ module: 'src/inventory.js', operation: 'reserve', input: { sku, qty },
  outcome: code ? { status: 'domain-error', error: { code } } : { status: 'returned', result: null } });

test('each step records the calls that checkout makes, in order, with their input and answer', { skip }, async t => {
  const out = await captured(repo(t), plan(RECORD));
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  assert.deepEqual(callsIn(out, 'buy-two-of-three'), [[reserveCall('tea', 2), quoteCall([tea(2, 7)], 14)]]);
  assert.deepEqual(callsIn(out, 'buy-two-of-one'), [[reserveCall('tea', 2, 'OUT_OF_STOCK')]], 'an order that fails is never priced');
  assert.deepEqual(callsIn(out, 'two-single-lines')[0].map(c => c.operation), ['reserve', 'reserve', 'quote']);
});

const PDD_BIN = [process.env.PDD_TEST_NATIVE_DIR && join(process.env.PDD_TEST_NATIVE_DIR, 'pdd'), resolve('target/debug/pdd')].find(path => path && existsSync(path));
test('captured calls answer the ports a generated prompt lists, and pdd lint passes', { skip: skip || (PDD_BIN ? false : 'no pdd binary') }, async t => {
  const root = repo(t);
  const record = plan(RECORD);
  const { inventory } = await captured(root, record);
  const prompt = '# Checkout\n\nReserves the stock, then prices the cart.\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `checkout` | `{ cart: Cart }` | `{ total: int }` | `OUT_OF_STOCK` | `inventory.reserve`, `pricing.quote` |\n\n## External ports\n\n- `inventory.reserve`\n- `pricing.quote`\n';
  const out = await generatePromptBatch({ root, plan: record, batch: CHECKOUT, cases: inventory,
    provider: async ({ request }) => ({ modules: request.modules.map(m => ({ module: m.module, prompt, story: { title: 'Check out', role: 'As a shopper, I want to pay, so that I get my tea.' } })) }) });
  assert.deepEqual([out.status, out.diagnostics], ['staged', []]);
  const staged = mkdtempSync(join(tmpdir(), 'pdd-capture-lint-'));
  t.after(() => rmSync(staged, { recursive: true, force: true }));
  cpSync(join(root, out.stage_dir), staged, { recursive: true });
  const lint = spawnSync(PDD_BIN, ['lint'], { cwd: staged, encoding: 'utf8' });
  assert.equal(lint.status, 0, lint.stdout + lint.stderr);
});

// The same shop with other ways to import and call. What checkout returns must not change by being recorded.
const importing = (text, names) => (root, record) => {
  const copy = edit(root, record, 'src/checkout.js', text);
  for (const edge of copy.edges) if (edge.from === 'src/checkout.js') edge.names = names[edge.to] ?? edge.names;
  for (const ref of copy.batches.find(b => b.id === CHECKOUT).contract_refs) ref.names = names[ref.module] ?? ref.names;
  return copy;
};
for (const [name, change] of [
  ['a namespace import', importing("import * as pricing from './pricing.js';\nimport { reserve } from './inventory.js';\nexport async function checkout(cart) {\n  for (const line of cart.lines) await reserve(line.sku, line.qty);\n  return { total: pricing.quote(cart.lines) };\n}\n", { 'src/pricing.js': ['*'] })],
  ['a renamed import and an input changed after the call', importing("import { quote as price } from './pricing.js';\nimport { reserve } from './inventory.js';\nexport async function checkout(cart) {\n  for (const line of cart.lines) await reserve(line.sku, line.qty);\n  const total = price(cart.lines);\n  cart.lines.length = 0;\n  return { total };\n}\n", {})],
]) {
  test(`calls are recorded through ${name}`, { skip }, async t => {
    const root = repo(t);
    const out = await captured(root, change(root, plan(RECORD)));
    assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
    assert.deepEqual(out.inventory.cases[0].steps[0].outcome, { status: 'returned', result: { total: 14 } });
    assert.deepEqual(callsIn(out, 'buy-two-of-three'), [[reserveCall('tea', 2), quoteCall([tea(2, 7)], 14)]]);
  });
}

test('a value that is not JSON, or holds the time, leaves only the name of the call', { skip }, async t => {
  for (const line of ['quote(cart.lines, new Date())', 'quote(cart.lines, Date.now())', 'quote(cart.lines, () => 1)']) {
    const root = repo(t);
    const text = readFileSync(join(root, 'src/checkout.js'), 'utf8').replace('quote(cart.lines)', line);
    let record = edit(root, plan(RECORD), 'src/checkout.js', text);
    record = edit(root, record, 'src/pricing.js', 'export function quote(lines, now) {\n  return lines.reduce((sum, line) => sum + line.price * line.qty, 0);\n}\n');
    record.modules.find(m => m.id === 'src/pricing.js').exports[0].signature = 'lines, now';
    const out = await captured(root, record);
    assert.equal(out.ok, true, `${line}: ${JSON.stringify(out.diagnostics)}`);
    assert.deepEqual(callsIn(out, 'buy-two-of-three'), [[reserveCall('tea', 2), { module: 'src/pricing.js', operation: 'quote' }]], line);
  }
});

test('a step that is loaded by require records no calls, instead of claiming there were none', { skip }, async t => {
  const root = repo(t);
  const text = "import { createRequire } from 'node:module';\nimport { reserve } from './inventory.js';\nconst { quote } = createRequire(import.meta.url)('./pricing.js');\nexport async function checkout(cart) {\n  for (const line of cart.lines) await reserve(line.sku, line.qty);\n  return { total: quote(cart.lines) };\n}\n";
  const out = await captured(root, edit(root, plan(RECORD), 'src/checkout.js', text));
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  assert.deepEqual(callsIn(out, 'buy-two-of-three'), [undefined]);
});

test('calls of a case that uses a real database keep no values', { skip }, async t => {
  const root = repo(t);
  const db = new DatabaseSync(join(root, 'shop.db'));
  db.exec("create table items (sku text, stock integer); insert into items values ('tea', 3)");
  db.close();
  const sets = { ...SETS, 'three-teas': { 'inventory-db': { kind: 'sqlite', adapter: 'src/db.js', grants: ['read', 'write'], database: 'shop.db' } } };
  const out = await captured(root, plan(RECORD), SPECS, { resourceSets: sets });
  assert.equal(out.ok, true, JSON.stringify(out.diagnostics));
  assert.deepEqual(callsIn(out, 'buy-two-of-three'), [[{ module: 'src/inventory.js', operation: 'reserve' }, { module: 'src/pricing.js', operation: 'quote' }]]);
  assert.equal(callsIn(out, 'buy-two-of-one')[0][0].outcome.status, 'domain-error', 'a simulated case keeps them');
});
