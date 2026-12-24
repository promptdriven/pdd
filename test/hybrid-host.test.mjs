// #4138: bind unmigrated code and database resources to hybrid scenario execution.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { DatabaseSync } from 'node:sqlite';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { createCodeExecutor, resolveHybrid } from '../runtime-jit/hybrid-host.mjs';
import { artifactPrompts, createHybridDispatcher } from './helpers/hybrid-dispatcher.mjs';
import { createPddModuleHost, findExecutable, SIM_AST_ABI } from '../runtime-jit/module-host.mjs';
import { discoverOperations } from '../runtime-jit/operations.mjs';

const SHOP = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const needsPython = findExecutable('python3') ? false : 'python3 runs the local JIT artifacts';
const CHECKOUT = 'batch:src/checkout.js';
// reserve(sku, qty) returns nothing. These tests declare that its undefined result is JSON null.
const RESERVE_NULL = { 'src/inventory.js#reserve': { undefined: 'null' } };
const sha = text => createHash('sha256').update(text).digest('hex');
const plan = name => JSON.parse(readFileSync(join(SHOP, name), 'utf8'));
const simulation = (stock = 3) => ({
  'inventory-db': {
    kind: 'simulation', adapter: 'src/db.js', grants: ['read', 'write'],
    seed: { tables: { items: { columns: ['sku', 'stock'], rows: [['tea', stock]] } } },
  },
});

function repo(t) {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-hybrid-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  cpSync(join(SHOP, 'repo'), dir, { recursive: true });
  return dir;
}

// Write a file and pin it again in a copy of the plan, as a fresh plan would.
function edit(root, record, path, text) {
  writeFileSync(join(root, path), text);
  const copy = structuredClone(record);
  for (const batch of copy.batches) {
    for (const ref of batch.contract_refs) for (const pin of ref.pins ?? []) if (pin.path === path) pin.sha256 = sha(text);
  }
  for (const module of copy.modules) for (const file of module.files) if (file.path === path) file.sha256 = sha(text);
  return copy;
}

function counting(root, hybrid, resources, limits) {
  const spawns = [];
  const executor = createCodeExecutor({ root, hybrid, resources, limits, onSpawn: call => spawns.push(call) });
  return { executor, spawns };
}

function artifact(operation, source) {
  return Buffer.from(JSON.stringify({
    schema_version: SIM_AST_ABI, vm_version: '1', classification: 'compilable',
    operations: { [operation]: { mode: 'ast', entry_fn: operation } }, python_source: source,
  }));
}

const CHECKOUT_SOURCE = [
  'def checkout(cart):',
  '    for line in cart["lines"]:',
  '        call_prompt("src/inventory.js", "reserve", {"sku": line["sku"], "qty": line["qty"]})',
  '    return {"total": call_prompt("prompts/pricing.prompt.md", "quote", {"lines": cart["lines"]})}',
  '',
].join('\n');
const PRICING_SOURCE = 'def quote(inp):\n    return sum([line["price"] * line["qty"] for line in inp["lines"]])\n';
const CART = { lines: [{ sku: 'tea', qty: 2, price: 3 }] };

test('one run calls local JIT and pinned code and reports the route of each call', { skip: needsPython }, async t => {
  const root = repo(t);
  const record = plan('expected-checkout-active-pricing.json');
  const resources = simulation();
  const hybrid = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources, results: RESERVE_NULL });
  assert.deepEqual(hybrid.diagnostics, []);
  const host = createPddModuleHost();
  const prompts = artifactPrompts({
    moduleHost: host,
    artifacts: {
      'prompts/checkout.prompt.md#checkout': artifact('checkout', CHECKOUT_SOURCE),
      'prompts/pricing.prompt.md#quote': artifact('quote', PRICING_SOURCE),
    },
  });
  const { executor, spawns } = counting(root, hybrid, resources);
  const scenario = await executor.openScenario();
  t.after(() => scenario.close());
  const dispatcher = createHybridDispatcher({ hybrid, scenario, prompts });
  const outcome = await dispatcher.run({ path: 'prompts/checkout.prompt.md', operation: 'checkout', input: CART });
  assert.deepEqual(outcome, { status: 'returned', result: { total: 6 } });
  assert.deepEqual(dispatcher.log.map(entry => [entry.path, entry.operation, entry.route, entry.status, entry.depth]), [
    ['prompts/checkout.prompt.md', 'checkout', 'local-jit', 'returned', 0],
    ['src/inventory.js', 'reserve', 'code', 'returned', 1],
    ['prompts/pricing.prompt.md', 'quote', 'local-jit', 'returned', 1],
  ]);
  assert.equal(dispatcher.log[0].candidate, true);
  const inventory = dispatcher.log[1];
  assert.deepEqual(inventory.grants, [{ resource: 'inventory-db', grants: ['read', 'write'] }]);
  assert.equal(inventory.evidence_key, hybrid.routes['src/inventory.js#reserve'].evidence_key);
  assert.match(inventory.isolation, /^permission\+(?:net|guard)$/);
  assert.deepEqual(spawns, [{ path: 'src/inventory.js', operation: 'reserve' }]);

  // A call the plan does not declare is refused, and so is code that changed since the plan.
  const sneaky = artifactPrompts({
    moduleHost: host,
    artifacts: { 'prompts/checkout.prompt.md#checkout': artifact('checkout', 'def checkout(cart):\n    return call_prompt("src/db.js", "query", {"sql": "select 1"})\n') },
  });
  const undeclared = await createHybridDispatcher({ hybrid, scenario, prompts: sneaky })
    .run({ path: 'prompts/checkout.prompt.md', operation: 'checkout', input: CART });
  assert.equal(undeclared.error.code, 'undeclared-call');
  writeFileSync(join(root, 'src/inventory.js'), readFileSync(join(root, 'src/inventory.js'), 'utf8') + '\n// changed\n');
  const changed = await createHybridDispatcher({ hybrid, scenario, prompts })
    .run({ path: 'prompts/checkout.prompt.md', operation: 'checkout', input: CART });
  assert.equal(changed.error.code, 'source-changed');
  assert.equal(spawns.length, 1, 'changed code never starts');

  // Nothing in the bindings carries source text that could be uploaded.
  const text = JSON.stringify(hybrid);
  assert.ok(!text.includes('select stock') && !text.includes('export async function'));
});

test('a local SQLite file, a simulation, a missing resource and a remote binding', async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  mkdirSync(join(root, 'data'));
  const file = new DatabaseSync(join(root, 'data/shop.db'));
  file.exec("CREATE TABLE items (sku, stock); INSERT INTO items VALUES ('tea', 1)");
  file.close();
  const local = { 'inventory-db': { kind: 'sqlite', adapter: 'src/db.js', database: 'data/shop.db', grants: ['read', 'write'] } };
  const hybrid = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources: local, results: RESERVE_NULL });
  assert.deepEqual(hybrid.diagnostics, []);
  assert.equal(hybrid.resources[0].mode, 'local');
  const scenario = await createCodeExecutor({ root, hybrid, resources: local }).openScenario();
  const reserved = await scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 1 } });
  assert.deepEqual(reserved.outcome, { status: 'returned', result: null });
  scenario.close();
  const after = new DatabaseSync(join(root, 'data/shop.db'));
  assert.deepEqual({ ...after.prepare('select stock from items').get() }, { stock: 1 }, 'the scenario is rolled back');
  after.close();

  const sim = simulation(5);
  const simulated = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources: sim, results: RESERVE_NULL });
  assert.equal(simulated.resources[0].mode, 'simulation');
  const simScenario = await createCodeExecutor({ root, hybrid: simulated, resources: sim }).openScenario();
  assert.equal((await simScenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 5 } })).outcome.status, 'returned');
  simScenario.close();

  // A requested local file that is missing blocks inventory and checkout, not pricing. No simulation stands in.
  const missing = { 'inventory-db': { ...local['inventory-db'], database: 'data/missing.db' } };
  const gone = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources: missing });
  assert.deepEqual(gone.diagnostics.map(item => item.code), ['resource-unavailable']);
  assert.deepEqual(gone.routes['src/inventory.js#reserve'].blocked, ['resource-unavailable']);
  assert.equal(gone.routes['src/pricing.js#quote'].blocked, undefined);
  assert.deepEqual(gone.operations[0].blocked, ['resource-unavailable']);
  const { executor: goneExecutor, spawns } = counting(root, gone, missing);
  const goneScenario = await goneExecutor.openScenario();
  assert.equal((await goneScenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 1 } })).outcome.error.code, 'resource-unavailable');
  assert.deepEqual((await goneScenario.call({ path: 'src/pricing.js', operation: 'quote', input: { lines: CART.lines } })).outcome, { status: 'returned', result: 6 });
  assert.deepEqual(spawns.map(call => call.path), ['src/pricing.js']);

  // A remote database is refused before any offline dispatch, and its address never leaves the host.
  const remote = { 'inventory-db': { kind: 'remote', adapter: 'src/db.js', url: 'postgres://admin:hunter2@db.example/shop', grants: ['read'] } };
  const far = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources: remote });
  assert.deepEqual(far.diagnostics.map(item => item.code), ['remote-binding-offline']);
  const { executor: farExecutor, spawns: farSpawns } = counting(root, far, remote);
  const farScenario = await farExecutor.openScenario();
  const refused = await farScenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 1 } });
  assert.equal(refused.outcome.error.code, 'remote-binding-offline');
  assert.equal(farSpawns.length, 0);
  assert.ok(!JSON.stringify(far).includes('hunter2') && !JSON.stringify(far).includes('db.example'));
  assert.match(far.resources[0].binding_id, /^bind:[0-9a-f]{16}$/);
});

test('writes stay in their scenario, and a timeout after a write is never repeated', async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const resources = simulation(3);
  const hybrid = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources, results: RESERVE_NULL });
  const executor = createCodeExecutor({ root, hybrid, resources });
  const reserve = (scenario, qty) => scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty } });
  const first = await executor.openScenario();
  assert.equal((await reserve(first, 3)).outcome.status, 'returned');
  assert.deepEqual((await reserve(first, 1)).outcome, { status: 'domain-error', error: { code: 'OUT_OF_STOCK' } });
  first.close();
  const second = await executor.openScenario();
  assert.equal((await reserve(second, 3)).outcome.status, 'returned', 'the first scenario left no writes behind');
  second.close();

  const hang = edit(root, record, 'src/inventory.js', [
    "import { query } from './db.js';",
    'export async function reserve(sku, qty) {',
    "  await query('update items set stock = stock - ? where sku = ?', [qty, sku]);",
    '  await new Promise(() => setInterval(() => {}, 1000));',
    '}',
    '',
  ].join('\n'));
  const slow = resolveHybrid({ root, plan: hang, batch: CHECKOUT, resources, results: RESERVE_NULL });
  const { executor: slowExecutor, spawns } = counting(root, slow, resources, { timeMs: 1500 });
  const scenario = await slowExecutor.openScenario();
  t.after(() => scenario.close());
  const { outcome } = await reserve(scenario, 1);
  assert.equal(outcome.status, 'unknown');
  assert.equal(outcome.error.code, 'uncertain-effect');
  assert.equal(outcome.retry, false);
  assert.equal(spawns.length, 1);
  assert.equal(scenario.receipts.filter(item => item.access === 'write').length, 1, 'the write ran once');
});

test('an unsupported native dependency blocks only its consumers, and plain discovery is unchanged', async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const native = structuredClone(record);
  native.batches[0].contract_refs.find(ref => ref.module === 'src/inventory.js').effects = ['process'];
  const hybrid = resolveHybrid({ root, plan: native, batch: CHECKOUT });
  assert.deepEqual(hybrid.diagnostics.map(item => [item.code, item.module]), [['undeclared-effect', 'src/inventory.js']]);
  assert.deepEqual(hybrid.operations[0].blocked, ['undeclared-effect']);
  const scenario = await createCodeExecutor({ root, hybrid }).openScenario();
  assert.deepEqual((await scenario.call({ path: 'src/pricing.js', operation: 'quote', input: { lines: CART.lines } })).outcome, { status: 'returned', result: 6 });

  // Hidden network use is stopped at run time.
  const sneaky = edit(root, record, 'src/pricing.js', 'export async function quote(lines) {\n  await fetch("http://example.com");\n  return 0;\n}\n');
  const caught = resolveHybrid({ root, plan: sneaky, batch: CHECKOUT });
  const run = await (await createCodeExecutor({ root, hybrid: caught }).openScenario())
    .call({ path: 'src/pricing.js', operation: 'quote', input: { lines: [] } });
  assert.equal(run.outcome.error.code, 'isolation-refused');

  // Discovery without bindings gives the same rows. With them, checkout carries its calls and
  // resources. The step's local comparison record gives the validator-only outcomes of those calls
  // and the starting stock; a test step itself takes no such keys.
  const resources = simulation();
  const bound = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources });
  const step = { step_id: 'two-teas', entry_path: 'prompts/checkout.prompt.md', operation: 'checkout', input: CART,
    checks: { 'two-teas': [['result', '', '=', { total: 6 }]] } };
  const dependencies = { 'src/inventory.js#reserve': null, 'src/pricing.js#quote': 6 };
  const start = [{ resource: 'inventory-db', mode: 'simulation', tables: resources['inventory-db'].seed.tables }];
  const local = { schema: 'pdd.local-comparison.v1', test_path: 'tests/runtime/checkout.json', case_id: 'two-teas', resources: start,
    steps: [{ step_id: 'two-teas', dependencies, effects: [{ resource: 'inventory-db', access: 'read', count: 2 }] }] };
  const sources = [
    { path: 'prompts/checkout.prompt.md', bytes: Buffer.from('# Checkout\n\nTotals a cart.\n') },
    { path: 'user_stories/checkout.md', bytes: Buffer.from('# Check out\n\n## Acceptance criteria\n\n1. **two-teas** Two teas total 6.\n') },
    { path: 'tests/runtime/checkout.json', bytes: Buffer.from(JSON.stringify({ steps: [step] })) },
  ];
  const comparisons = [{ path: '.pdd/local-comparison/tests/runtime/checkout.json', bytes: Buffer.from(JSON.stringify(local)) }];
  const plain = discoverOperations({ sources });
  const empty = discoverOperations({ sources, hybrid: { operations: [] } });
  assert.equal(JSON.stringify(empty), JSON.stringify(plain));
  assert.deepEqual(plain[0].declaration.dependencies, {});
  const [row] = discoverOperations({ sources, hybrid: bound, comparisons });
  assert.deepEqual(Object.keys(row.declaration.dependencies), ['src/inventory.js#reserve', 'src/pricing.js#quote']);
  assert.deepEqual(row.called_interfaces['src/inventory.js#reserve'].params, ['sku', 'qty']);
  assert.deepEqual(row.called_interfaces['src/inventory.js#reserve'].domain_errors, ['OUT_OF_STOCK']);
  assert.deepEqual(Object.keys(row.declared_resources), ['inventory-db']);
  assert.ok(row.profile.includes('nested-call') && row.profile.includes('simulated-resource'));
  assert.deepEqual(row.vectors, [{ input: CART, expected: { total: 6 }, dependencies, effects: local.steps[0].effects, resources: start }]);
  // A bound resource with no recorded starting state gives no vector, and a step that carries
  // validator-only keys itself is refused, as pdd lint refuses it.
  const [unknown] = discoverOperations({ sources, hybrid: bound });
  assert.deepEqual([unknown.vectors, unknown.declined_vectors.map(d => d.code)], [[], ['starting-state-missing']]);
  const inline = sources.with(2, { path: 'tests/runtime/checkout.json', bytes: Buffer.from(JSON.stringify({ steps: [{ ...step, dependencies }] })) });
  assert.deepEqual(discoverOperations({ sources: inline })[0].declined_vectors.map(d => d.code), ['invalid-step']);
  assert.ok(!JSON.stringify(bound).includes('"rows"'), 'no seed data leaves the host');
});

test('db.js needs a binding, and replacing it invalidates checkout evidence', async t => {
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const unbound = resolveHybrid({ root, plan: record, batch: CHECKOUT });
  const bare = await createCodeExecutor({ root, hybrid: unbound }).openScenario();
  const thrown = await bare.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 1 } });
  assert.deepEqual(thrown.outcome.error.code, 'code-error', 'db.js throws without a binding: not evidence');

  const resources = simulation(2);
  const hybrid = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources, results: RESERVE_NULL });
  const scenario = await createCodeExecutor({ root, hybrid, resources }).openScenario();
  t.after(() => scenario.close());
  // reserve(sku, qty) returns undefined, declared above as the JSON result null. A thrown OUT_OF_STOCK is a domain error.
  for (const line of [{ sku: 'tea', qty: 1 }, { sku: 'tea', qty: 1 }]) {
    assert.deepEqual((await scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: line })).outcome, { status: 'returned', result: null });
  }
  assert.deepEqual((await scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 1 } })).outcome,
    { status: 'domain-error', error: { code: 'OUT_OF_STOCK' } });
  assert.deepEqual((await scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', amount: 1 } })).outcome.error.code, 'input-invalid');

  const replaced = edit(root, record, 'src/db.js', 'export async function query(sql, params) {\n  return [];\n}\n');
  const stale = await scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 1 } });
  assert.equal(stale.outcome.error.code, 'source-changed');
  const fresh = resolveHybrid({ root, plan: replaced, batch: CHECKOUT, resources, results: RESERVE_NULL });
  assert.notEqual(fresh.operations[0].evidence_key, hybrid.operations[0].evidence_key);
  assert.deepEqual(fresh.root_candidates, hybrid.root_candidates, 'db.js is not scheduled for migration');
});

test('a staged cycle peer runs as a prompt, and an unavailable candidate never falls back to code', { skip: needsPython }, async t => {
  const root = repo(t);
  const record = plan('expected-orders.json');
  const batch = record.batches.find(item => item.cycle).id;
  const hybrid = resolveHybrid({ root, plan: record, batch });
  assert.deepEqual(hybrid.root_candidates, ['prompts/orders/notify.prompt.md#notify', 'prompts/orders/place.prompt.md#place']);
  const host = createPddModuleHost();
  const place = artifact('place', [
    'def place(order):',
    '    call_prompt("prompts/orders/notify.prompt.md", "notify", {"id": order["id"]})',
    '    return call_prompt("src/pricing.js", "quote", {"lines": order["lines"]})',
    '',
  ].join('\n'));
  const notify = artifact('notify', 'def notify(inp):\n    return "sent " + str(inp["id"])\n');
  const { executor, spawns } = counting(root, hybrid, {});
  const scenario = await executor.openScenario();
  t.after(() => scenario.close());
  const order = { id: 7, lines: CART.lines };
  const both = createHybridDispatcher({ hybrid, scenario, prompts: artifactPrompts({ moduleHost: host, artifacts: {
    'prompts/orders/place.prompt.md#place': place, 'prompts/orders/notify.prompt.md#notify': notify,
  } }) });
  assert.deepEqual(await both.run({ path: 'prompts/orders/place.prompt.md', operation: 'place', input: order }), { status: 'returned', result: 6 });
  assert.deepEqual(both.log.map(entry => [entry.operation, entry.route, Boolean(entry.candidate)]), [
    ['place', 'local-jit', true], ['notify', 'local-jit', true], ['quote', 'code', false],
  ]);

  // Without the staged peer, the run stops: notify's original code never answers for it.
  const lonely = createHybridDispatcher({ hybrid, scenario, prompts: artifactPrompts({ moduleHost: host, artifacts: {
    'prompts/orders/place.prompt.md#place': place,
  } }) });
  const stopped = await lonely.run({ path: 'prompts/orders/place.prompt.md', operation: 'place', input: order });
  assert.equal(stopped.error.code, 'candidate-unavailable');
  // Without the root candidate, nothing runs at all.
  const none = createHybridDispatcher({ hybrid, scenario, prompts: artifactPrompts({ moduleHost: host, artifacts: {} }) });
  assert.equal((await none.run({ path: 'prompts/orders/place.prompt.md', operation: 'place', input: order })).error.code, 'candidate-unavailable');
  assert.deepEqual(spawns.map(call => call.path), ['src/pricing.js'], 'no original code ran in place of a candidate');
});

test('undefined becomes null only when the operation declares it', async t => {
  // #4138: JS undefined is not JSON null. Without a declared rule the outcome is refused, not guessed.
  const root = repo(t);
  const record = plan('expected-checkout.json');
  const resources = simulation(3);
  const line = { sku: 'tea', qty: 1 };

  const strict = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources });
  assert.equal(strict.routes['src/inventory.js#reserve'].undefined_result, undefined);
  const plain = await createCodeExecutor({ root, hybrid: strict, resources }).openScenario();
  t.after(() => plain.close());
  assert.deepEqual((await plain.call({ path: 'src/inventory.js', operation: 'reserve', input: line })).outcome,
    { status: 'unknown', error: { code: 'result-undefined', reason: 'The code returned undefined, and this operation does not declare it as null.' } });

  const declared = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources, results: { 'src/inventory.js#reserve': { undefined: 'null' } } });
  assert.deepEqual(declared.diagnostics, []);
  assert.equal(declared.routes['src/inventory.js#reserve'].undefined_result, 'null');
  assert.notEqual(declared.operations[0].evidence_key, strict.operations[0].evidence_key, 'the rule is part of the evidence');
  const mapped = await createCodeExecutor({ root, hybrid: declared, resources }).openScenario();
  t.after(() => mapped.close());
  assert.deepEqual((await mapped.call({ path: 'src/inventory.js', operation: 'reserve', input: line })).outcome, { status: 'returned', result: null });

  for (const results of [{ 'src/inventory.js#reserve': { undefined: 'zero' } }, { 'src/nowhere.js#reserve': { undefined: 'null' } }]) {
    const bad = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources, results });
    assert.deepEqual(bad.diagnostics.map(d => d.code), ['result-rule-invalid']);
    assert.equal(bad.ok, false);
  }
});

test('a blocked batch is never offered as ready', t => {
  const record = plan('expected-checkout-blocked.json');
  const hybrid = resolveHybrid({ root: repo(t), plan: record, batch: CHECKOUT, resources: simulation() });
  assert.equal(hybrid.ok, false, 'blocked checkout declared ready');
  assert.deepEqual(hybrid.diagnostics.map(d => [d.code, d.reasons]), [['batch-blocked', ['component-over-budget']]]);
  assert.deepEqual([hybrid.operations, hybrid.routes, hybrid.root_candidates], [[], {}, []], 'nothing callable');
  // The plan's own blocked list is enough, even without the flag on the batch.
  const listed = structuredClone(record);
  listed.batches[0].blocked = false;
  assert.equal(resolveHybrid({ root: repo(t), plan: listed, batch: CHECKOUT, resources: simulation() }).ok, false);
});

test('a pricing prerequisite selected with checkout is pinned or held', async t => {
  const root = repo(t);
  const record = plan('expected-checkout-with-pricing.json');
  const resources = simulation();
  const hybrid = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources });
  const op = hybrid.operations.find(item => item.operation === 'checkout');
  assert.ok(!hybrid.ok || op?.blocked || Object.values(op.dependencies).some(d =>
    d.module === 'src/pricing.js' && d.operation === 'quote'), 'runnable checkout lost pricing');
  // Until its own batch is published, pricing is still the original code, pinned to the plan.
  assert.deepEqual(hybrid.diagnostics, []);
  assert.equal(op.dependencies['src/pricing.js#quote'].route, 'code');
  const route = hybrid.routes['src/pricing.js#quote'];
  assert.equal(route.prerequisite, 'batch:src/pricing.js');
  assert.deepEqual(route.pins.map(pin => pin.path), ['src/pricing.js']);
  const scenario = await createCodeExecutor({ root, hybrid, resources }).openScenario();
  t.after(() => scenario.close());
  assert.deepEqual((await scenario.call({ path: 'src/pricing.js', operation: 'quote', input: { lines: CART.lines } })).outcome,
    { status: 'returned', result: 6 });
  // A prerequisite that cannot be pinned holds checkout back.
  const held = structuredClone(record);
  held.batches[0].blocked = true;
  const waiting = resolveHybrid({ root, plan: held, batch: CHECKOUT, resources });
  assert.equal(waiting.ok, false);
  assert.deepEqual(waiting.operations.find(item => item.operation === 'checkout').blocked, ['prerequisite-pending']);
  assert.deepEqual(waiting.diagnostics.map(d => d.code), ['prerequisite-pending']);
});

test('typed, default and destructured parameters map to input names', t => {
  const record = plan('expected-checkout.json');
  const reserve = record.modules.find(module => module.id === 'src/inventory.js').exports.find(item => item.name === 'reserve');
  const params = signature => {
    reserve.signature = signature;
    return resolveHybrid({ root: repo(t), plan: record, batch: CHECKOUT, resources: simulation() }).routes['src/inventory.js#reserve'].params;
  };
  assert.deepEqual(params('sku, qty'), ['sku', 'qty']);
  assert.deepEqual(params('sku: string, qty: number = 1'), ['sku', 'qty']);
  assert.deepEqual(params('{ sku, qty }: Line, log?: (line: string, at: number) => void'), ['arg0', 'log']);
  assert.deepEqual(params('counts: Map<string, number>, mark = ", "'), ['counts', 'mark']);
  assert.equal(params('...lines: Line[]'), null);
});

test('pinned code loads an import the way the plan resolved it', async t => {
  const root = repo(t);
  const text = readFileSync(join(root, 'src/inventory.js'), 'utf8').replace("'./db.js'", "'./db'");
  const record = edit(root, plan('expected-checkout.json'), 'src/inventory.js', text);
  record.edges.push({ from: 'src/inventory.js', to: 'src/db.js', kind: 'import', required: true, path: 'src/inventory.js', line: 1, specifier: './db', names: ['query'] });
  const resources = simulation();
  const hybrid = resolveHybrid({ root, plan: record, batch: CHECKOUT, resources, results: RESERVE_NULL });
  const scenario = await createCodeExecutor({ root, hybrid, resources }).openScenario();
  const { outcome } = await scenario.call({ path: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty: 2 }, call_id: 'c1' });
  scenario.close();
  assert.deepEqual(outcome, { status: 'returned', result: null });
});
