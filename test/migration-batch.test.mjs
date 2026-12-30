// #4137: staged prompt, Story and scenario JSON for one migration batch, grounded only in a frozen
// pdd.case-inventory.v1 record (#4262). The provider writes prose; it never sees a case.

import assert from 'node:assert/strict';
import test from 'node:test';
import { createHash } from 'node:crypto';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { spawnSync } from 'node:child_process';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { CASES_SCHEMA, generatePromptBatch, inventoryId, localComparisonPath, stagedSources, targetPrompt } from '../runtime-jit/migration-batch.mjs';
import { discoverOperations } from '../runtime-jit/operations.mjs';

const FIXTURE = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const plan = name => JSON.parse(readFileSync(join(FIXTURE, name), 'utf8'));
const CHECKOUT = plan('expected-checkout.json');
const PRICING = plan('expected-pricing.json');
const ORDERS = plan('expected-orders.json');

function repo(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-migrate-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(FIXTURE, 'repo'), root, { recursive: true });
  return root;
}

// --- Frozen cases, as #4262 would capture them from the original code ----------------------

const sha = path => createHash('sha256').update(readFileSync(join(FIXTURE, 'repo', path))).digest('hex');

function freeze(record, batchId, cases) {
  const batch = record.batches.find(b => b.id === batchId);
  const files = [...batch.modules, ...batch.contract_refs.map(ref => ref.module)]
    .flatMap(id => record.modules.find(m => m.id === id).files.map(f => f.path));
  const body = {
    schema: CASES_SCHEMA, plan_id: record.plan_id, batch: batch.id, batch_key: batch.key,
    sources: [...new Set(files)].sort().map(path => ({ path, sha256: sha(path) })), rules: {}, cases,
  };
  return { ...body, inventory_id: inventoryId(body) };
}

const step = (operation, input, outcome, effects) => ({ step_id: 'run', operation, input, outcome, ...(effects ? { effects } : {}) });
const returned = result => ({ status: 'returned', result });
const failed = code => ({ status: 'domain-error', error: { code } });
const kase = (case_id, module, summary, steps, more = {}) => ({
  case_id, module, origin: 'request', ref: 'request: keep checkout working', summary,
  held_out: false, initial_world: {}, resources: [], runs: 2, steps, ...more,
});
const seed = teas => [{ resource: 'inventory-db', mode: 'simulation', digest: `seed:${teas}-teas` }];
const reads = (read, write) => [{ resource: 'inventory-db', access: 'read', count: read }, { resource: 'inventory-db', access: 'write', count: write }];
const cart = (...lines) => ({ cart: { lines } });
const tea = (qty, price) => ({ sku: 'tea', qty, price });

const CHECKOUT_CASES = [
  kase('buy-two-of-three', 'src/checkout.js', 'With three teas, buying two at $7 gives a total of 14 and leaves one.',
    [step('checkout', cart(tea(2, 7)), returned({ total: 14 }), reads(1, 1))], { resources: seed(3) }),
  kase('buy-two-of-one', 'src/checkout.js', 'With only one tea, buying two fails with OUT_OF_STOCK and writes nothing.',
    [step('checkout', cart(tea(2, 7)), failed('OUT_OF_STOCK'), reads(1, 0))], { resources: seed(1) }),
  kase('two-single-lines', 'src/checkout.js', 'Two lines of one tea each at $7 give a total of 14.',
    [step('checkout', cart(tea(1, 7), tea(1, 7)), returned({ total: 14 }), reads(2, 2))],
    { resources: seed(3), origin: 'challenge', ref: 'challenge: split lines', held_out: true }),
];
const PRICING_CASES = [
  kase('quote-two-lines', 'src/pricing.js', 'Two lines cost 10.', [step('quote', { lines: [{ qty: 2, price: 3 }, { qty: 1, price: 4 }] }, returned(10))]),
  kase('quote-empty', 'src/pricing.js', 'An empty order costs 0.', [step('quote', { lines: [] }, returned(0))]),
  kase('quote-three', 'src/pricing.js', 'Three at $5 cost 15.', [step('quote', { lines: [{ qty: 3, price: 5 }] }, returned(15))],
    { origin: 'challenge', ref: 'challenge: one line', held_out: true }),
];
const ORDERS_CASES = [
  kase('place-empty', 'src/orders/place.js', 'Placing an empty order costs 0.', [step('place', { order: { id: 'o1', lines: [] } }, returned(0))]),
  kase('place-one', 'src/orders/place.js', 'Placing one line at $4 costs 4.', [step('place', { order: { id: 'o2', lines: [{ qty: 1, price: 4 }] } }, returned(4))]),
  kase('notify-o1', 'src/orders/notify.js', 'Notifying o1 says it was sent.', [step('notify', { id: 'o1' }, returned('sent o1'))]),
  kase('notify-o2', 'src/orders/notify.js', 'Notifying o2 says it was sent.', [step('notify', { id: 'o2' }, returned('sent o2'))],
    { origin: 'challenge', ref: 'challenge: another id', held_out: true }),
];
const CHECKOUT_FROZEN = freeze(CHECKOUT, 'batch:src/checkout.js', CHECKOUT_CASES);
const PRICING_FROZEN = freeze(PRICING, 'batch:src/pricing.js', PRICING_CASES);
const ORDERS_FROZEN = freeze(ORDERS, ORDERS.batches[0].id, ORDERS_CASES);

// A deterministic fake provider: prose only. It records every request it sees.
function fakeProvider({ only, onCall, extra = {} } = {}) {
  const calls = [];
  const provider = async ({ request, signal, attempt }) => {
    calls.push(request);
    if (onCall) await onCall({ request, signal, attempt });
    return {
      modules: request.modules.filter(m => !only || only.includes(m.module)).map(m => ({
        module: m.module,
        prompt: `# ${m.module}\n\nMoved from ${m.module}.\n`,
        story: { title: `Use ${m.module}`, role: 'As a shop owner, I want this step to keep working, so that orders go through.' },
        ...extra,
      })),
    };
  };
  return { provider, calls };
}

const never = async () => { throw new Error('the provider must not be called'); };

function listFiles(root, dir) {
  const out = [];
  const walk = rel => {
    for (const entry of readdirSync(join(root, rel), { withFileTypes: true })) {
      const path = rel ? `${rel}/${entry.name}` : entry.name;
      if (entry.isDirectory()) walk(path); else out.push([path, readFileSync(join(root, path), 'utf8')]);
    }
  };
  if (existsSync(join(root, dir))) walk(dir);
  return out.sort();
}

const refreeze = (frozen, change) => {
  const { inventory_id: _id, ...body } = structuredClone(frozen);
  change(body);
  return { ...body, inventory_id: inventoryId(body) };
};

test('nothing is generated without frozen cases that cover the batch', async t => {
  const root = repo(t);
  const codes = async cases => {
    const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: never, cases });
    assert.equal(out.provider_calls, 0);
    return [out.status, ...out.diagnostics.map(d => d.code)];
  };

  assert.deepEqual(await codes(undefined), ['blocked', 'cases-required']);
  const edited = structuredClone(CHECKOUT_FROZEN);
  edited.cases[0].steps[0].outcome = returned({ total: 15 });
  assert.deepEqual(await codes(edited), ['blocked', 'cases-invalid'], 'a case edited after freezing');
  assert.deepEqual(await codes(PRICING_FROZEN), ['blocked', 'cases-stale'], 'cases of another batch');
  assert.deepEqual(await codes(refreeze(CHECKOUT_FROZEN, r => { r.cases[0].runs = 1; })), ['blocked', 'unconfirmed-case']);
  assert.deepEqual(await codes(refreeze(CHECKOUT_FROZEN, r => {
    r.cases[0].steps[0].outcome = { status: 'partial', checks: [{ target: 'result', path: '/total', op: 'equals', value: 14 }] };
  })), ['blocked', 'cases-invalid'], 'a partial-only expectation');
  assert.deepEqual(await codes(refreeze(CHECKOUT_FROZEN, r => { delete r.cases[1].steps[0].effects; })),
    ['blocked', 'missing-effect-observation'], 'a database case with no observed reads and writes');
  // An empty-cart-only suite: every case starts from the same state with the same input.
  const empty = [0, 1].map(i => kase(`empty-${i}`, 'src/checkout.js', 'An empty cart costs 0.', [step('checkout', cart(), returned({ total: 0 }), reads(0, 0))],
    { resources: seed(3), ...(i ? { origin: 'challenge', held_out: true } : {}) }));
  assert.deepEqual(await codes(freeze(CHECKOUT, 'batch:src/checkout.js', empty)), ['blocked', 'thin-coverage']);
  assert.deepEqual(await codes(freeze(CHECKOUT, 'batch:src/checkout.js', CHECKOUT_CASES.slice(0, 2))), ['blocked', 'missing-challenge']);
  assert(!existsSync(join(root, '.pdd')));
});

test('checkout is staged from its frozen cases, and its code dependencies stay untouched', async t => {
  const root = repo(t);
  const before = listFiles(root, 'src');
  const { provider, calls } = fakeProvider();
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, cases: CHECKOUT_FROZEN });
  assert.equal(out.status, 'staged', JSON.stringify(out.diagnostics));
  assert.equal(out.provider_calls, 1);
  assert.equal(calls.length, 1);
  assert.equal(out.inventory_id, CHECKOUT_FROZEN.inventory_id);
  assert.deepEqual(out.staged.map(f => f.target), [
    'prompts/checkout.prompt.md',
    'tests/runtime/checkout.buy-two-of-one.json',
    'tests/runtime/checkout.buy-two-of-three.json',
    'tests/runtime/checkout.two-single-lines.json',
    'user_stories/checkout.md',
  ]);
  assert.equal(out.stage_dir, '.pdd/migrate/staged/src-checkout.js');
  assert.deepEqual(listFiles(root, 'src'), before, 'pricing, inventory and the rest of the code are unchanged');
  assert(!existsSync(join(root, 'prompts')) && !existsSync(join(root, 'user_stories')), 'nothing outside the stage folder');
  assert.deepEqual(out.operations, [{
    module: 'src/checkout.js', operation: 'checkout', entry_path: 'prompts/checkout.prompt.md', story_path: 'user_stories/checkout.md',
    test_paths: ['tests/runtime/checkout.buy-two-of-three.json', 'tests/runtime/checkout.buy-two-of-one.json', 'tests/runtime/checkout.two-single-lines.json'],
    cases: ['buy-two-of-three', 'buy-two-of-one', 'two-single-lines'], held_out: ['two-single-lines'],
  }]);

  const scenario = JSON.parse(readFileSync(join(root, out.stage_dir, 'tests/runtime/checkout.buy-two-of-one.json'), 'utf8'));
  assert.deepEqual(scenario.steps, [{
    step_id: 'run', entry_path: 'prompts/checkout.prompt.md', operation: 'checkout', input: cart(tea(2, 7)),
    checks: [{ criterion_id: 'buy-two-of-one', target: 'error', path: '/code', op: 'equals', value: 'OUT_OF_STOCK' }],
  }], 'the expected error comes from the frozen case');
  assert.deepEqual(scenario.criteria, [{ id: 'buy-two-of-one', text: '**buy-two-of-one** With only one tea, buying two fails with OUT_OF_STOCK and writes nothing.' }]);
  const local = JSON.parse(readFileSync(join(root, out.stage_dir, '.pdd/local-comparison/tests/runtime/checkout.buy-two-of-one.json'), 'utf8'));
  assert.deepEqual(local.steps, [{ step_id: 'run', effects: reads(1, 0) }], 'the observed effects are kept in the local comparison record');
  const manifest = JSON.parse(readFileSync(join(root, out.stage_dir, 'manifest.json'), 'utf8'));
  assert.equal(manifest.inventory_id, CHECKOUT_FROZEN.inventory_id);
  assert.deepEqual(manifest.contracts.map(c => [c.module, c.route]), [['src/inventory.js', 'code'], ['src/pricing.js', 'code']]);
  const story = readFileSync(join(root, out.stage_dir, 'user_stories/checkout.md'), 'utf8');
  assert.match(story, /^1\. \*\*buy-two-of-three\*\* With three teas, buying two at \$7 gives a total of 14 and leaves one\.$/m);
  assert.match(story, /^2\. \*\*buy-two-of-one\*\* /m);

  // A second selection does not regenerate the first.
  const { provider: second, calls: secondCalls } = fakeProvider();
  const pricing = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: second, cases: PRICING_FROZEN });
  assert.equal(pricing.status, 'staged', JSON.stringify(pricing.diagnostics));
  assert.deepEqual(secondCalls.map(r => r.modules.map(m => m.module)), [['src/pricing.js']]);
  assert.equal(readFileSync(join(root, out.stage_dir, 'user_stories/checkout.md'), 'utf8'), story);
});

test('discovery derives vectors from the staged tests', async t => {
  const root = repo(t);
  const out = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: fakeProvider().provider, cases: PRICING_FROZEN });
  const [row] = discoverOperations({ sources: stagedSources(root, out.stage_dir) });
  assert.equal(row.path, targetPrompt('src/pricing.js'));
  assert.equal(row.operation, 'quote');
  assert.equal(row.vector_source, 'stories');
  assert.deepEqual(row.vectors.map(v => [v.input, v.expected]), [
    [{ lines: [] }, 0],
    [{ lines: [{ qty: 3, price: 5 }] }, 15],
    [{ lines: [{ qty: 2, price: 3 }, { qty: 1, price: 4 }] }, 10],
  ]);
  assert(row.files.every(f => !f.path.startsWith('tests/')), 'test files are not compiler input');
});

test('the provider never sees a case, an expected value or a test file', async t => {
  const root = repo(t);
  const { provider, calls } = fakeProvider();
  await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, cases: CHECKOUT_FROZEN });
  const seen = JSON.stringify(calls);
  for (const word of ['buy-two-of', 'two-single-lines', 'With three teas', 'held_out', 'challenge', '"total":14', 'inventory_id',
    'test/checkout.test.js', 'tests/runtime', 'expected', 'checks']) {
    assert(!seen.includes(word), `the provider request contains ${word}`);
  }
  assert.deepEqual(calls[0].modules[0].files.map(f => f.path), ['src/checkout.js']);
  assert.deepEqual(calls[0].dependencies.map(d => d.module), ['src/inventory.js', 'src/pricing.js']);

  // A reply that brings its own cases is refused.
  const cheat = fakeProvider({ extra: { cases: [{ name: 'easy', operation: 'checkout', input: cart(), summary: 'free' }] } }).provider;
  const refused = await generatePromptBatch({ root: repo(t), plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: cheat, cases: CHECKOUT_FROZEN, limits: { max_attempts: 1 } });
  assert.deepEqual([refused.status, refused.diagnostics[0].code], ['blocked', 'reply-invalid']);
});

test('a conflict, a cancel, an incomplete cycle or a source edit stages nothing', async t => {
  const root = repo(t);
  const stageRoot = join(root, '.pdd');
  // An approved test disagrees with a frozen case. It is refused before any provider call.
  mkdirSync(join(root, 'tests/runtime'), { recursive: true });
  writeFileSync(join(root, 'tests/runtime/approved-pricing.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/approved.md', criteria: [{ id: 'free', text: 'free' }],
    initial_world: {}, context: [], steps: [{ step_id: 's', entry_path: 'prompts/pricing.prompt.md', operation: 'quote', input: { lines: [] },
      checks: [{ criterion_id: 'free', target: 'result', path: '', op: 'equals', value: 1 }] }],
  }));
  const conflict = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: never, cases: PRICING_FROZEN });
  assert.deepEqual([conflict.status, conflict.provider_calls], ['blocked', 0]);
  assert.deepEqual(conflict.diagnostics.map(d => d.code), ['expectation-conflict']);
  assert.deepEqual(conflict.diagnostics[0].evidence.map(e => [e.source, e.value]), [['existing-test', 1], ['case', 0]]);
  assert(!existsSync(stageRoot));
  rmSync(join(root, 'tests'), { recursive: true });

  // Cancel during generation.
  const controller = new AbortController();
  const cancelled = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', signal: controller.signal, cases: PRICING_FROZEN,
    provider: fakeProvider({ onCall: () => controller.abort() }).provider });
  assert.equal(cancelled.status, 'cancelled');
  assert(!existsSync(stageRoot));

  // A cycle is staged together or not at all.
  const partial = await generatePromptBatch({ root, plan: ORDERS, batch: ORDERS.batches[0].id, cases: ORDERS_FROZEN, provider: fakeProvider({ only: ['src/orders/place.js'] }).provider });
  assert.equal(partial.status, 'blocked');
  assert.deepEqual(partial.diagnostics.map(d => [d.code, d.modules]), [['incomplete-cycle', ['src/orders/notify.js']]]);
  assert.equal(partial.provider_calls, 1, 'an incomplete cycle is not retried');
  assert(!existsSync(stageRoot));
  const whole = await generatePromptBatch({ root, plan: ORDERS, batch: ORDERS.batches[0].id, cases: ORDERS_FROZEN, provider: fakeProvider().provider });
  assert.equal(whole.status, 'staged', JSON.stringify(whole.diagnostics));
  assert.deepEqual(whole.staged.filter(f => f.target.endsWith('.prompt.md')).map(f => f.target), ['prompts/orders/notify.prompt.md', 'prompts/orders/place.prompt.md']);
  rmSync(stageRoot, { recursive: true, force: true });

  // The code changes while the provider runs.
  const edited = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', cases: PRICING_FROZEN,
    provider: fakeProvider({ onCall: () => writeFileSync(join(root, 'src/pricing.js'), 'export function quote() { return 1; }\n') }).provider });
  assert.equal(edited.status, 'blocked');
  assert.deepEqual(edited.diagnostics.map(d => [d.code, d.path]), [['source-changed', 'src/pricing.js']]);
  assert(!existsSync(stageRoot));
  // And stale cases are refused before any spending.
  const stale = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: never, cases: PRICING_FROZEN });
  assert.deepEqual([stale.status, stale.provider_calls, stale.diagnostics[0].code], ['blocked', 0, 'source-changed']);
});

test('a retry reuses staged work, keeps a person\'s edits and stops after the attempt limit', async t => {
  const root = repo(t);
  const { provider, calls } = fakeProvider();
  const first = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, cases: CHECKOUT_FROZEN });
  const again = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, cases: CHECKOUT_FROZEN });
  assert.equal(again.status, 'reused');
  assert.equal(again.provider_calls, 0);
  assert.equal(calls.length, 1);
  assert.deepEqual(again.staged, first.staged);

  const storyPath = join(root, first.stage_dir, 'user_stories/checkout.md');
  writeFileSync(storyPath, readFileSync(storyPath, 'utf8') + '\nA note from the reviewer.\n');
  const more = freeze(CHECKOUT, 'batch:src/checkout.js', [...CHECKOUT_CASES, kase('buy-one-of-three', 'src/checkout.js', 'Buying one of three costs 7.',
    [step('checkout', cart(tea(1, 7)), returned({ total: 7 }), reads(1, 1))], { resources: seed(3) })]);
  const kept = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, cases: more });
  assert.deepEqual([kept.status, kept.diagnostics[0].code, calls.length], ['blocked', 'staged-edited', 1]);
  assert.match(readFileSync(storyPath, 'utf8'), /A note from the reviewer/);

  let failures = 0;
  const failing = async () => { failures += 1; throw new Error('agent offline'); };
  const failed = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: failing, cases: PRICING_FROZEN, limits: { max_attempts: 2 } });
  assert.deepEqual([failed.status, failed.provider_calls, failures, failed.diagnostics[0].code], ['blocked', 2, 2, 'provider-failed']);
});

test('a blocked or unknown batch and an existing prompt are refused before any provider call', async t => {
  const root = repo(t);
  const unknown = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:nope', provider: never, cases: CHECKOUT_FROZEN });
  assert.deepEqual([unknown.status, unknown.diagnostics[0].code], ['blocked', 'unknown-batch']);
  const blocked = structuredClone(CHECKOUT);
  blocked.batches[0].blocked = true;
  assert.equal((await generatePromptBatch({ root, plan: blocked, batch: 'batch:src/checkout.js', provider: never, cases: CHECKOUT_FROZEN })).diagnostics[0].code, 'batch-blocked');
  cpSync(join(root, 'src/checkout.js'), join(root, 'prompts/checkout.prompt.md'), { recursive: true });
  const exists = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: never, cases: CHECKOUT_FROZEN });
  assert.deepEqual([exists.status, exists.diagnostics[0].code, exists.provider_calls], ['blocked', 'target-exists', 0]);
});

// The Rust pdd binary, found the way other Node tests find it (never the old `pdd` on PATH).
const REPO_ROOT = fileURLToPath(new URL('../', import.meta.url));
const PDD_BIN = [process.env.PDD_TEST_NATIVE_DIR, resolve(REPO_ROOT, process.env.CARGO_TARGET_DIR ?? 'target', 'debug')]
  .filter(Boolean).map(dir => join(dir, 'pdd')).find(path => existsSync(path)) ?? null;

test('the staged checkout passes pdd lint, with effects kept in a local comparison record', { skip: PDD_BIN ? false : 'no Rust pdd binary: run cargo build -p pdd-cli or set PDD_TEST_NATIVE_DIR' }, async t => {
  const root = repo(t);
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', cases: CHECKOUT_FROZEN, provider: fakeProvider().provider });
  assert.equal(out.status, 'staged', JSON.stringify(out.diagnostics));
  const cwd = mkdtempSync(join(tmpdir(), 'pdd-stage-lint-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  cpSync(join(root, out.stage_dir), cwd, { recursive: true });
  const run = spawnSync(PDD_BIN, ['lint'], { cwd, encoding: 'utf8' });
  if (run.error) throw run.error;
  assert.equal(run.status, 0, run.stdout + run.stderr);

  const local = JSON.parse(readFileSync(join(cwd, '.pdd/local-comparison/tests/runtime/checkout.buy-two-of-one.json'), 'utf8'));
  assert.deepEqual(local, {
    schema: 'pdd.local-comparison.v1', test_path: 'tests/runtime/checkout.buy-two-of-one.json', case_id: 'buy-two-of-one',
    resources: seed(1), steps: [{ step_id: 'run', effects: reads(1, 0) }],
  });
});

test('a staged prompt edited while the provider runs is kept, and the new draft is kept beside it', async t => {
  const root = repo(t);
  const opts = { root, plan: PRICING, batch: 'batch:src/pricing.js', cases: PRICING_FROZEN };
  const first = await generatePromptBatch({ ...opts, provider: fakeProvider().provider });
  assert.equal(first.status, 'staged');
  const path = join(root, first.stage_dir, 'prompts/pricing.prompt.md');
  const revised = refreeze(PRICING_FROZEN, record => { record.cases[0].summary = 'New summary.'; });
  const { provider } = fakeProvider({ onCall() { writeFileSync(path, 'My edit during generation.'); } });
  const second = await generatePromptBatch({ ...opts, cases: revised, provider });
  assert.equal(readFileSync(path, 'utf8'), 'My edit during generation.');
  assert.deepEqual([second.status, second.diagnostics.map(d => d.code)], ['blocked', ['staged-edited']]);
  const draft = second.diagnostics[0].draft_dir;
  assert(draft && draft !== first.stage_dir, 'the new draft has its own folder');
  assert.match(readFileSync(join(root, draft, 'user_stories/pricing.md'), 'utf8'), /New summary\./);
});

test('an approved check on one field that disagrees with a frozen case stops before any provider call', async t => {
  const root = repo(t);
  mkdirSync(join(root, 'tests/runtime'), { recursive: true });
  writeFileSync(join(root, 'tests/runtime/approved.json'), JSON.stringify({
    schema_version: 'prompt-runtime.program-scenario.v1', story_path: 'user_stories/approved.md',
    criteria: [{ id: 'AC1', text: 'The total is 17.' }], initial_world: {}, context: [],
    steps: [{ step_id: 'run', entry_path: 'prompts/checkout.prompt.md', operation: 'checkout',
      input: cart(tea(1, 7), tea(1, 7)),
      checks: [{ criterion_id: 'AC1', target: 'result', path: '/total', op: 'equals', value: 17 }] }],
  }));
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', cases: CHECKOUT_FROZEN, provider: never });
  assert.deepEqual([out.status, out.provider_calls, out.diagnostics.map(d => d.code)], ['blocked', 0, ['expectation-conflict']]);
  assert.equal(out.diagnostics[0].case, 'two-single-lines');
  assert.deepEqual(out.diagnostics[0].evidence.map(e => [e.source, e.path, e.value]), [['existing-test', '/total', 17], ['case', '/total', 14]]);

  // The same field check with the captured value agrees, and generation goes on.
  writeFileSync(join(root, 'tests/runtime/approved.json'), readFileSync(join(root, 'tests/runtime/approved.json'), 'utf8').replace('"value":17', '"value":14'));
  const agreed = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', cases: CHECKOUT_FROZEN, provider: fakeProvider().provider });
  assert.equal(agreed.status, 'staged', JSON.stringify(agreed.diagnostics));
});

test('cases may carry an ordered trace and final resources, which go to the local comparison record', async t => {
  const root = repo(t);
  const trace = [{ resource: 'inventory-db', access: 'read', args: ['tea'], result: 3 }, { resource: 'inventory-db', access: 'write', args: ['tea', 1] }];
  const finalStock = [{ resource: 'inventory-db', mode: 'simulation', digest: 'seed:1-teas' }];
  const rich = refreeze(CHECKOUT_FROZEN, r => { r.cases[0].steps[0].trace = trace; r.cases[0].final_resources = finalStock; });
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', cases: rich, provider: fakeProvider().provider });
  assert.equal(out.status, 'staged', JSON.stringify(out.diagnostics));
  const local = JSON.parse(readFileSync(join(root, out.stage_dir, '.pdd/local-comparison/tests/runtime/checkout.buy-two-of-three.json'), 'utf8'));
  assert.deepEqual(local, {
    schema: 'pdd.local-comparison.v1', test_path: 'tests/runtime/checkout.buy-two-of-three.json', case_id: 'buy-two-of-three',
    resources: seed(3), final_resources: finalStock, steps: [{ step_id: 'run', effects: reads(1, 1), trace }],
  });
  const scenario = JSON.parse(readFileSync(join(root, out.stage_dir, 'tests/runtime/checkout.buy-two-of-three.json'), 'utf8'));
  assert.deepEqual(Object.keys(scenario.steps[0]), ['step_id', 'entry_path', 'operation', 'input', 'checks']);

  for (const bad of [
    r => { r.cases[0].steps[0].trace = [{ resource: 'inventory-db', access: 'delete', args: [] }]; },
    r => { r.cases[0].steps[0].trace = [{ resource: 'inventory-db', access: 'read', args: 'tea' }]; },
    r => { r.cases[0].steps[0].trace = [{ resource: 'inventory-db', access: 'read', args: [], extra: 1 }]; },
    r => { r.cases[0].final_resources = [{ mode: 'simulation' }]; },
  ]) {
    const refused = await generatePromptBatch({ root: repo(t), plan: CHECKOUT, batch: 'batch:src/checkout.js', cases: refreeze(CHECKOUT_FROZEN, bad), provider: never });
    assert.deepEqual([refused.status, refused.diagnostics.map(d => d.code)], ['blocked', ['cases-invalid']]);
  }
});

test('regeneration keeps the previous staged revision', async t => {
  const root = repo(t);
  const opts = { root, plan: PRICING, batch: 'batch:src/pricing.js' };
  const first = await generatePromptBatch({ ...opts, cases: PRICING_FROZEN, provider: fakeProvider().provider });
  const revised = refreeze(PRICING_FROZEN, record => { record.cases[0].summary = 'New summary.'; });
  const second = await generatePromptBatch({ ...opts, cases: revised, provider: fakeProvider().provider });
  assert.equal(second.status, 'staged', JSON.stringify(second.diagnostics));
  assert.match(readFileSync(join(root, second.stage_dir, 'user_stories/pricing.md'), 'utf8'), /New summary\./);
  assert(second.previous_dir?.startsWith('.pdd/migrate/revisions/src-pricing.js/'));
  assert.equal(JSON.parse(readFileSync(join(root, second.previous_dir, 'manifest.json'), 'utf8')).request_key, first.request_key);
});

test('an approved test whose starting state cannot be resolved stops before any provider call', async t => {
  const root = repo(t);
  mkdirSync(join(root, 'tests/runtime'), { recursive: true });
  writeFileSync(join(root, 'tests/runtime/approved.json'), JSON.stringify({
    entry_path: 'prompts/pricing.prompt.md', initial_world: { $seed: 'contracts/missing-world.json' },
    steps: [{ id: 's', op: 'quote', input: { lines: [] }, checks: { free: [['result', '', '=', 0]] } }],
  }));
  const out = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', cases: PRICING_FROZEN, provider: never });
  assert.deepEqual([out.status, out.provider_calls, out.diagnostics.map(d => d.code)], ['blocked', 0, ['unresolved-approved-test']]);

  // A shared world that exists on disk resolves, and an agreeing test does not block.
  mkdirSync(join(root, 'contracts'), { recursive: true });
  writeFileSync(join(root, 'contracts/missing-world.json'), '{}');
  const resolved = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', cases: PRICING_FROZEN, provider: fakeProvider().provider });
  assert.equal(resolved.status, 'staged', JSON.stringify(resolved.diagnostics));
});

// --- Calls to code outside the batch (#4268) ------------------------------------------------

const quoted = (lines, total) => ({ module: 'src/pricing.js', operation: 'quote', input: { lines }, outcome: returned(total) });
const reserved = (sku, qty, outcome = returned(null)) => ({ module: 'src/inventory.js', operation: 'reserve', input: { sku, qty }, outcome });
const withCalls = lists => refreeze(CHECKOUT_FROZEN, body => body.cases.forEach((c, i) => { c.steps[0].calls = lists[i]; }));
const CALLED = withCalls([
  [reserved('tea', 2), quoted([tea(2, 7)], 14)],
  [reserved('tea', 2, failed('OUT_OF_STOCK'))],
  [reserved('tea', 1), reserved('tea', 1), quoted([tea(1, 7), tea(1, 7)], 14)],
]);
const promptWith = (...ports) => `# Checkout\n\nReserves the stock, then prices the cart.\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| \`checkout\` | \`{ cart: Cart }\` | \`{ total: int }\` | \`OUT_OF_STOCK\` | ${ports.map(p => `\`${p}\``).join(', ')} |\n\n## External ports\n\n${ports.map(p => `- \`${p}\`\n`).join('')}`;
async function stageCalls(t, cases, ports = ['inventory.reserve', 'pricing.quote'], root = repo(t)) {
  const fake = fakeProvider({ extra: { prompt: promptWith(...ports) } });
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: fake.provider, cases });
  const read = id => JSON.parse(readFileSync(join(root, out.stage_dir, `tests/runtime/checkout.${id}.json`), 'utf8'));
  return { root, out, read, request: fake.calls[0] };
}
const answers = (...cases) => ({ action: 'fixture.lookup', cases: cases.map(([args, result]) => ({ args, result })), result_template: null, result_value_pointer: '' });

test('a prompt that lists its calls gets tests with the answers the original code got', async t => {
  const { root, out, read, request } = await stageCalls(t, CALLED);
  assert.equal(out.status, 'staged');
  assert.deepEqual(out.diagnostics, []);
  assert.deepEqual(request.ports.map(p => p.port), ['inventory.reserve', 'pricing.quote'], 'the provider learns the names to list');
  assert.doesNotMatch(JSON.stringify(request), /OUT_OF_STOCK"\s*,\s*"result|"outcome"/, 'and sees no recorded answer');
  assert.deepEqual(read('buy-two-of-three').simulation, {
    'inventory.reserve': answers([{ sku: 'tea', qty: 2 }, null]), 'pricing.quote': answers([{ lines: [tea(2, 7)] }, 14]),
  });
  // The order that fails is never priced. A prompt that prices it anyway is logged, and its call check fails.
  assert.deepEqual(read('buy-two-of-one').simulation, {
    'inventory.reserve': answers([{ sku: 'tea', qty: 2 }, { error: { code: 'OUT_OF_STOCK' } }]), 'pricing.quote': { action: 'port.write', world_pointer: '/pdd_unexpected_calls', result_template: { ok: true } },
  });
  assert.deepEqual(read('two-single-lines').simulation['inventory.reserve'], answers([{ sku: 'tea', qty: 1 }, null]), 'the same call twice needs one answer');
  assert.deepEqual(read('buy-two-of-one').initial_world, { pdd_unexpected_calls: [] });
  // Every step says how often the original code made each call.
  const counted = id => read(id).steps[0].checks.filter(c => c.target === 'calls').map(c => [c.path, c.value]);
  assert.deepEqual(counted('buy-two-of-three'), [['/resources/checkout-inventory-reserve', 1], ['/resources/checkout-pricing-quote', 1]]);
  assert.deepEqual(counted('buy-two-of-one'), [['/resources/checkout-inventory-reserve', 1], ['/resources/checkout-pricing-quote', 0]]);
  assert.deepEqual(counted('two-single-lines'), [['/resources/checkout-inventory-reserve', 2], ['/resources/checkout-pricing-quote', 1]]);
  const local = JSON.parse(readFileSync(join(root, out.stage_dir, localComparisonPath('tests/runtime/checkout.buy-two-of-one.json')), 'utf8'));
  assert.deepEqual(local.steps[0].calls, CALLED.cases[1].steps[0].calls);
});

test('an answer that changes from call to call is counted', async t => {
  const cases = withCalls([
    [reserved('tea', 2), quoted([tea(2, 7)], 14)], [reserved('tea', 2, failed('OUT_OF_STOCK'))],
    [reserved('tea', 1), reserved('tea', 1, failed('OUT_OF_STOCK')), quoted([], 0)],
  ]);
  const { read } = await stageCalls(t, cases);
  const { simulation, initial_world } = read('two-single-lines');
  assert.deepEqual(simulation['inventory.reserve'], { action: 'fixture.lookup', world_pointer: '/pdd_call_counts/inventory.reserve',
    cases: [{ call_index: 1, args: { sku: 'tea', qty: 1 }, result: null }, { call_index: 2, args: { sku: 'tea', qty: 1 }, result: { error: { code: 'OUT_OF_STOCK' } } }],
    result_template: null, result_value_pointer: '' });
  assert.deepEqual(initial_world, { pdd_call_counts: { 'inventory.reserve': 0 } });
});

test('tests with recorded answers pass pdd lint', { skip: PDD_BIN ? false : 'no Rust pdd binary' }, async t => {
  const changing = withCalls([[reserved('tea', 2), quoted([], 0)], [reserved('tea', 2)], [reserved('tea', 1), reserved('tea', 1, failed('OUT_OF_STOCK'))]]);
  for (const [cases, ports] of [[CALLED, ['inventory.reserve', 'pricing.quote']], [changing, ['inventory.reserve']]]) {
    const { root, out } = await stageCalls(t, cases, ports);
    const staged = mkdtempSync(join(tmpdir(), 'pdd-migrate-lint-'));
    t.after(() => rmSync(staged, { recursive: true, force: true }));
    cpSync(join(root, out.stage_dir), staged, { recursive: true });
    const lint = spawnSync(PDD_BIN, ['lint'], { cwd: staged, encoding: 'utf8' });
    assert.equal(lint.status, 0, lint.stdout + lint.stderr);
  }
});

test('a listed call with no recorded answer, and a call that is not listed, are both named', async t => {
  const codes = async (cases, ports) => (await stageCalls(t, cases, ports)).out.diagnostics.map(d => [d.code, d.port, d.case ?? d.cases]);
  assert.deepEqual(await codes(CHECKOUT_FROZEN, ['pricing.quote']), CHECKOUT_CASES.map(c => ['call-not-recorded', 'pricing.quote', c.case_id]));
  const nameOnly = withCalls([[{ module: 'src/pricing.js', operation: 'quote' }], [], []]);
  assert.deepEqual(await codes(nameOnly, ['pricing.quote']), [['call-not-recorded', 'pricing.quote', 'buy-two-of-three']]);
  assert.deepEqual(await codes(CALLED, ['pricing.quote']), [['call-not-listed', 'inventory.reserve', CHECKOUT_CASES.map(c => c.case_id)]]);
});

test('malformed calls are refused before any provider call', async t => {
  const root = repo(t);
  for (const call of [{ module: 'src/pricing.js' }, { ...quoted([], 0), extra: 1 }, { module: 'src/pricing.js', operation: 'quote', input: {} }, { ...quoted([], 0), input: [] }]) {
    const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: never, cases: withCalls([[call], [], []]) });
    assert.deepEqual([out.status, ...out.diagnostics.map(d => d.code)], ['blocked', 'cases-invalid']);
  }
});

test('an approved copy of a test with recorded answers is compared only with its own case', async t => {
  const first = await stageCalls(t, CALLED);
  const approve = async change => {
    const root = repo(t);
    mkdirSync(join(root, 'tests/runtime'), { recursive: true });
    for (const c of CHECKOUT_CASES) {
      const copy = first.read(c.case_id);
      change?.(c.case_id, copy);
      writeFileSync(join(root, `tests/runtime/approved-${c.case_id}.json`), JSON.stringify(copy));
    }
    const { provider } = fakeProvider({ extra: { prompt: promptWith('inventory.reserve', 'pricing.quote') } });
    const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, cases: CALLED });
    return [out.status, ...out.diagnostics.map(d => [d.code, d.case])];
  };
  assert.deepEqual(await approve(), ['staged']);
  const changed = (id, copy) => { if (id === 'buy-two-of-three') copy.steps[0].checks[0].value = { total: 17 }; };
  assert.deepEqual(await approve(changed), ['blocked', ['expectation-conflict', 'buy-two-of-three']]);
});
