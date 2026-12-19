// #4137: staged prompt, Story and scenario JSON for one migration batch, grounded in evidence.

import assert from 'node:assert/strict';
import test from 'node:test';
import { cpSync, existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { generatePromptBatch, stagedSources, targetPrompt } from '../runtime-jit/migration-batch.mjs';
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

const LINES = { lines: [{ sku: 'tea', qty: 2, price: 3 }] };
const CASES = {
  'src/checkout.js': [
    { name: 'checkout-total', operation: 'checkout', input: { cart: LINES }, summary: 'Checking out 2 teas at $3 gives a total of 6.' },
    { name: 'checkout-out-of-stock', operation: 'checkout', input: { cart: { lines: [{ sku: 'gone', qty: 1, price: 5 }] } }, summary: 'Checking out a sold-out item fails with OUT_OF_STOCK.' },
  ],
  'src/pricing.js': [
    { name: 'quote-two-lines', operation: 'quote', input: { lines: [{ qty: 2, price: 3 }, { qty: 1, price: 4 }] }, summary: 'Two lines cost 10.' },
    { name: 'quote-empty', operation: 'quote', input: { lines: [] }, summary: 'An empty order costs 0.' },
  ],
  'src/orders/place.js': [
    { name: 'place-order', operation: 'place', input: { order: { id: 'o1', lines: [] } }, summary: 'Placing an empty order costs 0.' },
  ],
  'src/orders/notify.js': [
    { name: 'notify-sent', operation: 'notify', input: { id: 'o1' }, summary: 'Notifying order o1 says it was sent.' },
  ],
};

// A deterministic fake provider: prose and inputs only. It records every request it sees.
function fakeProvider({ only, onCall } = {}) {
  const calls = [];
  const provider = async ({ request, signal, attempt }) => {
    calls.push(request);
    if (onCall) await onCall({ request, signal, attempt });
    return {
      modules: request.modules.filter(m => !only || only.includes(m.module)).map(m => ({
        module: m.module,
        prompt: `# ${m.module}\n\nMoved from ${m.module}.\n`,
        story: { title: `Use ${m.module}`, role: 'As a shop owner, I want this step to keep working, so that orders go through.' },
        cases: CASES[m.module],
      })),
    };
  };
  return { provider, calls };
}

const CHECKOUT_EXAMPLES = [
  { module: 'src/checkout.js', operation: 'checkout', input: { cart: LINES }, expected: { total: 6 }, label: 'reviewed: tea order' },
  { module: 'src/checkout.js', operation: 'checkout', input: { cart: { lines: [{ sku: 'gone', qty: 1, price: 5 }] } },
    expected_error: { code: 'OUT_OF_STOCK' }, label: 'reviewed: sold out' },
];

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

test('checkout is staged with Story and test JSON, and its code dependencies stay untouched', async t => {
  const root = repo(t);
  const before = listFiles(root, 'src');
  const { provider, calls } = fakeProvider();
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, examples: CHECKOUT_EXAMPLES });
  assert.equal(out.status, 'staged', JSON.stringify(out.diagnostics));
  assert.equal(out.provider_calls, 1);
  assert.equal(calls.length, 1);
  assert.deepEqual(out.staged.map(f => f.target), ['prompts/checkout.prompt.md', 'tests/runtime/checkout.json', 'user_stories/checkout.md']);
  assert.equal(out.stage_dir, '.pdd/migrate/staged/src-checkout.js');
  assert.deepEqual(listFiles(root, 'src'), before, 'pricing, inventory and the rest of the code are unchanged');
  assert(!existsSync(join(root, 'prompts')) && !existsSync(join(root, 'user_stories')), 'nothing outside the stage folder');
  assert.deepEqual(out.operations[0].evidence.map(e => [e.case, e.source]), [['checkout-total', 'example'], ['checkout-out-of-stock', 'example']]);
  const manifest = JSON.parse(readFileSync(join(root, out.stage_dir, 'manifest.json'), 'utf8'));
  assert.equal(manifest.plan_id, CHECKOUT.plan_id);
  assert.deepEqual(manifest.contracts.map(c => [c.module, c.route]), [['src/inventory.js', 'code'], ['src/pricing.js', 'code']]);
  const story = readFileSync(join(root, out.stage_dir, 'user_stories/checkout.md'), 'utf8');
  assert.match(story, /^1\. \*\*checkout-total\*\* /m);
  assert.match(story, /^2\. \*\*checkout-out-of-stock\*\* /m);

  // A second selection does not regenerate the first.
  const { provider: second, calls: secondCalls } = fakeProvider();
  const pricing = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: second });
  assert.equal(pricing.status, 'staged', JSON.stringify(pricing.diagnostics));
  assert.deepEqual(secondCalls.map(r => r.modules.map(m => m.module)), [['src/pricing.js']]);
  assert.equal(readFileSync(join(root, out.stage_dir, 'user_stories/checkout.md'), 'utf8'), story);
});

test('discovery derives vectors from whole-result and domain-error cases', async t => {
  const root = repo(t);
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: fakeProvider().provider, examples: CHECKOUT_EXAMPLES });
  const [row] = discoverOperations({ sources: stagedSources(root, out.stage_dir) });
  assert.equal(row.path, targetPrompt('src/checkout.js'));
  assert.equal(row.operation, 'checkout');
  assert.equal(row.vector_source, 'stories');
  assert.deepEqual(row.vectors, [
    { input: { cart: LINES }, expected: { total: 6 } },
    { input: { cart: { lines: [{ sku: 'gone', qty: 1, price: 5 }] } }, expected_error: { code: 'OUT_OF_STOCK' } },
  ]);
  assert(row.files.every(f => !f.path.startsWith('tests/')), 'test files are not compiler input');
});

test('the current code grounds expected values when it can run', async t => {
  const root = repo(t);
  const out = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: fakeProvider().provider });
  assert.equal(out.status, 'staged', JSON.stringify(out.diagnostics));
  assert.deepEqual(out.operations[0].evidence.map(e => [e.case, e.source, e.ref]),
    [['quote-two-lines', 'implementation', 'src/pricing.js#quote'], ['quote-empty', 'implementation', 'src/pricing.js#quote']]);
  const [row] = discoverOperations({ sources: stagedSources(root, out.stage_dir) });
  assert.deepEqual(row.vectors.map(v => v.expected), [10, 0]);

  // Code that cannot run here (checkout reaches the database) is missing evidence, never a guess.
  const checkout = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: fakeProvider().provider });
  assert.equal(checkout.status, 'blocked');
  assert.deepEqual(checkout.diagnostics.map(d => d.code), ['missing-evidence', 'missing-evidence', 'no-cases']);
  assert.match(checkout.diagnostics[0].message, /no database configured/);
});

test('a partial-only case is staged but cannot become validated', async t => {
  const root = repo(t);
  const examples = [{ module: 'src/checkout.js', operation: 'checkout', input: { cart: LINES }, label: 'reviewed: total only',
    checks: [{ target: 'result', path: '/total', op: 'equals', value: 6 }] }];
  const provider = async ({ request }) => ({ modules: request.modules.map(m => ({ module: m.module, prompt: '# Checkout\n',
    story: { title: 'Check out', role: 'As a shop owner, I want checkout to work, so that I get paid.' }, cases: [CASES['src/checkout.js'][0]] })) });
  const out = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, examples });
  assert.equal(out.status, 'staged');
  assert.deepEqual(out.diagnostics.map(d => d.code), ['missing-complete-outcome']);
  assert.equal(out.operations[0].validatable, false);
  const [row] = discoverOperations({ sources: stagedSources(root, out.stage_dir) });
  assert.deepEqual(row.vectors, []);
  assert.equal(row.vector_source, null);
});

test('a conflict, a cancel, an incomplete cycle or a source edit stages nothing', async t => {
  const root = repo(t);
  const stageRoot = join(root, '.pdd');
  // Conflict: a reviewed example disagrees with the current code.
  const conflict = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: fakeProvider().provider,
    examples: [{ module: 'src/pricing.js', operation: 'quote', input: { lines: [] }, expected: 1, label: 'reviewed: wrong' }] });
  assert.equal(conflict.status, 'blocked');
  assert.deepEqual(conflict.diagnostics.map(d => d.code), ['expectation-conflict']);
  assert.deepEqual(conflict.diagnostics[0].evidence.map(e => [e.source, e.expected]), [['example', 1], ['implementation', 0]]);
  assert(!existsSync(stageRoot));

  // Cancel during generation.
  const controller = new AbortController();
  const cancelled = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', signal: controller.signal,
    provider: fakeProvider({ onCall: () => controller.abort() }).provider });
  assert.equal(cancelled.status, 'cancelled');
  assert(!existsSync(stageRoot));

  // A cycle is staged together or not at all.
  const partial = await generatePromptBatch({ root, plan: ORDERS, batch: ORDERS.batches[0].id, provider: fakeProvider({ only: ['src/orders/place.js'] }).provider });
  assert.equal(partial.status, 'blocked');
  assert.deepEqual(partial.diagnostics.map(d => [d.code, d.modules]), [['incomplete-cycle', ['src/orders/notify.js']]]);
  assert.equal(partial.provider_calls, 1, 'an incomplete cycle is not retried');
  assert(!existsSync(stageRoot));
  const whole = await generatePromptBatch({ root, plan: ORDERS, batch: ORDERS.batches[0].id, provider: fakeProvider().provider });
  assert.equal(whole.status, 'staged', JSON.stringify(whole.diagnostics));
  assert.deepEqual(whole.staged.filter(f => f.target.endsWith('.prompt.md')).map(f => f.target), ['prompts/orders/notify.prompt.md', 'prompts/orders/place.prompt.md']);
  rmSync(stageRoot, { recursive: true, force: true });

  // The code changes while the provider runs.
  const edited = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js',
    provider: fakeProvider({ onCall: () => writeFileSync(join(root, 'src/pricing.js'), 'export function quote() { return 1; }\n') }).provider });
  assert.equal(edited.status, 'blocked');
  assert.deepEqual(edited.diagnostics.map(d => [d.code, d.path]), [['source-changed', 'src/pricing.js']]);
  assert(!existsSync(stageRoot));
  // And a stale plan is refused before any spending.
  const stale = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: fakeProvider().provider });
  assert.deepEqual([stale.status, stale.provider_calls, stale.diagnostics[0].code], ['blocked', 0, 'source-changed']);
});

test('the provider never sees checks, expected values or test files', async t => {
  const root = repo(t);
  const { provider, calls } = fakeProvider();
  await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, examples: CHECKOUT_EXAMPLES });
  const seen = JSON.stringify(calls);
  for (const word of ['expected', 'checks', '"total":6', 'reviewed:', 'test/checkout.test.js', 'tests/runtime']) {
    assert(!seen.includes(word), `the provider request contains ${word}`);
  }
  assert.deepEqual(calls[0].modules[0].files.map(f => f.path), ['src/checkout.js']);
  assert.deepEqual(calls[0].dependencies.map(d => d.module), ['src/inventory.js', 'src/pricing.js']);

  // A reply that tries to carry its own expected value is refused.
  const cheat = async ({ request }) => ({ modules: request.modules.map(m => ({ module: m.module, prompt: '# x\n',
    story: { title: 't', role: 'r' }, cases: [{ ...CASES['src/checkout.js'][0], expected: { total: 6 } }] })) });
  const refused = await generatePromptBatch({ root: repo(t), plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: cheat, examples: CHECKOUT_EXAMPLES, limits: { max_attempts: 1 } });
  assert.deepEqual([refused.status, refused.diagnostics[0].code], ['blocked', 'reply-invalid']);
});

test('a retry reuses staged work, keeps a person\'s edits and stops after the attempt limit', async t => {
  const root = repo(t);
  const { provider, calls } = fakeProvider();
  const first = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, examples: CHECKOUT_EXAMPLES });
  const again = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, examples: CHECKOUT_EXAMPLES });
  assert.equal(again.status, 'reused');
  assert.equal(again.provider_calls, 0);
  assert.equal(calls.length, 1);
  assert.deepEqual(again.staged, first.staged);
  const test = JSON.parse(readFileSync(join(root, first.stage_dir, 'tests/runtime/checkout.json'), 'utf8'));
  assert.equal(test.steps.length, 2, 'no duplicated steps');

  const storyPath = join(root, first.stage_dir, 'user_stories/checkout.md');
  writeFileSync(storyPath, readFileSync(storyPath, 'utf8') + '\nA note from the reviewer.\n');
  const kept = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider, examples: CHECKOUT_EXAMPLES.slice(0, 1) });
  assert.deepEqual([kept.status, kept.diagnostics[0].code, calls.length], ['blocked', 'staged-edited', 1]);
  assert.match(readFileSync(storyPath, 'utf8'), /A note from the reviewer/);

  let failures = 0;
  const failing = async () => { failures += 1; throw new Error('agent offline'); };
  const failed = await generatePromptBatch({ root, plan: PRICING, batch: 'batch:src/pricing.js', provider: failing, limits: { max_attempts: 2 } });
  assert.deepEqual([failed.status, failed.provider_calls, failures, failed.diagnostics[0].code], ['blocked', 2, 2, 'provider-failed']);
});

test('a blocked or unknown batch and an existing prompt are refused before any provider call', async t => {
  const root = repo(t);
  const never = async () => { throw new Error('must not be called'); };
  const unknown = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:nope', provider: never });
  assert.deepEqual([unknown.status, unknown.diagnostics[0].code], ['blocked', 'unknown-batch']);
  const blocked = structuredClone(CHECKOUT);
  blocked.batches[0].blocked = true;
  assert.equal((await generatePromptBatch({ root, plan: blocked, batch: 'batch:src/checkout.js', provider: never })).diagnostics[0].code, 'batch-blocked');
  cpSync(join(root, 'src/checkout.js'), join(root, 'prompts/checkout.prompt.md'), { recursive: true });
  const exists = await generatePromptBatch({ root, plan: CHECKOUT, batch: 'batch:src/checkout.js', provider: never });
  assert.deepEqual([exists.status, exists.diagnostics[0].code, exists.provider_calls], ['blocked', 'target-exists', 0]);
});
