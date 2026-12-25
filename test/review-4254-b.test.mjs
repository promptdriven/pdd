// Second review of #4254, at c3878d3bb. Both tests fail on that commit.
// Run: node --test test/review-4254-b.test.mjs
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { cpSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { CASES_SCHEMA, generatePromptBatch, inventoryId } from '../runtime-jit/migration-batch.mjs';

const SHOP = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const PLAN = JSON.parse(readFileSync(join(SHOP, 'expected-checkout.json'), 'utf8'));
const sha = path => createHash('sha256').update(readFileSync(join(SHOP, 'repo', path))).digest('hex');
const tea = qty => ({ sku: 'tea', qty, price: 7 });
const returned = result => ({ status: 'returned', result });
const failed = code => ({ status: 'domain-error', error: { code } });
const reserve = (qty, outcome = returned(null)) => ({ module: 'src/inventory.js', operation: 'reserve', input: { sku: 'tea', qty }, outcome });
const quote = lines => ({ module: 'src/pricing.js', operation: 'quote', input: { lines }, outcome: returned(14) });
const stock = left => [{ resource: 'inventory-db', mode: 'simulation', tables: { items: { columns: ['sku', 'stock'], rows: [['tea', left]] } } }];
const kase = (case_id, left, lines, outcome, calls, more = {}) => ({ case_id, module: 'src/checkout.js', origin: 'request', ref: 'request', summary: `Case ${case_id}.`, held_out: false,
  initial_world: {}, resources: stock(left), runs: 2, steps: [{ step_id: 'buy', operation: 'checkout', input: { cart: { lines } }, outcome,
    effects: [{ resource: 'inventory-db', access: 'read', count: 1 }, { resource: 'inventory-db', access: 'write', count: outcome.status === 'returned' ? 1 : 0 }], calls }], ...more });

// The staged tests of a checkout prompt that lists both of its calls. The calls are what capture (#4268) records.
async function staged(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-review-4254-b-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(SHOP, 'repo'), root, { recursive: true });
  const batch = PLAN.batches.find(b => b.id === 'batch:src/checkout.js');
  const body = { schema: CASES_SCHEMA, plan_id: PLAN.plan_id, batch: batch.id, batch_key: batch.key, sources: [{ path: 'src/checkout.js', sha256: sha('src/checkout.js') }], rules: {}, cases: [
    kase('two-of-three', 3, [tea(2)], returned({ total: 14 }), [reserve(2), quote([tea(2)])]),
    kase('two-of-one', 1, [tea(2)], failed('OUT_OF_STOCK'), [reserve(2, failed('OUT_OF_STOCK'))]),
    kase('split', 3, [tea(1), tea(1)], returned({ total: 14 }), [reserve(1), reserve(1), quote([tea(1), tea(1)])], { origin: 'challenge', ref: 'challenge', held_out: true }),
  ] };
  const prompt = '# Checkout\n\nTake each line from the stock, then price the cart.\n\n## External ports\n\n- `inventory.reserve`\n- `pricing.quote`\n';
  const out = await generatePromptBatch({ root, plan: PLAN, batch: batch.id, cases: { ...body, inventory_id: inventoryId(body) },
    provider: async ({ request }) => ({ modules: request.modules.map(m => ({ module: m.module, prompt, story: { title: 'Check out', role: 'As a shopper, I want to pay, so that I get my tea.' } })) }) });
  assert.equal(out.status, 'staged', JSON.stringify(out.diagnostics));
  return id => JSON.parse(readFileSync(join(root, out.stage_dir, `tests/runtime/checkout.${id}.json`), 'utf8'));
}

test('1. a test says how often the original code made each call', async t => {
  // On the answer alone, a prompt that never takes the stock, or takes it twice, still passes.
  const read = await staged(t);
  const counts = id => Object.fromEntries(read(id).steps[0].checks.filter(c => c.target === 'calls').map(c => [c.path, c.value]));
  assert.deepEqual(counts('two-of-three'), { '/resources/checkout-inventory-reserve': 1, '/resources/checkout-pricing-quote': 1 });
  assert.deepEqual(counts('split'), { '/resources/checkout-inventory-reserve': 2, '/resources/checkout-pricing-quote': 1 });
  assert.deepEqual(counts('two-of-one'), { '/resources/checkout-inventory-reserve': 1, '/resources/checkout-pricing-quote': 0 });
  // The runtime does not count a call that finds no answer, so the port needs a binding that accepts the call.
  assert.notDeepEqual(read('two-of-one').simulation['pricing.quote']?.cases, []);
});

test('2. a failed call is answered as { error: { code } }, as a prompt sees it', async t => {
  const read = await staged(t);
  assert.deepEqual(read('two-of-one').simulation['inventory.reserve'].cases[0].result, { error: { code: 'OUT_OF_STOCK' } });
});
