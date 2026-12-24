// Review of #4254 at d8fbb65df. Every test here fails on that commit.
// Run: cargo build -p pdd-cli && node --test test/review-4254.test.mjs
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { CASES_SCHEMA, generatePromptBatch, inventoryId, stagedSources } from '../runtime-jit/migration-batch.mjs';

const FIXTURE = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const plan = name => JSON.parse(readFileSync(join(FIXTURE, name), 'utf8'));
const CHECKOUT = plan('expected-checkout.json');
const PRICING = plan('expected-pricing.json');
const PDD_BIN = [process.env.PDD_TEST_NATIVE_DIR && join(process.env.PDD_TEST_NATIVE_DIR, 'pdd'), resolve('target/debug/pdd'), resolve('target/release/pdd')]
  .find(path => path && existsSync(path));
const needsPdd = PDD_BIN ? false : 'no pdd binary: run cargo build -p pdd-cli or set PDD_TEST_NATIVE_DIR';

const put = (root, path, value) => {
  mkdirSync(dirname(join(root, path)), { recursive: true });
  writeFileSync(join(root, path), typeof value === 'string' ? value : JSON.stringify(value, null, 2) + '\n');
};
function shop(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-review-4254-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(FIXTURE, 'repo'), root, { recursive: true });
  return root;
}
const sh = (cwd, command, ...args) => {
  const { status, stdout, stderr } = spawnSync(command, args, { cwd, encoding: 'utf8', env: { ...process.env, GIT_CONFIG_GLOBAL: '/dev/null' } });
  return { status, out: `${stdout}${stderr}`.trim() };
};
const commitAll = root => {
  sh(root, 'git', 'init', '-q');
  sh(root, 'git', 'add', '-A');
  sh(root, 'git', '-c', 'user.name=t', '-c', 'user.email=t@example.com', 'commit', '-qm', 'start');
};

function freeze(record, cases) {
  const batch = record.batches.at(-1);
  const files = [...batch.modules, ...batch.contract_refs.map(ref => ref.module)]
    .flatMap(id => record.modules.find(m => m.id === id).files.map(f => f.path));
  const sha = path => createHash('sha256').update(readFileSync(join(FIXTURE, 'repo', path))).digest('hex');
  const body = { schema: CASES_SCHEMA, plan_id: record.plan_id, batch: batch.id, batch_key: batch.key,
    sources: [...new Set(files)].sort().map(path => ({ path, sha256: sha(path) })), rules: {}, cases };
  return { ...body, inventory_id: inventoryId(body) };
}
const step = (step_id, operation, input, outcome, effects) => ({ step_id, operation, input, outcome, ...(effects ? { effects } : {}) });
const ok = result => ({ status: 'returned', result });
const failed = code => ({ status: 'domain-error', error: { code } });
const kase = (case_id, module, steps, more = {}) => ({ case_id, module, origin: 'request', ref: 'request', summary: `Case ${case_id}.`,
  held_out: false, initial_world: {}, resources: [], runs: 2, steps, ...more });
const HELD = { origin: 'challenge', ref: 'challenge', held_out: true };
const teas = stock => [{ resource: 'inventory-db', mode: 'simulation', digest: `seed:${stock}-teas`, tables: { items: { columns: ['sku', 'stock'], rows: [['tea', stock]] } } }];
const calls = (read, write) => [{ resource: 'inventory-db', access: 'read', count: read }, { resource: 'inventory-db', access: 'write', count: write }];
const tea = qty => ({ sku: 'tea', qty, price: 7 });
const TWO = { cart: { lines: [tea(2)] } };
const SINGLES = { cart: { lines: [tea(1), tea(1)] } };
const CHECKOUT_CASES = [
  kase('buy-two-of-three', 'src/checkout.js', [step('buy', 'checkout', TWO, ok({ total: 14 }), calls(1, 1))], { resources: teas(3) }),
  kase('buy-two-of-one', 'src/checkout.js', [step('buy', 'checkout', TWO, failed('OUT_OF_STOCK'), calls(1, 0))], { resources: teas(1) }),
  kase('two-single-lines', 'src/checkout.js', [step('buy', 'checkout', SINGLES, ok({ total: 14 }), calls(2, 2))], { resources: teas(3), ...HELD }),
];
const PRICING_CASES = [
  kase('two-lines', 'src/pricing.js', [step('quote', 'quote', { lines: [{ qty: 2, price: 3 }, { qty: 1, price: 4 }] }, ok(10))]),
  kase('one-line', 'src/pricing.js', [step('quote', 'quote', { lines: [{ qty: 3, price: 5 }] }, ok(15))], HELD),
];
const provider = ({ prompt = '# Moved\n', onCall } = {}) => async ({ request }) => {
  onCall?.();
  return { modules: request.modules.map(m => ({ module: m.module, prompt,
    story: { title: `Use ${m.module}`, role: 'As a shop owner, I want this step to keep working, so that orders go through.' } })) };
};
const generate = (root, record, cases, options) =>
  generatePromptBatch({ root, plan: record, batch: record.batches.at(-1).id, cases: freeze(record, cases), provider: provider(options) });

test('1. no two generated tests expect different answers to the same call', async t => {
  const root = shop(t);
  const out = await generate(root, CHECKOUT, CHECKOUT_CASES);
  if (out.status !== 'staged') return; // stopping to ask for the starting stock is fine too
  const seen = new Map();
  for (const { path, bytes } of stagedSources(root, out.stage_dir).filter(s => s.path.endsWith('.json'))) {
    const { initial_world, steps: [first] } = JSON.parse(bytes);
    const start = JSON.stringify([initial_world, first.input]);
    const answer = JSON.stringify(first.checks.map(c => [c.target, c.value]));
    assert.equal(seen.get(start) ?? answer, answer, `${path} starts like another test and expects something else`);
    seen.set(start, answer);
  }
});

test('2. generating leaves the project\'s own Git status and pdd lint as they were', async t => {
  const root = shop(t);
  put(root, 'prompts/hello.prompt.md', '# Hello\n\nSays hello.\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `hello` | `{ name: text }` | `text` | — | — |\n');
  put(root, 'user_stories/hello.md', '# Say hello\n\nAs a clerk, I want a greeting, so that I feel welcome.\n\n## Acceptance criteria\n\n1. **greets** Hello Sam.\n');
  put(root, 'tests/hello.json', { entry_path: 'prompts/hello.prompt.md', steps: [{ id: 's', op: 'hello', input: { name: 'Sam' }, checks: { greets: [['result', '', '=', 'Hello Sam.']] } }] });
  commitAll(root);
  if (PDD_BIN) assert.equal(sh(root, PDD_BIN, 'lint').status, 0);
  assert.equal((await generate(root, PRICING, PRICING_CASES)).status, 'staged');
  if (PDD_BIN) {
    const lint = sh(root, PDD_BIN, 'lint');
    assert.equal(lint.status, 0, lint.out.slice(0, 600));
  }
  assert.equal(sh(root, 'git', 'status', '--short', '-uall').out, '');
});

const approved = (steps, initial_world = {}) => ({ entry_path: 'prompts/checkout.prompt.md', initial_world,
  steps: steps.map(([id, input, ...checks]) => ({ id, op: 'checkout', input, checks: { promise: checks } })) });
async function reachesProvider(t, cases, approvedTest) {
  const root = shop(t);
  put(root, 'tests/runtime/approved.json', approvedTest);
  let reached = false;
  const out = await generate(root, CHECKOUT, cases, { onCall: () => { reached = true; } });
  return { reached, codes: out.diagnostics.map(d => d.code) };
}
const STOCK = { stock: { tea: 3 } };
for (const [name, check, world] of [
  ['a field, with the stock stated in initial_world', ['result', '/total', '=', 17], STOCK],
  ['the whole result, with the stock stated in initial_world', ['result', '', '=', { total: 17 }], STOCK],
  ['exists false', ['result', '/total', 'exists', false], {}],
  ['lte 10', ['result', '/total', 'lte', 10], {}],
]) {
  test(`3. an approved test that disagrees with the captured 14 stops before any AI call: ${name}`, async t => {
    assert.equal((await reachesProvider(t, CHECKOUT_CASES, approved([['s', SINGLES, check]], world))).reached, false);
  });
}

const SELL_OUT = [
  kase('sell-out', 'src/checkout.js', [step('first', 'checkout', TWO, ok({ total: 14 })), step('second', 'checkout', TWO, failed('OUT_OF_STOCK'))], { initial_world: STOCK }),
  kase('one-tea', 'src/checkout.js', [step('buy', 'checkout', { cart: { lines: [tea(1)] } }, ok({ total: 7 }))], { initial_world: STOCK, ...HELD }),
];
const HTTP = { status: 201, body: '{"total":14}' };
const POSTS = [kase('post', 'src/checkout.js', [step('post', 'checkout', SINGLES, ok(HTTP))]), kase('other', 'src/checkout.js', [step('post', 'checkout', TWO, ok(HTTP))], HELD)];
for (const [name, cases, test_] of [
  ['two steps that match the case step for step', SELL_OUT, approved([['first', TWO, ['result', '', '=', { total: 14 }]], ['second', TWO, ['error', '=', 'OUT_OF_STOCK']]], STOCK)],
  ['a field inside a JSON body', POSTS, approved([['s', SINGLES, ['result', '/status', '=', 201], ['result', '/body#json:/total', '=', 14]]])],
]) {
  test(`3. an approved test that agrees with the case does not stop generation: ${name}`, async t => {
    assert.deepEqual(await reachesProvider(t, cases, test_), { reached: true, codes: [] });
  });
}

test('3. an approved copy of a generated test does not stop the next run', async t => {
  const root = shop(t);
  const out = await generate(root, CHECKOUT, CHECKOUT_CASES);
  const generated = JSON.parse(readFileSync(join(root, out.stage_dir, 'tests/runtime/checkout.buy-two-of-three.json'), 'utf8'));
  assert.deepEqual(await reachesProvider(t, CHECKOUT_CASES, generated), { reached: true, codes: [] });
});

// Lint wants a simulation binding when a prompt lists exactly one port, as a prompt for src/report.js would.
test('4. a prompt that lists its one call under External ports passes pdd lint', { skip: needsPdd }, async t => {
  const root = shop(t);
  const prompt = '# Checkout\n\nPrices the cart.\n\n## Interface\n\n| Operation | Takes | Returns | Errors | Calls |\n|---|---|---|---|---|\n| `checkout` | `{ cart: Cart }` | `{ total: int }` | `OUT_OF_STOCK` | `pricing.quote` |\n\n## External ports\n\n- `pricing.quote`\n';
  // What capture (#4268) records for the same cases. An order that fails is never priced.
  const priced = s => s.outcome.status === 'returned';
  const recorded = CHECKOUT_CASES.map(c => ({ ...c, steps: c.steps.map(s => ({ ...s, calls: [
    ...s.input.cart.lines.map(({ sku, qty }) => ({ module: 'src/inventory.js', operation: 'reserve', input: { sku, qty }, outcome: priced(s) ? ok(null) : s.outcome })),
    ...(priced(s) ? [{ module: 'src/pricing.js', operation: 'quote', input: { lines: s.input.cart.lines }, outcome: ok(s.outcome.result.total) }] : []),
  ] })) }));
  const out = await generate(root, CHECKOUT, recorded, { prompt });
  assert.equal(out.status, 'staged');
  assert.deepEqual(out.diagnostics.map(d => [d.code, d.port]), [['call-not-listed', 'inventory.reserve']], 'the prompt leaves out one call');
  const staged = mkdtempSync(join(tmpdir(), 'pdd-review-4254-lint-'));
  t.after(() => rmSync(staged, { recursive: true, force: true }));
  cpSync(join(root, out.stage_dir), staged, { recursive: true });
  const lint = sh(staged, PDD_BIN, 'lint');
  assert.equal(lint.status, 0, lint.out.slice(0, 600));
});

test('5. a test that a person adds to the staged folder is not moved away without a word', async t => {
  const root = shop(t);
  const first = await generate(root, PRICING, PRICING_CASES);
  const mine = `${first.stage_dir}/tests/runtime/pricing.my-own-case.json`;
  put(root, mine, { mine: true });
  const again = structuredClone(PRICING_CASES);
  again[0].summary = 'A new summary.';
  const second = await generate(root, PRICING, again);
  assert.ok(existsSync(join(root, mine)) || JSON.stringify(second.diagnostics).includes('my-own-case'),
    `${second.status}, no diagnostics, and the file is gone from the staged folder`);
});
