// #4274 seen from #4254: an approved compact test whose step takes its input from a named seed
// ("from") must be compared with the frozen case on the input the author meant, not on {}.

import assert from 'node:assert/strict';
import test from 'node:test';
import { createHash } from 'node:crypto';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { CASES_SCHEMA, generatePromptBatch, inventoryId } from '../runtime-jit/migration-batch.mjs';

const FIXTURE = fileURLToPath(new URL('./fixtures/migration-plan/shop/', import.meta.url));
const PRICING = JSON.parse(readFileSync(join(FIXTURE, 'expected-pricing.json'), 'utf8'));
const BATCH = 'batch:src/pricing.js';

function repo(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-named-input-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  cpSync(join(FIXTURE, 'repo'), root, { recursive: true });
  return root;
}

const sha = path => createHash('sha256').update(readFileSync(join(FIXTURE, 'repo', path))).digest('hex');
function freeze(cases) {
  const batch = PRICING.batches.find(b => b.id === BATCH);
  const files = [...batch.modules, ...batch.contract_refs.map(ref => ref.module)]
    .flatMap(id => PRICING.modules.find(m => m.id === id).files.map(f => f.path));
  const body = {
    schema: CASES_SCHEMA, plan_id: PRICING.plan_id, batch: batch.id, batch_key: batch.key,
    sources: [...new Set(files)].sort().map(path => ({ path, sha256: sha(path) })), rules: {}, cases,
  };
  return { ...body, inventory_id: inventoryId(body) };
}
const quote = (case_id, input, result, more = {}) => ({
  case_id, module: 'src/pricing.js', origin: 'request', ref: 'request: keep pricing', summary: `${case_id} costs ${result}.`,
  held_out: false, initial_world: {}, resources: [], runs: 2,
  steps: [{ step_id: 'run', operation: 'quote', input, outcome: { status: 'returned', result } }], ...more,
});
const ONE_LINE = { lines: [{ qty: 1, price: 1 }] };
const BASE = [
  quote('quote-empty', { lines: [] }, 0),
  quote('quote-one', ONE_LINE, 1),
  quote('quote-three', { lines: [{ qty: 3, price: 5 }] }, 15, { origin: 'challenge', ref: 'challenge: one line', held_out: true }),
];
const CASES = freeze(BASE);
// The same cases plus one whose input really is {}.
const WITH_EMPTY_INPUT = freeze([...BASE, quote('quote-nothing', {}, 0)]);

// One approved compact test, quote step only. `step` is either { from } or { input }.
function approve(root, step, expected) {
  mkdirSync(join(root, 'tests/runtime'), { recursive: true });
  writeFileSync(join(root, 'tests/runtime/approved-pricing.json'), JSON.stringify({
    entry_path: 'prompts/pricing.prompt.md',
    seeds: { empty_order: { lines: [] }, one_line: ONE_LINE },
    steps: [{ id: 's', op: 'quote', ...step, checks: { free: [['result', '', '=', expected]] } }],
  }));
}

// A provider that stops the run as soon as it is called: we only care about the conflict check.
const stop = async () => { throw new Error('reached the provider'); };
const run = (root, cases = CASES) => generatePromptBatch({ root, plan: PRICING, batch: BATCH, provider: stop, cases, limits: { max_attempts: 1 } });
const codes = result => (result.diagnostics ?? []).map(d => d.code);
const conflicts = result => (result.diagnostics ?? []).filter(d => d.code === 'expectation-conflict').map(d => d.case);

test('control: a direct input that disagrees with a frozen case is a conflict', async t => {
  const root = repo(t);
  approve(root, { input: { lines: [] } }, 1);
  const result = await run(root);
  assert.equal(result.provider_calls, 0);
  assert.deepEqual(conflicts(result), ['quote-empty']);
});

test('a named input that disagrees with a frozen case is a conflict', async t => {
  const root = repo(t);
  approve(root, { from: 'empty_order' }, 1); // the author means { lines: [] }, and 0 is right, not 1
  const result = await run(root);
  assert.deepEqual(conflicts(result), ['quote-empty'], `missed conflict; status ${result.status}, codes ${codes(result)}`);
  assert.equal(result.provider_calls, 0);
});

test('control: a direct input that agrees with its frozen case is no conflict', async t => {
  const root = repo(t);
  approve(root, { input: ONE_LINE }, 1);
  assert.deepEqual(conflicts(await run(root, WITH_EMPTY_INPUT)), []);
});

test('a named input that agrees with its frozen case is no conflict', async t => {
  const root = repo(t);
  approve(root, { from: 'one_line' }, 1); // right for { lines: [{ qty: 1, price: 1 }] }
  assert.deepEqual(conflicts(await run(root, WITH_EMPTY_INPUT)), [], 'false conflict with a case whose input is {}');
});
