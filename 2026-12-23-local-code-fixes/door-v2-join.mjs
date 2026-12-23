// Existing code behind pdd.door.v2: the wire loop from #4314, with the executor from #4256 running the code.
// From a checkout of #4256, with 4256-fix.patch applied:
//   curl -sLO https://raw.githubusercontent.com/promptdriven/pdd/b2f0026afc/runtime-jit/door-v2-js.mjs
//   node door-v2-join.mjs . door-v2-js.mjs
import { cpSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { PassThrough } from 'node:stream';
import { pathToFileURL } from 'node:url';

const [checkout, wire] = process.argv.slice(2).map(path => resolve(path));
const load = path => import(pathToFileURL(path).href);
const { createCodeExecutor, resolveHybrid } = await load(join(checkout, 'runtime-jit/hybrid-host.mjs'));
const { targetPrompt } = await load(join(checkout, 'runtime-jit/migration-batch.mjs'));
const { serveDoor } = await load(wire);

// The sample shop, its saved plan, and three teas in stock.
const shop = join(checkout, 'test/fixtures/migration-plan/shop');
const root = mkdtempSync(join(tmpdir(), 'pdd-door-join-'));
cpSync(join(shop, 'repo'), root, { recursive: true });
const plan = JSON.parse(readFileSync(join(shop, 'expected-checkout.json'), 'utf8'));
const resources = { 'inventory-db': { kind: 'simulation', adapter: 'src/db.js', grants: ['read', 'write'],
  seed: { tables: { items: { columns: ['sku', 'stock'], rows: [['tea', 3]] } } } } };
const results = { 'src/inventory.js#reserve': { undefined: 'null' } };
const hybrid = resolveHybrid({ root, plan, batch: 'batch:src/checkout.js', resources, results });
const scenario = await createCodeExecutor({ root, hybrid, resources }).openScenario();

// The join. serveDoor calls dispatch(prompt, op, input), and the executor maps input names to parameters.
const moduleFor = new Map(Object.values(hybrid.routes).map(route => [targetPrompt(route.module), route.module]));
async function dispatch(prompt, op, input) {
  const { outcome } = await scenario.call({ path: moduleFor.get(prompt), operation: op, input });
  if (outcome.status === 'returned') return outcome.result;
  throw Object.assign(new Error(outcome.error.code), { code: outcome.error.code });
}

const calls = [
  ['prompts/pricing.prompt.md', 'quote', { lines: [{ qty: 2, price: 7 }] }],
  ['prompts/inventory.prompt.md', 'reserve', { sku: 'tea', qty: 2 }],
  ['prompts/inventory.prompt.md', 'reserve', { sku: 'tea', qty: 2 }],
];
const input = new PassThrough();
for (const [i, [prompt, op, value]] of calls.entries()) input.write(JSON.stringify({ v: 'pdd.door.v2', id: i + 1, call: { prompt, op, input: value } }) + '\n');
input.end();
let next = 0;
await serveDoor({ dispatch }, input, async line => { const [prompt, op, value] = calls[next++]; console.log(`${prompt} ${op} ${JSON.stringify(value)}\n  ${line.trim()}`); });
scenario.close();
rmSync(root, { recursive: true, force: true });
