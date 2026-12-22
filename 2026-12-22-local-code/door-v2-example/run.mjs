// Drives the shop through the Runtime Client's own door pool. Needs Node 22.16+ and @promptdriven/runtime-client 2.6.0.
import { spawn } from 'node:child_process';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';
import { createDoorPool } from '@promptdriven/runtime-client/door-v2.mjs';

const here = path => fileURLToPath(new URL(path, import.meta.url));
const CHECKOUT = 'prompts/checkout.prompt.md';
const INVENTORY = 'prompts/inventory.prompt.md'; // the path inventory.js would get. No such prompt exists yet.
const PRICING = 'prompts/pricing.prompt.md';

function worker(setup) {
  const child = spawn(process.execPath, [here('./worker.mjs'), here('./shop'), JSON.stringify(setup)], { stdio: ['pipe', 'pipe', 'inherit'] });
  const lines = createInterface({ input: child.stdout })[Symbol.asyncIterator]();
  return { write: async frame => { child.stdin.write(frame); }, read: async () => (await lines.next()).value + '\n', close: async () => { child.kill(); } };
}

// Stands in for hosted Runtime running a pricing prompt that now gives 10% off.
function hostedPricing() {
  let reply;
  return {
    async write(frame) {
      const { id, call } = JSON.parse(frame);
      const total = call.input.lines.reduce((sum, line) => sum + line.price * line.qty, 0);
      reply = JSON.stringify({ id, result: Math.round(total * 90) / 100 }) + '\n';
    },
    read: async () => reply,
    close: async () => {},
  };
}

async function show(label, { pricingChanged = false, prompt, op, input }) {
  const swap = { 'src/db.js': ['query'], ...(pricingChanged ? { 'src/pricing.js': ['quote'] } : {}) };
  const setup = {
    swap, stock: { tea: 3 },
    modules: { [CHECKOUT]: { file: 'src/checkout.js', params: ['cart'] }, [INVENTORY]: { file: 'src/inventory.js', params: ['sku', 'qty'] } },
    prompts: { 'src/pricing.js': { prompt: PRICING, params: ['lines'] } },
  };
  const pool = createDoorPool({
    doors: [{ name: 'javascript', type: 'local' }, { name: 'hosted', type: 'hosted' }],
    routes: [
      { prompt: CHECKOUT, op: 'checkout', door: 'javascript', invokes: [{ prompt: PRICING, op: 'quote' }], errors: ['OUT_OF_STOCK'] },
      { prompt: INVENTORY, op: 'reserve', door: 'javascript', errors: ['OUT_OF_STOCK'] },
      { prompt: PRICING, op: 'quote', door: 'hosted' },
    ],
  }, { openDoor: async door => (door.name === 'javascript' ? worker(setup) : hostedPricing()) });
  console.log(label, '->', JSON.stringify(await pool.run({ prompt, op, input })));
  await pool.close();
}

const cart = qty => ({ cart: { lines: [{ sku: 'tea', qty, price: 7 }] } });
await show('checkout.js as it is', { prompt: CHECKOUT, op: 'checkout', input: cart(2) });
await show('checkout.js as it is, pricing prompt changed', { pricingChanged: true, prompt: CHECKOUT, op: 'checkout', input: cart(2) });
await show('inventory.js called directly', { prompt: INVENTORY, op: 'reserve', input: { sku: 'tea', qty: 2 } });
await show('not enough stock', { prompt: CHECKOUT, op: 'checkout', input: cart(9) });
