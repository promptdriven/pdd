// The files, saved plans and database of the #4256 review, for the tests that run them.
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';

const stub = name => `export async function ${name}(sql, params) { throw new Error('no database'); }\n`;
const FILES = {
  'package.json': '{ "name": "review", "type": "module" }\n',
  'src/db.js': ['query', 'all', 'get', 'run'].map(stub).join('') + 'export async function transaction(work) { throw new Error(\'no database\'); }\nexport const PAGE = 1;\n',
  'src/args.ts': `export function total(price: number, qty: number = 1): number { return price * qty; }
export function label(amount: number, currency?: string): string { return currency === undefined ? amount.toFixed(2) : amount.toFixed(2) + ' ' + currency; }
export function middle(a: number, b?: number, c = 3): number[] { return [a, b ?? -1, c]; }
export function scaled(this: void, a: number, b: number): number { return a * 10 + b; }
`,
  'src/stock.js': `import { all, get, query, run, transaction } from './db.js';
export async function place(sku) {
  try {
    await run('BEGIN');
    await run('update items set stock = stock - 1 where sku = ?', [sku]);
    await run('COMMIT');
    return 'placed';
  } catch (error) { await run('ROLLBACK'); throw error; }
}
export function reserve(sku, qty) {
  const row = get('select stock from items where sku = ?', [sku]);
  if (!row || row.stock < qty) throw new Error('OUT_OF_STOCK');
  run('update items set stock = stock - ? where sku = ?', [qty, sku]);
}
export async function stock(sku) {
  const row = get('select stock from items where sku = ?', [sku]);
  await query('select 1', []);
  return row.stock ?? 'unknown';
}
export async function low(sku, max) { return (await all('select sku from items where sku = ? and stock < ?', sku, max)).length; }
export async function add(sku) {
  const row = await get('insert into items values (?, 0) returning sku, stock', [sku]);
  return row.stock === 0 ? 'added' : 'not added';
}
export async function count() { return (await all('/* report */ select sku from items', [])).length ?? 0; }
export async function clear() {
  await query('with old as (select sku from items where stock < 5) delete from items where sku in (select sku from old)', []);
  return (await query('select sku from items', [])).length;
}
export async function names() {
  const rows = await query("with x as (select replace(sku, 'e', 'E') as sku from items) select sku from x order by sku", []);
  return rows.map(row => row.sku);
}
export async function move() { return transaction(async () => 1); }
`,
  'src/page.js': "import { all, PAGE } from './db.js';\nexport async function page() { return (await all('select sku from items order by sku', [])).slice(0, PAGE).map(row => row.sku); }\n",
  'src/net.js': `export async function rate() { try { return await (await fetch('http://127.0.0.1:9/')).json(); } catch { return { rate: 1 }; } }
export async function pay() { try { await fetch('http://127.0.0.1:9/'); } catch { throw new Error('PAYMENT_FAILED'); } return 'paid'; }
`,
  'src/lookup.js': `import { Resolver } from 'node:dns';
import { query } from './db.js';
export async function lookup(port) {
  await query('select 1', []);
  const resolver = new Resolver();
  resolver.setServers(['127.0.0.1:' + port]);
  return new Promise(done => resolver.resolveMx('customer.example', () => done('asked')));
}
`,
  'src/audit.js': "import { DatabaseSync } from 'node:sqlite';\nimport { query } from './db.js';\nconst log = new DatabaseSync('data/audit.db');\nexport async function audit(line) { await query('select 1', []); log.prepare('insert into log values (?)').run(line); return 'ok'; }\n",
  'src/big.js': "export function big(size) { return 'x'.repeat(size); }\n",
  'src/forms.js': 'const cache = work => work;\nfunction later(n) { return n * 2; }\nexport { later };\nexport const wrapped = cache(async n => n * 2);\nexport function rest(...n) { return n.length; }\nexport class Quote { constructor(n) { this.n = n; } }\nexport const TAX = 2;\nexport function plain(n) { return n * TAX; }\n',
  'src/barrel.js': "export * from './big.js';\n",
  'src/root.js': `import { label, middle, scaled, total } from './args.ts';
import { add, clear, count, low, move, names, place, reserve, stock } from './stock.js';
import { page } from './page.js';
import { pay, rate } from './net.js';
import { lookup } from './lookup.js';
import { audit } from './audit.js';
import { big } from './big.js';
import { later, plain, Quote, rest, TAX, wrapped } from './forms.js';
import { big as again } from './barrel.js';
export function root() { return [label, middle, scaled, total, add, clear, count, low, move, names, place, reserve, stock, page, lookup, pay, rate, audit, big, later, plain, Quote, rest, TAX, wrapped, again]; }
`,
  // Two batches: checkout waits for pricing, which reads a file the plan did not declare.
  'src/pricing.js': "import { readFileSync } from 'node:fs';\nexport function quote(n) { return n * JSON.parse(readFileSync('rates.json', 'utf8')).rate; }\n",
  'src/checkout.js': "import { quote } from './pricing.js';\nexport function checkout(n) { return quote(n); }\n",
  'rates.json': '{ "rate": 2 }\n',
  // dashboard becomes a prompt, report stays code, and tax is already a prompt.
  'src/tax.js': 'export function tax(n) { return n / 10; }\n',
  'src/report.js': "import { tax } from './tax.js';\nexport function report(n) { return n + tax(n); }\n",
  'src/dashboard.js': "import { report } from './report.js';\nexport function dashboard(n) { return report(n); }\n",
};
// Real planner output for these files, saved so that the tests need no Rust build.
const SAVED = new URL('../fixtures/review-4256-plans.json', import.meta.url);
export const PLANS = JSON.parse(readFileSync(SAVED, 'utf8'));

export function repo(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-review-4256-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const [path, text] of Object.entries(FILES)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  return root;
}
export const items = (rows, grants = ['read', 'write']) => ({ db: { kind: 'simulation', adapter: 'src/db.js', grants, seed: { tables: { items: { columns: ['sku', 'stock'], rows } } } } });
