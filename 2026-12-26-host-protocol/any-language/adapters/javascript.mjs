// Runs existing JavaScript behind pdd.door.v2. It knows nothing about the shop.
// Usage: node javascript.mjs PROJECT. Everything else comes from the setup frame.
import { readSync, writeSync } from 'node:fs';
import { createRequire, registerHooks } from 'node:module';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const root = process.argv[2];
const url = file => pathToFileURL(join(root, file)).href;
const require = createRequire(import.meta.url);
process.stdout.write = process.stderr.write.bind(process.stderr); // printing must not break the messages

let id;
let pending = Buffer.alloc(0);
const send = frame => writeSync(1, JSON.stringify(frame) + '\n');
function receive() {
  const chunk = Buffer.alloc(65536);
  while (!pending.includes(10)) {
    const size = readSync(0, chunk);
    if (!size) return null;
    pending = Buffer.concat([pending, chunk.subarray(0, size)]);
  }
  const end = pending.indexOf(10);
  const line = pending.subarray(0, end).toString('utf8');
  pending = pending.subarray(end + 1);
  return JSON.parse(line);
}

const { modules } = receive().setup;

// The setup names each expected error's class, as `src/errors.js#OutOfStock`. It is used in both directions.
const typeOf = name => { const [file, type] = name.split('#'); return require(join(root, file))[type]; };
const raise = (prompt, { code, message }) => {
  const name = modules[prompt]?.errors?.[code];
  return name ? new (typeOf(name))(message ?? code) : Object.assign(new Error(message ?? code), { code });
};
const codeOf = (prompt, error) => Object.entries(modules[prompt].errors ?? {}).find(([, name]) => error instanceof typeOf(name))?.[0]
  ?? [error?.code, error?.message].find(code => /^[A-Z][A-Z0-9_]*$/.test(code ?? ''));
function failure(prompt, error) {
  const code = codeOf(prompt, error);
  if (!code) console.error(error);
  return { error: { code: code ?? 'code-error', ...(code && error.message !== code && { message: error.message }) } };
}
const args = ({ prompt, op, input }) => modules[prompt].operations[op].map(name => input[name]);

/** A call that arrives while this program waits for a prompt. */
function nested({ id: mine, call }) {
  id = mine;
  let reply;
  try {
    const result = require(join(root, modules[call.prompt].file))[call.op](...args(call));
    if (typeof result?.then === 'function') throw new Error('this trial cannot wait for an async function here');
    reply = { result: result ?? null };
  } catch (error) {
    reply = failure(call.prompt, error);
  }
  send({ id: mine, ...reply });
}
// What the swapped modules call. It waits for the answer, so ordinary callers need no change.
function ask(kind, payload) {
  const mine = id;
  send({ id: mine, [kind]: payload });
  let answer;
  while ((answer = receive()).call) nested(answer);
  id = mine;
  if (answer.error) throw raise(payload.prompt, answer.error);
  return answer[kind === 'invoke' ? 'invoke_result' : 'reply'];
}
globalThis.pddAsk = (prompt, op, input) => ask('invoke', { prompt, op, input });
globalThis.pddSql = (resource, sql, params = []) => {
  const { columns, rows } = ask('port', { op: 'sql.local_query', args: { resource, sql, params } });
  return rows.map(row => Object.fromEntries(columns.map((name, i) => [name, row[i]])));
};

const swapped = new Map(Object.entries(modules).filter(([, m]) => m.swap).map(([prompt, { file, operations, swap }]) =>
  [url(file), Object.entries(operations).map(([op, names]) => `export const ${op} = (${names.join(', ')}) => ` + (swap.kind === 'database'
    ? `pddSql(${JSON.stringify(swap.resource)}, ${names.join(', ')});`
    : `pddAsk(${JSON.stringify(prompt)}, '${op}', { ${names.join(', ')} });`)).join('\n')]));
registerHooks({ load: (target, context, next) => swapped.has(target)
  ? { format: 'module', source: swapped.get(target), shortCircuit: true } : next(target, context) });
send({ v: 'pdd.door.v2', setup_ok: true });

for (let frame; (frame = receive());) {
  const { call } = frame;
  id = frame.id;
  let reply;
  try {
    const module = await import(url(modules[call.prompt].file));
    reply = { result: await module[call.op](...args(call)) ?? null };
  } catch (error) {
    reply = failure(call.prompt, error);
  }
  send({ id: frame.id, ...reply });
}
