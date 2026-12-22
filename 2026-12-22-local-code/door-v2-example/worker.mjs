// The JavaScript side of pdd.door.v2: one long-lived process, one JSON line per message.
//   in   { id, call: { prompt, op, input } }        out  { id, result } or { id, error: { code } }
//   out  { id, invoke: { prompt, op, input } }      in   { id, invoke_result } or { id, error }
// Your executor and database adapters belong here. This example keeps the stock in memory.
import { spawn } from 'node:child_process';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';

const [root, setupText] = process.argv.slice(2);
const { modules, prompts, swap, stock } = JSON.parse(setupText);
const inner = fileURLToPath(new URL('./inner.cjs', import.meta.url));
const send = message => process.stdout.write(JSON.stringify(message) + '\n');
const waiting = new Map();

function database([sql, params]) {
  if (/^select/i.test(sql)) return params[0] in stock ? [{ stock: stock[params[0]] }] : [];
  stock[params[1]] -= params[0];
  return [];
}

function callPrompt(id, path, op, args) {
  const { prompt, params } = prompts[path];
  const input = Object.fromEntries(params.map((name, index) => [name, args[index]]));
  return new Promise(resolve => { waiting.set(id, resolve); send({ id, invoke: { prompt, op, input } }); });
}

function runCall({ id, call }) {
  const { file, params } = modules[call.prompt];
  const env = { CALL: JSON.stringify({ root, file, op: call.op, args: params.map(name => call.input[name]), swap }) };
  // Project code gets no stdout, so nothing it prints can reach the protocol.
  const child = spawn(process.execPath, ['--permission', `--allow-fs-read=${root}`, `--allow-fs-read=${inner}`, inner],
    { env, stdio: ['ignore', 'ignore', 'inherit', 'pipe', 'pipe'] });
  createInterface({ input: child.stdio[3] }).on('line', async line => {
    const message = JSON.parse(line);
    if (message.ask) {
      const { path, name, params: args } = message.ask;
      const reply = path in prompts ? await callPrompt(id, path, name, args) : { invoke_result: database(args) };
      child.stdio[4].write(JSON.stringify(reply.error ? { error: reply.error.code } : { value: reply.invoke_result }) + '\n');
    } else {
      process.stderr.write(`stock left: ${JSON.stringify(stock)}\n`);
      send('result' in message ? { id, result: message.result } : { id, error: { code: message.error } });
    }
  });
}

createInterface({ input: process.stdin }).on('line', line => {
  const message = JSON.parse(line);
  if (message.call) runCall(message);
  else waiting.get(message.id)?.(message);
});
