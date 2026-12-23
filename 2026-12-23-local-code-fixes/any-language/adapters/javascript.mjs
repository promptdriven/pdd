// Runs existing JavaScript behind pdd.door.v2. It knows nothing about the shop.
// Usage: node javascript.mjs plan.json
import { createHash } from 'node:crypto';
import { readFileSync, readSync, writeSync } from 'node:fs';
import { registerHooks } from 'node:module';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const plan = JSON.parse(readFileSync(process.argv[2], 'utf8'));
const url = file => pathToFileURL(join(plan.root, file)).href;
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

// What the stand-in modules call. It waits for the answer, so ordinary callers need no change.
globalThis.pddAsk = (kind, payload) => {
  send({ id, [kind]: payload });
  const answer = receive();
  if (answer.error) throw new Error(answer.error.code);
  return answer[kind === 'invoke' ? 'invoke_result' : 'reply'];
};
globalThis.pddSql = (sql, params) => globalThis.pddAsk('port', { op: 'sql.execute',
  args: { statement: 'sql-' + createHash('sha256').update(sql).digest('hex').slice(0, 16), params } });

const standIns = new Map([[url(plan.database.file), `export const ${plan.database.function} = (sql, params = []) => pddSql(sql, params);`]]);
for (const prompt of plan.prompts) {
  const { file, operations } = plan.modules[prompt];
  standIns.set(url(file), Object.entries(operations).map(([op, names]) =>
    `export const ${op} = (${names.join(', ')}) => pddAsk('invoke', { prompt: ${JSON.stringify(prompt)}, op: '${op}', input: { ${names.join(', ')} } });`).join('\n'));
}
registerHooks({ load: (target, context, next) => standIns.has(target)
  ? { format: 'module', source: standIns.get(target), shortCircuit: true } : next(target, context) });

for (let frame; (frame = receive());) {
  id = frame.id;
  const { prompt, op, input } = frame.call;
  let reply;
  try {
    const { file, operations } = plan.modules[prompt];
    const module = await import(url(file));
    reply = { result: await module[op](...operations[op].map(name => input[name])) ?? null };
  } catch (error) {
    reply = { error: { code: plan.errors.includes(error.message) ? error.message : 'code-error' } };
    if (reply.error.code === 'code-error') console.error(error);
  }
  send({ id, ...reply });
}
