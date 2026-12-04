// Prompt: prompts/cli/door-starters.prompt.md

import { createInterface } from 'node:readline';
import { isDeepStrictEqual } from 'node:util';

function parse(line) {
  return JSON.parse(line, (_, value, context) => {
    if (typeof value === 'number' && !Number.isSafeInteger(value)
        && /^-?\d+$/.test(context.source)) {
      return BigInt(context.source);
    }
    return value;
  });
}

async function send(message) {
  const line = JSON.stringify(message, (_, value) =>
    typeof value === 'bigint' ? JSON.rawJSON(value.toString()) : value);
  await new Promise((resolve, reject) => {
    process.stdout.write(line + '\n', error => error ? reject(error) : resolve());
  });
}

export function savedReply(simulation, calls, name, args = {}) {
  calls.push(name);
  const binding = Object.hasOwn(simulation, name) && simulation[name];
  if (binding?.action !== 'fixture.lookup') {
    throw new Error(`Missing or unsupported saved-reply binding for ${name}`);
  }
  const index = calls.filter(call => call === name).length;
  for (const item of binding.cases) {
    if ((!Object.hasOwn(item, 'call_index') || item.call_index === index)
        && (!Object.hasOwn(item, 'args') || isDeepStrictEqual(item.args, args))) {
      return item.result;
    }
  }
  throw new Error(`No saved reply for ${name} call ${index}`);
}

export async function serve(dispatch, names) {
  await send({ v: 'pdd.door.v1', hello: { calls: [...names] } });
  const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
  for await (const line of lines) {
    const { id, entry_path, operation, input, world, simulation } = parse(line);
    const reply = await dispatch(entry_path, operation, input, world, simulation);
    await send({ ...reply, id });
  }
}
