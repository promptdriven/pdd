// Prompt: prompts/cli/code-space-jit.prompt.md

import { pathToFileURL } from 'node:url';
import { once } from 'node:events';

const version = 'pdd.door.v2';
const limit = 256 * 1024;
class ProtocolError extends Error {}
function requireFrame(condition) {
  if (!condition) throw new ProtocolError('door-invalid-frame');
}
function shape(value, ...keys) {
  return value && typeof value === 'object' && !Array.isArray(value)
    && Object.keys(value).length === keys.length && keys.every(k => Object.hasOwn(value, k));
}

async function* frames(input) {
  let pending = Buffer.alloc(0);
  const decoder = new TextDecoder('utf-8', { fatal: true });
  for await (const chunk of input) {
    pending = Buffer.concat([pending, chunk]);
    let end;
    while ((end = pending.indexOf(10)) !== -1) {
      requireFrame(end < limit);
      const line = decoder.decode(pending.subarray(0, end));
      pending = pending.subarray(end + 1);
      yield JSON.parse(line, (key, value, context) => {
        requireFrame(!['__proto__', 'prototype', 'constructor'].includes(key));
        if (key === 'id' && typeof value === 'number') requireFrame(context.source === String(value));
        return value;
      });
    }
    requireFrame(pending.length < limit);
  }
  requireFrame(!pending.length);
}

/** Named operations take (input, ports). A dispatch export receives (prompt, op, input, ports). */
export async function serveDoor(module, input, write) {
  const stream = frames(input);
  let previous = 0;
  async function send(frame) {
    const line = JSON.stringify(frame, (_, value) => {
      requireFrame(value !== undefined && (typeof value !== 'number' || Number.isFinite(value)));
      return value;
    }) + '\n';
    requireFrame(Buffer.byteLength(line) <= limit);
    await write(line);
  }
  for await (const frame of stream) {
    requireFrame(shape(frame, 'v', 'id', 'call') && frame.v === version);
    const { id, call } = frame;
    requireFrame(Number.isSafeInteger(id) && id > previous);
    previous = id;
    requireFrame(shape(call, 'op', 'input') || (shape(call, 'prompt', 'op', 'input')
      && typeof call.prompt === 'string' && call.prompt.length > 0 && call.prompt.length <= 512));
    requireFrame(typeof call.op === 'string' && call.op.length > 0 && call.op.length <= 128);
    let active = true;
    let tail = Promise.resolve();
    let broken = false;
    function exchange(kind, payload) {
      requireFrame(active);
      const work = tail.then(async () => {
        requireFrame(!broken);
        await send({ id, [kind]: payload });
        const { value } = await stream.next();
        const key = kind === 'invoke' ? 'invoke_result' : 'reply';
        requireFrame(value?.id === id);
        if (shape(value, 'id', 'error') && shape(value.error, 'code') && typeof value.error.code === 'string') {
          throw Object.assign(new Error(value.error.code), { code: value.error.code });
        }
        requireFrame(shape(value, 'id', key));
        return value[key];
      });
      tail = work.catch(error => { broken ||= error instanceof ProtocolError || error instanceof SyntaxError; });
      return work;
    }
    const ports = {
      call: (op, args) => exchange('port', { op, args }),
      invoke: (prompt, op, input) => exchange('invoke', { prompt, op, input }),
    };
    let reply;
    try {
      const handler = Object.hasOwn(module, call.op) ? module[call.op] : module.execute;
      const result = typeof module.dispatch === 'function'
        ? await module.dispatch(call.prompt, call.op, call.input, ports)
        : await handler(call.input, ports);
      reply = { result };
    } catch (error) {
      if (error instanceof ProtocolError) throw error;
      const code = typeof error?.code === 'string' && /^[\w.-]{1,128}$/.test(error.code)
        ? error.code : 'door-application-error';
      reply = { error: { code } };
    } finally {
      active = false;
      await tail;
    }
    requireFrame(!broken);
    await send({ id, ...reply });
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const wire = process.stdout.write.bind(process.stdout);
  process.stdout.write = process.stderr.write.bind(process.stderr);
  try {
    const module = await import(pathToFileURL(process.argv[2]).href);
    await serveDoor(module, process.stdin, async line => {
      if (!wire(line)) await once(process.stdout, 'drain');
    });
  } catch {
    process.stderr.write('door-invalid-frame\n');
    process.exitCode = 1;
    process.stdin.destroy();
  }
}
