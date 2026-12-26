// Prompt: prompts/cli/code-space-jit.prompt.md

import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname, resolve, isAbsolute, relative, sep } from 'node:path';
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

function isSafeErrorObject(err) {
  if (!err || typeof err !== 'object' || Array.isArray(err)) return false;
  const allowed = new Set(['code', 'declared', 'message', 'details']);
  for (const key of Object.keys(err)) {
    if (!allowed.has(key)) return false;
  }
  if (typeof err.code !== 'string' || !/^[\w.-]{1,128}$/.test(err.code)) return false;
  if (err.declared !== undefined && typeof err.declared !== 'boolean') return false;
  if (err.message !== undefined && typeof err.message !== 'string') return false;
  return true;
}

function installFixedClock(isoString) {
  const fixedMs = Date.parse(isoString);
  requireFrame(Number.isFinite(fixedMs));
  const RealDate = globalThis.Date;
  function FixedDate(...args) {
    if (!new.target) return new RealDate(fixedMs).toString();
    return args.length === 0 ? new RealDate(fixedMs) : new RealDate(...args);
  }
  FixedDate.prototype = RealDate.prototype;
  Object.setPrototypeOf(FixedDate, RealDate);
  FixedDate.now = () => fixedMs;
  FixedDate.parse = RealDate.parse.bind(RealDate);
  FixedDate.UTC = RealDate.UTC.bind(RealDate);
  globalThis.Date = FixedDate;
}

function verifyFileHashes(fileHashes, baseDir) {
  if (!fileHashes || typeof fileHashes !== 'object' || Array.isArray(fileHashes)) {
    requireFrame(fileHashes === undefined);
    return true;
  }
  const root = resolve(baseDir);
  for (const [relPath, expected] of Object.entries(fileHashes)) {
    requireFrame(typeof relPath === 'string' && relPath.length > 0 && !relPath.includes('\0'));
    requireFrame(typeof expected === 'string' && /^[0-9a-fA-F]{64}$/.test(expected));
    const target = isAbsolute(relPath) ? resolve(relPath) : resolve(root, relPath);
    if (!isAbsolute(relPath)) {
      const rel = relative(root, target);
      if (rel.startsWith('..') || isAbsolute(rel)) return false;
    }
    let bytes;
    try {
      bytes = readFileSync(target);
    } catch {
      return false;
    }
    const actual = createHash('sha256').update(bytes).digest('hex');
    if (actual.toLowerCase() !== expected.toLowerCase()) return false;
  }
  return true;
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

function deriveBaseDir(setup, defaultBaseDir, modulePath) {
  if (modulePath && typeof setup.file === 'string' && setup.file.length > 0 && !isAbsolute(setup.file)) {
    const normModule = resolve(modulePath).split(sep).join('/');
    const normRel = setup.file.replace(/\\/g, '/').replace(/^\.\//, '');
    if (normModule.endsWith('/' + normRel)) {
      return normModule.slice(0, normModule.length - normRel.length - 1) || '/';
    }
  }
  return defaultBaseDir;
}

/** Named operations take (input, ports). A dispatch export receives (prompt, op, input, ports). */
export async function serveDoor(moduleOrLoader, input, write, options = {}) {
  const defaultBaseDir = options.baseDir ?? (options.modulePath ? dirname(resolve(options.modulePath)) : process.cwd());
  const stream = frames(input);
  let previous = 0;
  let seenCall = false;
  let seenSetup = false;
  let activeSetup = null;
  let loadedModule = typeof moduleOrLoader === 'function' ? null : moduleOrLoader;

  async function ensureModule() {
    if (!loadedModule) {
      loadedModule = await moduleOrLoader();
    }
    return loadedModule;
  }

  async function send(frame) {
    const line = JSON.stringify(frame, (_, value) => {
      requireFrame(value !== undefined && (typeof value !== 'number' || Number.isFinite(value)));
      return value;
    }) + '\n';
    requireFrame(Buffer.byteLength(line) <= limit);
    await write(line);
  }

  for await (const frame of stream) {
    if (shape(frame, 'v', 'setup')) {
      requireFrame(frame.v === version && !seenSetup && !seenCall);
      const setup = frame.setup;
      requireFrame(setup && typeof setup === 'object' && !Array.isArray(setup));
      seenSetup = true;
      const hashBase = deriveBaseDir(setup, defaultBaseDir, options.modulePath);
      if (setup.file_hashes !== undefined && !verifyFileHashes(setup.file_hashes, hashBase)) {
        await send({ v: version, error: { code: 'door-hash-mismatch' } });
        return;
      }
      if (setup.fixed_time !== undefined && setup.fixed_time !== null) {
        requireFrame(typeof setup.fixed_time === 'string');
        installFixedClock(setup.fixed_time);
      }
      activeSetup = setup;
      await ensureModule();
      await send({ v: version, setup_ok: true });
      continue;
    }

    requireFrame(shape(frame, 'v', 'id', 'call') && frame.v === version);
    seenCall = true;
    const module = await ensureModule();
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
        if (shape(value, 'id', 'error') && isSafeErrorObject(value.error)) {
          const err = new Error(value.error.message ?? value.error.code);
          err.code = value.error.code;
          err.declared = Boolean(value.error.declared);
          if (value.error.details !== undefined) err.details = value.error.details;
          throw err;
        }
        requireFrame(shape(value, 'id', key));
        return value[key];
      });
      tail = work.catch(error => { broken ||= error instanceof ProtocolError || error instanceof SyntaxError; });
      return work;
    }
    const ports = {
      setup: activeSetup,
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
      if (typeof error?.code === 'string' && /^[\w.-]{1,128}$/.test(error.code)) {
        const errPayload = { code: error.code };
        if (typeof error.message === 'string' && error.message.length > 0 && error.message !== error.code) {
          errPayload.message = error.message.slice(0, 1024);
        }
        if (error.details !== undefined) {
          errPayload.details = error.details;
        }
        reply = { error: errPayload };
      } else {
        reply = { error: { code: 'door-application-error' } };
      }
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
    const modulePath = resolve(process.argv[2]);
    await serveDoor(
      () => import(pathToFileURL(modulePath).href),
      process.stdin,
      async line => {
        if (!wire(line)) await once(process.stdout, 'drain');
      },
      { modulePath },
    );
  } catch {
    process.stderr.write('door-invalid-frame\n');
    process.exitCode = 1;
    process.stdin.destroy();
  }
}
