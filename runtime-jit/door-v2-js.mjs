// Prompt: prompts/cli/code-space-jit.prompt.md

import { createHash } from 'node:crypto';
import { readFileSync, realpathSync, statSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, resolve, isAbsolute, relative, sep, parse } from 'node:path';
import { pathToFileURL } from 'node:url';
import { once } from 'node:events';

const version = 'pdd.door.v2';
const limit = 256 * 1024;
const MAX_ERROR_MESSAGE_BYTES = 1024;
const MAX_ERROR_DETAILS_BYTES = 32 * 1024;
const MAX_HASHED_FILE_BYTES = 16 * 1024 * 1024;

const POSIX_ERRNO_CODES = new Set([
  'E2BIG', 'EACCES', 'EADDRINUSE', 'EADDRNOTAVAIL', 'EAFNOSUPPORT', 'EAGAIN',
  'EALREADY', 'EBADF', 'EBADMSG', 'EBUSY', 'ECANCELED', 'ECHILD', 'ECONNABORTED',
  'ECONNREFUSED', 'ECONNRESET', 'EDEADLK', 'EDESTADDRREQ', 'EDOM', 'EDQUOT',
  'EEXIST', 'EFAULT', 'EFBIG', 'EHOSTDOWN', 'EHOSTUNREACH', 'EIDRM', 'EILSEQ',
  'EINPROGRESS', 'EINTR', 'EINVAL', 'EIO', 'EISCONN', 'EISDIR', 'ELOOP', 'EMFILE',
  'EMLINK', 'EMSGSIZE', 'EMULTIHOP', 'ENAMETOOLONG', 'ENETDOWN', 'ENETRESET',
  'ENETUNREACH', 'ENFILE', 'ENOBUFS', 'ENODATA', 'ENODEV', 'ENOENT', 'ENOEXEC',
  'ENOLCK', 'ENOLINK', 'ENOMEM', 'ENOMSG', 'ENOPROTOOPT', 'ENOSPC', 'ENOSR',
  'ENOSTR', 'ENOSYS', 'ENOTBLK', 'ENOTCONN', 'ENOTDIR', 'ENOTEMPTY', 'ENOTRECOVERABLE',
  'ENOTSOCK', 'ENOTSUP', 'ENOTTY', 'ENXIO', 'EOPNOTSUPP', 'EOVERFLOW', 'EOWNERDEAD',
  'EPERM', 'EPFNOSUPPORT', 'EPIPE', 'EPROTO', 'EPROTONOSUPPORT', 'EPROTOTYPE',
  'ERANGE', 'EREMOTE', 'EROFS', 'ESHUTDOWN', 'ESOCKTNOSUPPORT', 'ESPIPE', 'ESRCH',
  'ESTALE', 'ETIME', 'ETIMEDOUT', 'ETOOMANYREFS', 'ETXTBSY', 'EUSERS', 'EWOULDBLOCK',
  'EXDEV', 'MODULE_NOT_FOUND',
]);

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

function isSystemOrRuntimeError(error) {
  if (!error || typeof error !== 'object') return true;
  if (error.declared === false) return true;
  if (typeof error.code !== 'string' || !/^[\w.-]{1,128}$/.test(error.code)) return true;
  if (error.declared === true) return false;
  if (typeof error.errno === 'number' || typeof error.syscall === 'string') return true;
  if (
    typeof error.path === 'string'
    || typeof error.dest === 'string'
    || typeof error.address === 'string'
    || typeof error.port === 'number'
  ) {
    return true;
  }
  if (
    error.code.startsWith('ERR_')
    || error.code.startsWith('UV_')
    || error.code.startsWith('EAI_')
    || error.code.startsWith('SQLITE_')
    || POSIX_ERRNO_CODES.has(error.code)
  ) {
    return true;
  }
  if (
    error instanceof TypeError
    || error instanceof SyntaxError
    || error instanceof ReferenceError
    || error instanceof RangeError
    || error instanceof URIError
    || error instanceof EvalError
    || error instanceof AggregateError
  ) {
    return true;
  }
  return false;
}

function truncateUtf8Bytes(text, maxBytes) {
  let out = '';
  let used = 0;
  for (const ch of text) {
    const chBytes = Buffer.byteLength(ch, 'utf8');
    if (used + chBytes > maxBytes) break;
    out += ch;
    used += chBytes;
  }
  return out;
}

function sanitizeErrorDetails(details) {
  if (details === undefined) return undefined;
  try {
    let valid = true;
    const serialized = JSON.stringify(details, (_, value) => {
      if (value === undefined || (typeof value === 'number' && !Number.isFinite(value))) {
        valid = false;
        return null;
      }
      return value;
    });
    if (!valid || typeof serialized !== 'string' || Buffer.byteLength(serialized) > MAX_ERROR_DETAILS_BYTES) {
      return undefined;
    }
    return JSON.parse(serialized);
  } catch {
    return undefined;
  }
}

function sanitizeApplicationError(error) {
  if (isSystemOrRuntimeError(error)) {
    return { code: 'door-application-error' };
  }
  const errPayload = { code: error.code };
  if (typeof error.message === 'string' && error.message.length > 0 && error.message !== error.code) {
    const cleanMsg = truncateUtf8Bytes(error.message.replace(/\0/g, ''), MAX_ERROR_MESSAGE_BYTES);
    if (cleanMsg.length > 0 && cleanMsg !== error.code) {
      errPayload.message = cleanMsg;
    }
  }
  const details = sanitizeErrorDetails(error.details);
  if (details !== undefined) {
    errPayload.details = details;
  }
  return errPayload;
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

function isSafeRelativePath(relPath) {
  if (typeof relPath !== 'string' || relPath.length === 0 || relPath.includes('\0')) {
    return false;
  }
  if (
    isAbsolute(relPath)
    || relPath.startsWith('/')
    || relPath.startsWith('\\')
    || /^[a-zA-Z]:/.test(relPath)
  ) {
    return false;
  }
  const segments = relPath.split(/[\\/]/);
  return !segments.includes('..');
}

function isContainedIn(realRoot, targetPath) {
  const rootPrefix = realRoot.endsWith(sep) ? realRoot : realRoot + sep;
  if (!targetPath.startsWith(rootPrefix)) return false;
  const rel = relative(realRoot, targetPath);
  return rel.length > 0
    && rel !== '.'
    && rel !== '..'
    && !rel.startsWith('..' + sep)
    && !isAbsolute(rel);
}

function isFilesystemOrTempRoot(dirPath) {
  if (parse(dirPath).root === dirPath) return true;
  try {
    const realTmp = realpathSync(tmpdir());
    if (dirPath === realTmp || isContainedIn(dirPath, realTmp)) return true;
  } catch {
    // ignore if tmpdir cannot be resolved
  }
  return false;
}

function deriveRawBaseDir(setup, defaultBaseDir, rawModulePath, explicitBaseDir) {
  if (explicitBaseDir) return explicitBaseDir;
  if (rawModulePath && typeof setup.file === 'string' && isSafeRelativePath(setup.file)) {
    const normModule = resolve(rawModulePath).split(sep).join('/');
    const normRel = setup.file.replace(/\\/g, '/').replace(/^(\.\/)+/, '');
    if (normRel.length > 0 && normModule.endsWith('/' + normRel)) {
      return normModule.slice(0, normModule.length - normRel.length - 1) || '/';
    }
  }
  return defaultBaseDir;
}

function verifySetupPathsAndHashes(setup, defaultBaseDir, rawModulePath, canonicalModulePath, explicitBaseDir) {
  if (setup.file !== undefined) {
    requireFrame(typeof setup.file === 'string' && setup.file.length > 0 && !setup.file.includes('\0'));
  }
  let hashEntries = null;
  if (setup.file_hashes !== undefined) {
    requireFrame(setup.file_hashes && typeof setup.file_hashes === 'object' && !Array.isArray(setup.file_hashes));
    hashEntries = Object.entries(setup.file_hashes);
    for (const [relPath, expected] of hashEntries) {
      requireFrame(typeof relPath === 'string' && relPath.length > 0 && !relPath.includes('\0'));
      requireFrame(typeof expected === 'string' && /^[0-9a-fA-F]{64}$/.test(expected));
    }
  }

  if (setup.file !== undefined && !isSafeRelativePath(setup.file)) {
    return false;
  }

  const rawRoot = deriveRawBaseDir(setup, defaultBaseDir, rawModulePath, explicitBaseDir);
  let realRoot;
  try {
    realRoot = realpathSync(resolve(rawRoot));
  } catch {
    return false;
  }

  // Never allow setup.file to widen the containment root to filesystem root, system tmpdir (or its ancestors),
  // or above process.cwd() when the target module resides inside process.cwd().
  if (!explicitBaseDir) {
    if (isFilesystemOrTempRoot(realRoot)) return false;
    try {
      const realCwd = realpathSync(process.cwd());
      if (canonicalModulePath && isContainedIn(realCwd, canonicalModulePath)) {
        if (realRoot !== realCwd && !isContainedIn(realCwd, realRoot)) {
          return false;
        }
      }
    } catch {
      // ignore if cwd cannot be resolved
    }
  }

  if (canonicalModulePath) {
    if (!isContainedIn(realRoot, canonicalModulePath)) {
      return false;
    }
    try {
      const st = statSync(canonicalModulePath);
      if (!st.isFile() || st.size > MAX_HASHED_FILE_BYTES) return false;
    } catch {
      return false;
    }
    if (setup.file !== undefined) {
      const lexicalFile = resolve(realRoot, setup.file);
      if (!isContainedIn(realRoot, lexicalFile)) return false;
      let realSetupFile;
      try {
        realSetupFile = realpathSync(lexicalFile);
      } catch {
        return false;
      }
      if (!isContainedIn(realRoot, realSetupFile) || realSetupFile !== canonicalModulePath) {
        return false;
      }
    }
  }

  if (hashEntries !== null) {
    const verifiedCanonical = new Set();
    for (const [relPath, expected] of hashEntries) {
      if (!isSafeRelativePath(relPath)) return false;
      const lexical = resolve(realRoot, relPath);
      if (!isContainedIn(realRoot, lexical)) return false;
      let realTarget;
      try {
        realTarget = realpathSync(lexical);
        const st = statSync(realTarget);
        if (!st.isFile() || st.size > MAX_HASHED_FILE_BYTES) return false;
      } catch {
        return false;
      }
      if (!isContainedIn(realRoot, realTarget)) return false;
      let bytes;
      try {
        bytes = readFileSync(realTarget);
      } catch {
        return false;
      }
      const actual = createHash('sha256').update(bytes).digest('hex');
      if (actual.toLowerCase() !== expected.toLowerCase()) return false;
      verifiedCanonical.add(realTarget);
    }
    if (hashEntries.length > 0 && canonicalModulePath && !verifiedCanonical.has(canonicalModulePath)) {
      return false;
    }
  }

  return true;
}

function parseEnvelopeFrame(line) {
  let envelopeIdRaw;
  let rootObj;
  const parsed = JSON.parse(line, function (key, value, context) {
    requireFrame(!['__proto__', 'prototype', 'constructor'].includes(key));
    if (key === '') {
      rootObj = value;
    }
    if (key === 'id' && typeof value === 'number') {
      // Defer checking canonical source until we know whether this is the top-level envelope `id`.
      if (this && typeof this === 'object' && !Array.isArray(this)) {
        if (envelopeIdRaw === undefined) {
          envelopeIdRaw = new WeakMap();
        }
        envelopeIdRaw.set(this, context?.source);
      }
    }
    return value;
  });
  if (parsed && typeof parsed === 'object' && !Array.isArray(parsed) && Object.hasOwn(parsed, 'id')) {
    if (typeof parsed.id === 'number') {
      const src = envelopeIdRaw?.get(rootObj);
      requireFrame(src === String(parsed.id));
    }
  }
  return parsed;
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
      yield parseEnvelopeFrame(line);
    }
    requireFrame(pending.length < limit);
  }
  requireFrame(!pending.length);
}

/** Named operations take (input, ports). A dispatch export receives (prompt, op, input, ports). */
export async function serveDoor(moduleOrLoader, input, write, options = {}) {
  const rawModulePath = options.rawModulePath ? resolve(options.rawModulePath)
    : (options.modulePath ? resolve(options.modulePath) : undefined);
  let canonicalModulePath = options.canonicalModulePath;
  if (!canonicalModulePath && rawModulePath) {
    canonicalModulePath = realpathSync(rawModulePath);
  }
  const explicitBaseDir = options.baseDir ? resolve(options.baseDir) : undefined;
  const defaultBaseDir = explicitBaseDir ?? (rawModulePath ? dirname(rawModulePath) : process.cwd());
  const stream = frames(input);
  let previous = 0;
  let seenCall = false;
  let seenSetup = false;
  let activeSetup = null;
  let loadedModule = typeof moduleOrLoader === 'function' ? null : moduleOrLoader;

  async function ensureModule() {
    if (!loadedModule) {
      loadedModule = await moduleOrLoader(canonicalModulePath);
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
      if (!verifySetupPathsAndHashes(setup, defaultBaseDir, rawModulePath, canonicalModulePath, explicitBaseDir)) {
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
      reply = { error: sanitizeApplicationError(error) };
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
    const rawModulePath = resolve(process.argv[2]);
    const canonicalModulePath = realpathSync(rawModulePath);
    await serveDoor(
      targetPath => import(pathToFileURL(targetPath).href),
      process.stdin,
      async line => {
        if (!wire(line)) await once(process.stdout, 'drain');
      },
      { rawModulePath, canonicalModulePath },
    );
  } catch {
    process.stderr.write('door-invalid-frame\n');
    process.exitCode = 1;
    process.stdin.destroy();
  }
}
