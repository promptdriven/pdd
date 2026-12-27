// Prompt: prompts/cli/code-space-jit.prompt.md

import { createHash } from 'node:crypto';
import { readFileSync, realpathSync, statSync } from 'node:fs';
import * as nodeModule from 'node:module';
import { tmpdir } from 'node:os';
import { dirname, resolve, isAbsolute, relative, sep, parse } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { once } from 'node:events';

const version = 'pdd.door.v2';
const limit = 256 * 1024;
const MAX_ERROR_MESSAGE_BYTES = 1024;
const MAX_ERROR_DETAILS_BYTES = 32 * 1024;
const MAX_HASHED_FILE_BYTES = 16 * 1024 * 1024;
const MAX_JSON_DEPTH = 64;
const MAX_DECLARED_ERRORS = 256;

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

function isValidErrorCode(code) {
  return typeof code === 'string' && /^[\w.-]{1,128}$/.test(code);
}

function isSafeErrorObject(err) {
  if (!err || typeof err !== 'object' || Array.isArray(err)) return false;
  const allowed = new Set(['code', 'declared', 'message', 'details']);
  for (const key of Object.keys(err)) {
    if (!allowed.has(key)) return false;
  }
  if (!isValidErrorCode(err.code)) return false;
  if (err.declared !== undefined && typeof err.declared !== 'boolean') return false;
  if (err.message !== undefined && typeof err.message !== 'string') return false;
  return true;
}

function isSystemOrRuntimeError(error) {
  if (!error || typeof error !== 'object') return true;
  if (error.declared === false) return true;
  if (!isValidErrorCode(error.code)) return true;
  if (error.code.startsWith('door-')) return true;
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

function boundedJsonStringify(root, maxBytes, { allowUndefinedObjectProp = false } = {}) {
  const parts = [];
  let bytes = 0;
  const active = new Set();

  function append(chunk) {
    const chunkBytes = Buffer.byteLength(chunk, 'utf8');
    if (bytes + chunkBytes > maxBytes) return false;
    bytes += chunkBytes;
    parts.push(chunk);
    return true;
  }

  function encodeString(str) {
    // Reject obviously oversized strings before escaping.
    if (str.length > maxBytes) return false;
    return append(JSON.stringify(str));
  }

  function walk(val, depth) {
    if (depth > MAX_JSON_DEPTH) return false;
    if (val === null) return append('null');
    const t = typeof val;
    if (t === 'boolean') return append(val ? 'true' : 'false');
    if (t === 'number') {
      if (!Number.isFinite(val)) return false;
      return append(String(val));
    }
    if (t === 'string') return encodeString(val);
    if (t !== 'object') return false;

    if (active.has(val)) return false;
    if (typeof val.toJSON === 'function') {
      let converted;
      try {
        converted = val.toJSON();
      } catch {
        return false;
      }
      if (converted !== val) {
        active.add(val);
        const ok = walk(converted, depth + 1);
        active.delete(val);
        return ok;
      }
    }

    active.add(val);
    try {
      if (Array.isArray(val)) {
        if (!append('[')) return false;
        for (let i = 0; i < val.length; i += 1) {
          if (i > 0 && !append(',')) return false;
          if (!walk(val[i], depth + 1)) return false;
        }
        return append(']');
      }
      if (!append('{')) return false;
      const keys = Object.keys(val);
      let first = true;
      for (let i = 0; i < keys.length; i += 1) {
        const key = keys[i];
        const propVal = val[key];
        if (propVal === undefined) {
          if (allowUndefinedObjectProp) continue;
          return false;
        }
        if (!first && !append(',')) return false;
        first = false;
        if (!encodeString(key) || !append(':') || !walk(propVal, depth + 1)) return false;
      }
      return append('}');
    } finally {
      active.delete(val);
    }
  }

  if (!walk(root, 0)) return null;
  return parts.join('');
}

function sanitizeErrorDetails(details) {
  if (details === undefined) return undefined;
  const serialized = boundedJsonStringify(details, MAX_ERROR_DETAILS_BYTES, {
    allowUndefinedObjectProp: true,
  });
  if (serialized === null) return undefined;
  try {
    return JSON.parse(serialized);
  } catch {
    return undefined;
  }
}

// Positive disclosure contract: only serialize code/message/details for explicitly declared
// application errors (either error.declared === true or error.code listed in setup.declared_errors).
// All other exceptions fail closed to { code: "door-application-error" } with no diagnostics.
function sanitizeApplicationError(error, declaredErrors) {
  if (!error || typeof error !== 'object') {
    return { code: 'door-application-error' };
  }
  const explicitlyDeclared = error.declared === true
    || (typeof error.code === 'string' && declaredErrors.has(error.code));
  if (!explicitlyDeclared || isSystemOrRuntimeError(error)) {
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
  const fixedNow = () => fixedMs;
  const FixedDate = new Proxy(RealDate, {
    apply() {
      return new RealDate(fixedMs).toString();
    },
    construct(target, args, newTarget) {
      const effectiveTarget = newTarget === FixedDate ? target : newTarget;
      return args.length === 0
        ? Reflect.construct(target, [fixedMs], effectiveTarget)
        : Reflect.construct(target, args, effectiveTarget);
    },
    get(target, prop, receiver) {
      if (prop === 'now') return fixedNow;
      return Reflect.get(target, prop, receiver);
    },
  });
  Object.defineProperty(RealDate.prototype, 'constructor', {
    value: FixedDate,
    writable: true,
    configurable: true,
  });
  globalThis.Date = FixedDate;
  const intlProto = globalThis.Intl?.DateTimeFormat?.prototype;
  if (intlProto) {
    const formatDesc = Object.getOwnPropertyDescriptor(intlProto, 'format');
    if (typeof formatDesc?.get === 'function') {
      const origFormatGet = formatDesc.get;
      Object.defineProperty(intlProto, 'format', {
        configurable: true,
        enumerable: Boolean(formatDesc.enumerable),
        get() {
          const bound = origFormatGet.call(this);
          return function format(date) {
            return arguments.length === 0 || date === undefined ? bound(fixedMs) : bound(date);
          };
        },
      });
    } else if (typeof formatDesc?.value === 'function') {
      const origFormat = formatDesc.value;
      Object.defineProperty(intlProto, 'format', {
        configurable: true,
        enumerable: Boolean(formatDesc.enumerable),
        writable: true,
        value: function format(date) {
          return origFormat.call(this, arguments.length === 0 || date === undefined ? fixedMs : date);
        },
      });
    }
    const partsDesc = Object.getOwnPropertyDescriptor(intlProto, 'formatToParts');
    if (typeof partsDesc?.value === 'function') {
      const origFormatToParts = partsDesc.value;
      Object.defineProperty(intlProto, 'formatToParts', {
        configurable: true,
        enumerable: Boolean(partsDesc.enumerable),
        writable: true,
        value: function formatToParts(date) {
          return origFormatToParts.call(
            this,
            arguments.length === 0 || date === undefined ? fixedMs : date,
          );
        },
      });
    }
  }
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

function validateDeclaredErrors(setup) {
  const declared = new Set();
  if (setup.declared_errors === undefined) return declared;
  requireFrame(Array.isArray(setup.declared_errors) && setup.declared_errors.length <= MAX_DECLARED_ERRORS);
  for (const code of setup.declared_errors) {
    requireFrame(isValidErrorCode(code) && !code.startsWith('door-'));
    declared.add(code);
  }
  return declared;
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
    return { ok: false, pinnedSources: null };
  }

  const rawRoot = deriveRawBaseDir(setup, defaultBaseDir, rawModulePath, explicitBaseDir);
  let realRoot;
  try {
    realRoot = realpathSync(resolve(rawRoot));
  } catch {
    return { ok: false, pinnedSources: null };
  }

  // Never allow setup.file to widen the containment root to filesystem root, system tmpdir (or its ancestors),
  // or above process.cwd() when the target module resides inside process.cwd().
  if (!explicitBaseDir) {
    if (isFilesystemOrTempRoot(realRoot)) return { ok: false, pinnedSources: null };
    try {
      const realCwd = realpathSync(process.cwd());
      if (canonicalModulePath && isContainedIn(realCwd, canonicalModulePath)) {
        if (realRoot !== realCwd && !isContainedIn(realCwd, realRoot)) {
          return { ok: false, pinnedSources: null };
        }
      }
    } catch {
      // ignore if cwd cannot be resolved
    }
  }

  if (canonicalModulePath) {
    if (!isContainedIn(realRoot, canonicalModulePath)) {
      return { ok: false, pinnedSources: null };
    }
    try {
      const st = statSync(canonicalModulePath);
      if (!st.isFile() || st.size > MAX_HASHED_FILE_BYTES) {
        return { ok: false, pinnedSources: null };
      }
    } catch {
      return { ok: false, pinnedSources: null };
    }
    if (setup.file !== undefined) {
      const lexicalFile = resolve(realRoot, setup.file);
      if (!isContainedIn(realRoot, lexicalFile)) return { ok: false, pinnedSources: null };
      let realSetupFile;
      try {
        realSetupFile = realpathSync(lexicalFile);
      } catch {
        return { ok: false, pinnedSources: null };
      }
      if (!isContainedIn(realRoot, realSetupFile) || realSetupFile !== canonicalModulePath) {
        return { ok: false, pinnedSources: null };
      }
    }
  }

  const pinnedSources = new Map();
  if (hashEntries !== null) {
    const verifiedCanonical = new Set();
    for (const [relPath, expected] of hashEntries) {
      if (!isSafeRelativePath(relPath)) return { ok: false, pinnedSources: null };
      const lexical = resolve(realRoot, relPath);
      if (!isContainedIn(realRoot, lexical)) return { ok: false, pinnedSources: null };
      let realTarget;
      try {
        realTarget = realpathSync(lexical);
        const st = statSync(realTarget);
        if (!st.isFile() || st.size > MAX_HASHED_FILE_BYTES) {
          return { ok: false, pinnedSources: null };
        }
      } catch {
        return { ok: false, pinnedSources: null };
      }
      if (!isContainedIn(realRoot, realTarget)) return { ok: false, pinnedSources: null };
      let bytes;
      try {
        bytes = readFileSync(realTarget);
      } catch {
        return { ok: false, pinnedSources: null };
      }
      const actual = createHash('sha256').update(bytes).digest('hex');
      if (actual !== expected.toLowerCase()) return { ok: false, pinnedSources: null };
      verifiedCanonical.add(realTarget);
      pinnedSources.set(pathToFileURL(realTarget).href, bytes);
    }
    // Fail closed if file_hashes was provided but did not verify the exact canonical module being imported.
    if (canonicalModulePath && hashEntries.length > 0 && !verifiedCanonical.has(canonicalModulePath)) {
      return { ok: false, pinnedSources: null };
    }
  }

  return { ok: true, pinnedSources };
}

function formatForPinnedUrl(cleanUrl, hintedFormat) {
  if (hintedFormat === 'module' || hintedFormat === 'commonjs' || hintedFormat === 'json') {
    return hintedFormat;
  }
  if (cleanUrl.endsWith('.cjs')) return 'commonjs';
  if (cleanUrl.endsWith('.json')) return 'json';
  return 'module';
}

function installPinnedModuleHook(pinnedSources) {
  if (!pinnedSources || pinnedSources.size === 0 || typeof nodeModule.registerHooks !== 'function') {
    return null;
  }
  return nodeModule.registerHooks({
    load(url, context, nextLoad) {
      let lookupUrl = url.split(/[?#]/)[0];
      if (!pinnedSources.has(lookupUrl) && lookupUrl.startsWith('file://')) {
        try {
          lookupUrl = pathToFileURL(realpathSync(fileURLToPath(lookupUrl))).href;
        } catch {
          // fall through to nextLoad
        }
      }
      if (pinnedSources.has(lookupUrl)) {
        return {
          format: formatForPinnedUrl(lookupUrl, context.format),
          source: pinnedSources.get(lookupUrl),
          shortCircuit: true,
        };
      }
      return nextLoad(url, context);
    },
  });
}

function parseFrameJson(line) {
  const parsed = JSON.parse(line);
  if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
    if (Object.hasOwn(parsed, 'id')) {
      requireFrame(Number.isSafeInteger(parsed.id));
    }
  }
  return parsed;
}

async function* frames(input) {
  let buffer = '';
  for await (const chunk of input) {
    buffer += chunk.toString('utf8');
    requireFrame(Buffer.byteLength(buffer) <= limit || buffer.includes('\n'));
    for (let cut = buffer.indexOf('\n'); cut >= 0; cut = buffer.indexOf('\n')) {
      const line = buffer.slice(0, cut).replace(/\r$/, '');
      buffer = buffer.slice(cut + 1);
      requireFrame(Buffer.byteLength(line) <= limit);
      if (line) yield parseFrameJson(line);
    }
  }
  requireFrame(Buffer.byteLength(buffer) <= limit);
  const tail = buffer.replace(/\r$/, '');
  if (tail) yield parseFrameJson(tail);
}

export async function serveDoor(moduleOrLoader, input, write, options = {}) {
  const stream = frames(input);
  let previous = 0;
  let seenSetup = false;
  let seenCall = false;
  let activeSetup = null;
  let declaredErrors = new Set();
  let pinnedHook = null;
  let loadedModule = typeof moduleOrLoader === 'function' ? null : moduleOrLoader;
  const rawModulePath = options.rawModulePath ?? null;
  const canonicalModulePath = options.canonicalModulePath ?? null;
  const explicitBaseDir = options.baseDir ?? null;
  const defaultBaseDir = explicitBaseDir
    ?? (rawModulePath ? dirname(rawModulePath) : process.cwd());

  async function ensureModule() {
    if (!loadedModule) {
      loadedModule = await moduleOrLoader(canonicalModulePath);
    }
    return loadedModule;
  }

  async function send(frame) {
    const serialized = boundedJsonStringify(frame, limit - 1);
    requireFrame(serialized !== null);
    await write(serialized + '\n');
  }

  try {
    for await (const frame of stream) {
      if (shape(frame, 'v', 'setup')) {
        requireFrame(frame.v === version && !seenSetup && !seenCall);
        const setup = frame.setup;
        requireFrame(setup && typeof setup === 'object' && !Array.isArray(setup));
        declaredErrors = validateDeclaredErrors(setup);
        seenSetup = true;
        const verified = verifySetupPathsAndHashes(
          setup,
          defaultBaseDir,
          rawModulePath,
          canonicalModulePath,
          explicitBaseDir,
        );
        if (!verified.ok) {
          await send({ v: version, error: { code: 'door-hash-mismatch' } });
          return;
        }
        if (setup.fixed_time !== undefined && setup.fixed_time !== null) {
          requireFrame(typeof setup.fixed_time === 'string');
          installFixedClock(setup.fixed_time);
        }
        activeSetup = setup;
        pinnedHook = installPinnedModuleHook(verified.pinnedSources);
        await ensureModule();
        await send({ v: version, setup_ok: true });
        continue;
      }

      requireFrame(seenSetup);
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
        reply = { error: sanitizeApplicationError(error, declaredErrors) };
      } finally {
        active = false;
        await tail;
      }
      requireFrame(!broken);
      await send({ id, ...reply });
    }
  } finally {
    if (pinnedHook && typeof pinnedHook.deregister === 'function') {
      pinnedHook.deregister();
    }
  }
}

function parseCliArgs(argv) {
  let rootArg = null;
  let moduleArg = null;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '--root') {
      requireFrame(rootArg === null && i + 1 < argv.length);
      rootArg = argv[i + 1];
      i += 1;
    } else if (arg.startsWith('-')) {
      throw new ProtocolError('door-invalid-frame');
    } else {
      requireFrame(moduleArg === null);
      moduleArg = arg;
    }
  }
  requireFrame(typeof moduleArg === 'string' && moduleArg.length > 0);
  return { rootArg, moduleArg };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const wire = process.stdout.write.bind(process.stdout);
  process.stdout.write = process.stderr.write.bind(process.stderr);
  try {
    const { rootArg, moduleArg } = parseCliArgs(process.argv.slice(2));
    const rawModulePath = resolve(moduleArg);
    const canonicalModulePath = realpathSync(rawModulePath);
    const baseDir = rootArg !== null ? realpathSync(resolve(rootArg)) : undefined;
    if (baseDir !== undefined) {
      requireFrame(isContainedIn(baseDir, canonicalModulePath));
    }
    await serveDoor(
      targetPath => import(pathToFileURL(targetPath).href),
      process.stdin,
      async line => {
        if (!wire(line)) await once(process.stdout, 'drain');
      },
      { rawModulePath, canonicalModulePath, baseDir },
    );
  } catch (error) {
    process.stderr.write(`${error instanceof ProtocolError || error instanceof SyntaxError ? 'door-invalid-frame' : error.message}\n`);
    process.exit(1);
  }
}
