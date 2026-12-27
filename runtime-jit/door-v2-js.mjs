// Prompt: prompts/cli/code-space-jit.prompt.md

import { AsyncLocalStorage } from 'node:async_hooks';
import { createHash, randomBytes } from 'node:crypto';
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
const MAX_SUBSTITUTIONS = 256;

const RFC3339_UTC_RE = /^(\d{4})-(\d{2})-(\d{2})[Tt](\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,9}))?(?:[Zz]|[+-]00:00)$/;
const IDENTIFIER_RE = /^[a-zA-Z0-9][a-zA-Z0-9_.-]{0,127}$/;
const RESERVED_IDENTIFIERS = new Set(['constructor', 'prototype', '__proto__']);
const SUPPORTED_MODULE_FORMATS = new Set([
  'module',
  'commonjs',
  'json',
  'module-typescript',
  'commonjs-typescript',
]);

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

function isValidIdentifier(name) {
  return typeof name === 'string' && IDENTIFIER_RE.test(name) && !RESERVED_IDENTIFIERS.has(name);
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

function parseStrictUtcRfc3339(isoString, RealDate) {
  if (typeof isoString !== 'string') return NaN;
  const match = RFC3339_UTC_RE.exec(isoString);
  if (!match) return NaN;
  const year = Number(match[1]);
  const month = Number(match[2]);
  const day = Number(match[3]);
  const hour = Number(match[4]);
  const minute = Number(match[5]);
  const second = Number(match[6]);
  // Reject out-of-range fields and leap seconds (:60), matching Rust parse_fixed_time.
  if (month < 1 || month > 12 || hour > 23 || minute > 59 || second > 59) return NaN;
  const daysInMonth = new RealDate(RealDate.UTC(year, month, 0)).getUTCDate();
  if (day < 1 || day > daysInMonth) return NaN;
  const millis = match[7] ? Number(match[7].slice(0, 3).padEnd(3, '0')) : 0;
  const ms = RealDate.UTC(year, month - 1, day, hour, minute, second, millis);
  return Number.isFinite(ms) ? ms : NaN;
}

function installFixedClock(isoString) {
  const RealDate = globalThis.Date;
  const fixedMs = parseStrictUtcRfc3339(isoString, RealDate);
  requireFrame(Number.isFinite(fixedMs));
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

function validateSubstitutions(setup) {
  const subs = new Map();
  if (setup.substitutions === undefined) return subs;
  requireFrame(setup.substitutions && typeof setup.substitutions === 'object' && !Array.isArray(setup.substitutions));
  const entries = Object.entries(setup.substitutions);
  requireFrame(entries.length <= MAX_SUBSTITUTIONS);
  for (const [specifier, sub] of entries) {
    requireFrame(typeof specifier === 'string' && specifier.length > 0 && specifier.length <= 512 && !specifier.includes('\0'));
    requireFrame(sub && typeof sub === 'object' && !Array.isArray(sub));
    const allowedKeys = new Set(['kind', 'prompt', 'resource']);
    for (const k of Object.keys(sub)) {
      requireFrame(allowedKeys.has(k));
    }
    if (sub.kind === 'prompt') {
      requireFrame(typeof sub.prompt === 'string' && sub.prompt.length > 0 && sub.prompt.length <= 512 && !sub.prompt.includes('\0'));
      requireFrame(sub.resource === undefined || sub.resource === null);
      subs.set(specifier, { kind: 'prompt', prompt: sub.prompt });
    } else if (sub.kind === 'database') {
      requireFrame(isValidIdentifier(sub.resource));
      requireFrame(sub.prompt === undefined || sub.prompt === null);
      subs.set(specifier, { kind: 'database', resource: sub.resource });
    } else {
      throw new ProtocolError('door-invalid-frame');
    }
  }
  return subs;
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
    // Fail closed if file_hashes was supplied (even empty `{}`) without verifying the exact
    // canonical entry module being imported.
    if (canonicalModulePath && !verifiedCanonical.has(canonicalModulePath)) {
      return { ok: false, pinnedSources: null };
    }
  }

  return { ok: true, pinnedSources };
}

function formatForPinnedUrl(cleanUrl, hintedFormat) {
  if (SUPPORTED_MODULE_FORMATS.has(hintedFormat)) {
    return hintedFormat;
  }
  if (cleanUrl.endsWith('.cts')) return 'commonjs-typescript';
  if (cleanUrl.endsWith('.ts') || cleanUrl.endsWith('.mts')) return 'module-typescript';
  if (cleanUrl.endsWith('.cjs')) return 'commonjs';
  if (cleanUrl.endsWith('.json')) return 'json';
  return 'module';
}

function buildSubstitutionModuleSource(sub, bridgeKeyName) {
  const keyExpr = JSON.stringify(bridgeKeyName);
  if (sub.kind === 'prompt') {
    const promptExpr = JSON.stringify(sub.prompt);
    return [
      `const getPorts = () => globalThis[Symbol.for(${keyExpr})]();`,
      `const promptName = ${promptExpr};`,
      `export function invoke(op, input) { return getPorts().invoke(promptName, op, input); }`,
      `const target = new Proxy({}, {`,
      `  get(_t, prop) {`,
      `    if (prop === 'then' || typeof prop !== 'string') return undefined;`,
      `    if (prop === 'invoke') return invoke;`,
      `    return input => getPorts().invoke(promptName, prop, input);`,
      `  },`,
      `});`,
      `export default target;`,
    ].join('\n') + '\n';
  }
  const resourceExpr = JSON.stringify(sub.resource);
  return [
    `const getPorts = () => globalThis[Symbol.for(${keyExpr})]();`,
    `export const resource = ${resourceExpr};`,
    `export function execute(statement, params = []) {`,
    `  return getPorts().call('sql.execute', { resource, statement, params });`,
    `}`,
    `export function localQuery(sql, params = []) {`,
    `  return getPorts().call('sql.local_query', { resource, sql, params });`,
    `}`,
    `export const query = localQuery;`,
    `export default { resource, execute, localQuery, query };`,
  ].join('\n') + '\n';
}

function installModuleHooks(pinnedSources, substitutions, bridgeKeyName) {
  const needsHooks = (pinnedSources && pinnedSources.size > 0) || (substitutions && substitutions.size > 0);
  if (!needsHooks) return { ok: true, hook: null };
  if (typeof nodeModule.registerHooks !== 'function') {
    return { ok: false, hook: null };
  }
  const subPrefix = 'pdd-sub:///';
  const hook = nodeModule.registerHooks({
    resolve(specifier, context, nextResolve) {
      if (substitutions && substitutions.has(specifier)) {
        return {
          url: subPrefix + encodeURIComponent(specifier),
          format: 'module',
          shortCircuit: true,
        };
      }
      return nextResolve(specifier, context);
    },
    load(url, context, nextLoad) {
      if (url.startsWith(subPrefix)) {
        const specifier = decodeURIComponent(url.slice(subPrefix.length));
        const sub = substitutions?.get(specifier);
        if (sub) {
          return {
            format: 'module',
            source: buildSubstitutionModuleSource(sub, bridgeKeyName),
            shortCircuit: true,
          };
        }
      }
      if (pinnedSources && pinnedSources.size > 0) {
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
      }
      return nextLoad(url, context);
    },
  });
  return { ok: true, hook };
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

function decodeUtf8Strict(decoder, buf) {
  try {
    return decoder.decode(buf);
  } catch {
    throw new ProtocolError('door-invalid-frame');
  }
}

// Byte-buffered NDJSON reader: scans raw 0x0A newlines before UTF-8 decoding so multibyte
// sequences split across arbitrary pipe chunk boundaries never corrupt into U+FFFD.
async function* frames(input) {
  const utf8Decoder = new TextDecoder('utf-8', { fatal: true });
  let pending = [];
  let pendingBytes = 0;

  function takeLine(tailSlice) {
    const total = pendingBytes + tailSlice.length;
    let combined;
    if (pending.length === 0) {
      combined = tailSlice;
    } else if (tailSlice.length === 0 && pending.length === 1) {
      combined = pending[0];
    } else {
      pending.push(tailSlice);
      combined = Buffer.concat(pending, total);
    }
    pending = [];
    pendingBytes = 0;
    if (combined.length > 0 && combined[combined.length - 1] === 0x0d) {
      combined = combined.subarray(0, combined.length - 1);
    }
    requireFrame(combined.length <= limit);
    return combined;
  }

  for await (const rawChunk of input) {
    const chunk = Buffer.isBuffer(rawChunk)
      ? rawChunk
      : rawChunk instanceof Uint8Array
        ? Buffer.from(rawChunk.buffer, rawChunk.byteOffset, rawChunk.byteLength)
        : Buffer.from(String(rawChunk), 'utf8');
    let offset = 0;
    while (offset < chunk.length) {
      const nl = chunk.indexOf(0x0a, offset);
      if (nl === -1) {
        const rest = chunk.subarray(offset);
        // Allow 1 extra byte for a trailing CR that may sit right before the next chunk's LF.
        requireFrame(pendingBytes + rest.length <= limit + 1);
        pending.push(rest);
        pendingBytes += rest.length;
        break;
      }
      const lineSlice = chunk.subarray(offset, nl);
      requireFrame(pendingBytes + lineSlice.length <= limit + 1);
      const lineBuf = takeLine(lineSlice);
      offset = nl + 1;
      if (lineBuf.length > 0) {
        yield parseFrameJson(decodeUtf8Strict(utf8Decoder, lineBuf));
      }
    }
  }

  if (pendingBytes > 0) {
    const tailBuf = takeLine(Buffer.alloc(0));
    if (tailBuf.length > 0) {
      yield parseFrameJson(decodeUtf8Strict(utf8Decoder, tailBuf));
    }
  }
}

export async function serveDoor(moduleOrLoader, input, write, options = {}) {
  const stream = frames(input);
  let previous = 0;
  let seenSetup = false;
  let seenCall = false;
  let activeSetup = null;
  let declaredErrors = new Set();
  let moduleHook = null;
  let loadedModule = typeof moduleOrLoader === 'function' ? null : moduleOrLoader;
  const rawModulePath = options.rawModulePath ?? null;
  const canonicalModulePath = options.canonicalModulePath ?? null;
  const explicitBaseDir = options.baseDir ?? null;
  const defaultBaseDir = explicitBaseDir
    ?? (rawModulePath ? dirname(rawModulePath) : process.cwd());
  const portsStore = new AsyncLocalStorage();
  const bridgeKeyName = `pdd.door.v2.bridge.${randomBytes(16).toString('hex')}`;
  const bridgeSym = Symbol.for(bridgeKeyName);
  Object.defineProperty(globalThis, bridgeSym, {
    value: () => {
      const p = portsStore.getStore();
      requireFrame(Boolean(p));
      return p;
    },
    configurable: true,
    enumerable: false,
    writable: false,
  });

  async function ensureModule() {
    if (!loadedModule) {
      loadedModule = await moduleOrLoader(canonicalModulePath);
    }
    return loadedModule;
  }

  async function send(frame) {
    const serialized = boundedJsonStringify(frame, limit - 1, {
      allowUndefinedObjectProp: true,
    });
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
        const substitutions = validateSubstitutions(setup);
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
        const hookRes = installModuleHooks(verified.pinnedSources, substitutions, bridgeKeyName);
        if (!hookRes.ok) {
          await send({ v: version, error: { code: 'door-hash-mismatch' } });
          return;
        }
        moduleHook = hookRes.hook;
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
        const result = await portsStore.run(ports, () => (
          typeof module.dispatch === 'function'
            ? module.dispatch(call.prompt, call.op, call.input, ports)
            : handler(call.input, ports)
        ));
        reply = { result: result === undefined ? null : result };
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
    delete globalThis[bridgeSym];
    if (moduleHook && typeof moduleHook.deregister === 'function') {
      moduleHook.deregister();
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
