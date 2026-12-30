// Prompt: prompts/cli/code-space-jit.prompt.md

import { AsyncLocalStorage } from 'node:async_hooks';
import { createHash, randomBytes } from 'node:crypto';
import { readFileSync, realpathSync, statSync } from 'node:fs';
import * as nodeModule from 'node:module';
import { tmpdir } from 'node:os';
import { dirname, resolve, isAbsolute, relative, sep, parse } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { types as utilTypes } from 'node:util';
import vm from 'node:vm';
import { once } from 'node:events';

const version = 'pdd.door.v2';
const limit = 256 * 1024;
const MAX_ERROR_MESSAGE_BYTES = 1024;
const MAX_ERROR_DETAILS_BYTES = 32 * 1024;
const MAX_HASHED_FILE_BYTES = 16 * 1024 * 1024;
const MAX_HASHED_FILES = 256;
const MAX_TOTAL_HASHED_BYTES = 32 * 1024 * 1024;
const MAX_NODE_MODULES_FILES = 2048;
const MAX_TOTAL_NODE_MODULES_BYTES = 64 * 1024 * 1024;
const MAX_PACKAGE_JSON_BYTES = 256 * 1024;
const MAX_JSON_DEPTH = 64;
const MAX_DECLARED_ERRORS = 256;
const MAX_SUBSTITUTIONS = 256;
const MAX_REENTRY_DEPTH = 16;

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

function isSystemOrRuntimeError(error, effectiveCode = error?.code) {
  if (!error || typeof error !== 'object') return true;
  if (error.declared === false) return true;
  if (!isValidErrorCode(effectiveCode)) return true;
  if (effectiveCode.startsWith('door-')) return true;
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
    effectiveCode.startsWith('ERR_')
    || effectiveCode.startsWith('UV_')
    || effectiveCode.startsWith('EAI_')
    || effectiveCode.startsWith('SQLITE_')
    || POSIX_ERRNO_CODES.has(effectiveCode)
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

function boundedJsonStringify(root, maxBytes, { allowUndefinedObjectProp = false, coerceNonFinite = false } = {}) {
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
      if (!Number.isFinite(val)) return coerceNonFinite ? append('null') : false;
      return append(String(val));
    }
    if (t === 'string') return encodeString(val);
    if (t !== 'object') return false;

    if (active.has(val)) return false;
    // Preflight binary views BEFORE any serialization so Buffer.toJSON() cannot allocate
    // huge intermediate arrays exceeding maxBytes.
    if (Buffer.isBuffer(val)) {
      const minBytes = val.length === 0 ? 27 : val.length * 2 + 26;
      if (minBytes > maxBytes - bytes) return false;
      if (!append('{"type":"Buffer","data":[')) return false;
      for (let i = 0; i < val.length; i += 1) {
        if (i > 0 && !append(',')) return false;
        if (!append(String(val[i]))) return false;
      }
      return append(']}');
    }
    if (ArrayBuffer.isView(val)) {
      const minViewBytes = typeof val.length === 'number' ? val.length * 5 : val.byteLength * 2;
      if (minViewBytes > maxBytes - bytes) return false;
    }
    // Only invoke native Date formatting via prototype (never user-overridden toJSON hooks
    // that could allocate unbounded intermediates before limits apply).
    if (utilTypes.isDate(val)) {
      let ts;
      try {
        ts = Date.prototype.getTime.call(val);
      } catch {
        return false;
      }
      if (!Number.isFinite(ts)) return append('null');
      return encodeString(Date.prototype.toISOString.call(val));
    }

    active.add(val);
    try {
      if (Array.isArray(val)) {
        if (!append('[')) return false;
        for (let i = 0; i < val.length; i += 1) {
          if (i > 0 && !append(',')) return false;
          const el = val[i];
          if (el === undefined || typeof el === 'function' || typeof el === 'symbol') {
            if (!coerceNonFinite || !append('null')) return false;
          } else if (!walk(el, depth + 1)) {
            return false;
          }
        }
        return append(']');
      }
      if (!append('{')) return false;
      let first = true;
      for (const key in val) {
        if (!Object.hasOwn(val, key)) continue;
        const propVal = val[key];
        if (propVal === undefined || typeof propVal === 'function' || typeof propVal === 'symbol') {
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

const JS_RESERVED_WORDS = new Set([
  'await', 'break', 'case', 'catch', 'class', 'const', 'continue', 'debugger', 'default',
  'delete', 'do', 'else', 'enum', 'export', 'extends', 'false', 'finally', 'for', 'function',
  'if', 'implements', 'import', 'in', 'instanceof', 'interface', 'let', 'new', 'null',
  'package', 'private', 'protected', 'public', 'return', 'static', 'super', 'switch', 'this',
  'throw', 'true', 'try', 'typeof', 'var', 'void', 'while', 'with', 'yield',
]);

function isValidJsIdentifier(name) {
  return typeof name === 'string'
    && /^[A-Za-z_$][A-Za-z0-9_$]{0,127}$/.test(name)
    && !JS_RESERVED_WORDS.has(name);
}

// Positive disclosure contract: only serialize code/message/details for explicitly declared
// application errors (mapped typed error class on this route, error.declared === true, or
// error.code listed in route declared errors). All other exceptions fail closed to
// { code: "door-application-error" } with no diagnostics.
function sanitizeApplicationError(error, declaredErrors, routeErrorClasses = []) {
  if (!error || typeof error !== 'object') {
    return { code: 'door-application-error' };
  }
  let resolvedCode = null;
  const matches = routeErrorClasses.filter(
    ([ErrorClass]) => typeof ErrorClass === 'function' && error instanceof ErrorClass,
  );
  if (matches.length > 0) {
    const mostDerived = matches.filter(([cls]) => !matches.some(
      ([other]) => other !== cls && other.prototype instanceof cls,
    ));
    const candidates = mostDerived.length > 0 ? mostDerived : matches;
    const exactCodeMatch = typeof error.code === 'string'
      ? candidates.find(([, mappedCode]) => mappedCode === error.code)
      : undefined;
    resolvedCode = (exactCodeMatch ?? candidates[0])[1];
  }
  if (resolvedCode === null) {
    const explicitlyDeclared = error.declared === true
      || (typeof error.code === 'string' && declaredErrors.has(error.code));
    if (!explicitlyDeclared || typeof error.code !== 'string' || !isValidErrorCode(error.code)) {
      return { code: 'door-application-error' };
    }
    resolvedCode = error.code;
  }
  if (isSystemOrRuntimeError(error, resolvedCode)) {
    return { code: 'door-application-error' };
  }
  const errPayload = { code: resolvedCode };
  if (typeof error.message === 'string' && error.message.length > 0 && error.message !== resolvedCode) {
    const cleanMsg = truncateUtf8Bytes(error.message.replace(/\0/g, ''), MAX_ERROR_MESSAGE_BYTES);
    if (cleanMsg.length > 0 && cleanMsg !== resolvedCode) {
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
  // Use setUTCFullYear (not Date.UTC) so years 0000-0099 never shift to 1900-1999.
  if (month < 1 || month > 12 || hour > 23 || minute > 59 || second > 59) return NaN;
  const millis = match[7] ? Number(match[7].slice(0, 3).padEnd(3, '0')) : 0;
  const d = new RealDate(0);
  d.setUTCFullYear(year, month - 1, day);
  d.setUTCHours(hour, minute, second, millis);
  if (
    d.getUTCFullYear() !== year
    || d.getUTCMonth() !== month - 1
    || d.getUTCDate() !== day
    || d.getUTCHours() !== hour
    || d.getUTCMinutes() !== minute
    || d.getUTCSeconds() !== second
  ) {
    return NaN;
  }
  const ms = d.getTime();
  return Number.isFinite(ms) ? ms : NaN;
}

function installFixedClock(isoString) {
  const RealDate = globalThis.Date;
  const fixedMs = parseStrictUtcRfc3339(isoString, RealDate);
  requireFrame(Number.isFinite(fixedMs));
  const fixedNow = () => fixedMs;
  const origDateDesc = Object.getOwnPropertyDescriptor(globalThis, 'Date');
  const origCtorDesc = Object.getOwnPropertyDescriptor(RealDate.prototype, 'constructor');
  const origNowDesc = Object.getOwnPropertyDescriptor(RealDate, 'now');
  // Define `now` consistently on the target constructor so reflective descriptor access
  // and Object.freeze(Date) preserve proxy invariants and observe the same fixed clock.
  if (origNowDesc?.configurable) {
    Object.defineProperty(RealDate, 'now', {
      value: fixedNow,
      writable: Boolean(origNowDesc.writable),
      enumerable: Boolean(origNowDesc.enumerable),
      configurable: true,
    });
  }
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
  const origFormatDesc = intlProto ? Object.getOwnPropertyDescriptor(intlProto, 'format') : undefined;
  const origPartsDesc = intlProto ? Object.getOwnPropertyDescriptor(intlProto, 'formatToParts') : undefined;
  if (intlProto) {
    if (typeof origFormatDesc?.get === 'function') {
      const origFormatGet = origFormatDesc.get;
      Object.defineProperty(intlProto, 'format', {
        configurable: true,
        enumerable: Boolean(origFormatDesc.enumerable),
        get() {
          const bound = origFormatGet.call(this);
          return function format(date) {
            return arguments.length === 0 || date === undefined ? bound(fixedMs) : bound(date);
          };
        },
      });
    } else if (typeof origFormatDesc?.value === 'function') {
      const origFormat = origFormatDesc.value;
      Object.defineProperty(intlProto, 'format', {
        configurable: true,
        enumerable: Boolean(origFormatDesc.enumerable),
        writable: true,
        value: function format(date) {
          return origFormat.call(this, arguments.length === 0 || date === undefined ? fixedMs : date);
        },
      });
    }
    if (typeof origPartsDesc?.value === 'function') {
      const origFormatToParts = origPartsDesc.value;
      Object.defineProperty(intlProto, 'formatToParts', {
        configurable: true,
        enumerable: Boolean(origPartsDesc.enumerable),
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
  return () => {
    try {
      if (origDateDesc) Object.defineProperty(globalThis, 'Date', origDateDesc);
      else globalThis.Date = RealDate;
    } catch {}
    try {
      if (origCtorDesc) Object.defineProperty(RealDate.prototype, 'constructor', origCtorDesc);
    } catch {}
    try {
      if (origNowDesc) Object.defineProperty(RealDate, 'now', origNowDesc);
    } catch {}
    if (intlProto) {
      try {
        if (origFormatDesc) Object.defineProperty(intlProto, 'format', origFormatDesc);
      } catch {}
      try {
        if (origPartsDesc) Object.defineProperty(intlProto, 'formatToParts', origPartsDesc);
      } catch {}
    }
  };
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

function hasNodeModulesDirSegment(realRoot, targetPath) {
  if (!realRoot || !isContainedIn(realRoot, targetPath)) return false;
  const rel = relative(realRoot, targetPath);
  const parts = rel.split(/[\\/]/);
  return parts.length >= 2 && parts.slice(0, -1).includes('node_modules');
}

function verifyContainedNodeModulesFile(realRoot, rawFileUrl, verifiedCache) {
  if (!realRoot || !rawFileUrl.startsWith('file://')) return null;
  const cleanUrl = rawFileUrl.split(/[?#]/)[0];
  try {
    const lexicalPath = resolve(fileURLToPath(cleanUrl));
    if (!hasNodeModulesDirSegment(realRoot, lexicalPath)) return null;
    const realTarget = realpathSync(lexicalPath);
    if (!hasNodeModulesDirSegment(realRoot, realTarget)) return null;
    if (realTarget.toLowerCase().endsWith('.node')) return null;
    const st = statSync(realTarget);
    if (!st.isFile() || st.size > MAX_HASHED_FILE_BYTES) return null;
    const canonUrl = pathToFileURL(realTarget).href;
    const bytes = readFileSync(realTarget);
    if (bytes.length > MAX_HASHED_FILE_BYTES) return null;
    const digest = createHash('sha256').update(bytes).digest('hex');
    if (verifiedCache.hashes.has(canonUrl)) {
      if (verifiedCache.hashes.get(canonUrl) !== digest) return null;
    } else {
      if (
        verifiedCache.hashes.size >= MAX_NODE_MODULES_FILES
        || verifiedCache.totalBytes + bytes.length > MAX_TOTAL_NODE_MODULES_BYTES
      ) {
        return null;
      }
      verifiedCache.hashes.set(canonUrl, digest);
      verifiedCache.totalBytes += bytes.length;
    }
    const suffixIdx = rawFileUrl.search(/[?#]/);
    const suffix = suffixIdx === -1 ? '' : rawFileUrl.slice(suffixIdx);
    return canonUrl + suffix;
  } catch {
    return null;
  }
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
  if (setup.declared_errors !== undefined) {
    requireFrame(Array.isArray(setup.declared_errors) && setup.declared_errors.length <= MAX_DECLARED_ERRORS);
    for (const code of setup.declared_errors) {
      requireFrame(isValidErrorCode(code) && !code.startsWith('door-'));
      declared.add(code);
    }
  }
  return declared;
}

const DB_RETURN_SHAPES = new Set([
  'rows',
  'row',
  'tuples',
  'tuple',
  'scalar',
  'columns',
  'row_count',
  'changes',
  'last_insert_id',
  'none',
  'raw',
]);

function validateDbReturns(rawReturns) {
  requireFrame(rawReturns && typeof rawReturns === 'object' && !Array.isArray(rawReturns));
  const entries = Object.entries(rawReturns);
  requireFrame(entries.length <= MAX_SUBSTITUTIONS);
  const clean = {};
  for (const [fnName, shapeSpec] of entries) {
    requireFrame(
      typeof fnName === 'string'
      && fnName.length > 0
      && fnName.length <= 256
      && !fnName.includes('\0')
      && !RESERVED_IDENTIFIERS.has(fnName),
    );
    if (typeof shapeSpec === 'string') {
      requireFrame(DB_RETURN_SHAPES.has(shapeSpec));
      clean[fnName] = shapeSpec;
    } else if (shapeSpec && typeof shapeSpec === 'object' && !Array.isArray(shapeSpec)) {
      const fields = Object.entries(shapeSpec);
      requireFrame(fields.length >= 1 && fields.length <= 32);
      const cleanFields = {};
      for (const [fieldName, fieldShape] of fields) {
        requireFrame(
          typeof fieldName === 'string'
          && fieldName.length > 0
          && fieldName.length <= 128
          && !fieldName.includes('\0')
          && !RESERVED_IDENTIFIERS.has(fieldName)
          && typeof fieldShape === 'string'
          && DB_RETURN_SHAPES.has(fieldShape),
        );
        cleanFields[fieldName] = fieldShape;
      }
      clean[fnName] = cleanFields;
    } else {
      throw new ProtocolError('door-invalid-frame');
    }
  }
  return clean;
}

function validateOneSubstitution(sub) {
  requireFrame(sub && typeof sub === 'object' && !Array.isArray(sub));
  const allowedKeys = new Set(['kind', 'prompt', 'resource', 'returns']);
  for (const k of Object.keys(sub)) {
    requireFrame(allowedKeys.has(k));
  }
  if (sub.kind === 'prompt') {
    requireFrame(typeof sub.prompt === 'string' && sub.prompt.length > 0 && sub.prompt.length <= 512 && !sub.prompt.includes('\0'));
    requireFrame(sub.resource === undefined || sub.resource === null);
    requireFrame(sub.returns === undefined || sub.returns === null);
    return { kind: 'prompt', prompt: sub.prompt };
  }
  if (sub.kind === 'database') {
    requireFrame(isValidIdentifier(sub.resource));
    requireFrame(sub.prompt === undefined || sub.prompt === null);
    const out = { kind: 'database', resource: sub.resource };
    if (sub.returns !== undefined && sub.returns !== null) {
      out.returns = validateDbReturns(sub.returns);
    }
    return out;
  }
  throw new ProtocolError('door-invalid-frame');
}

function validateSubstitutions(setup) {
  const subs = new Map();
  if (setup.substitutions === undefined) return subs;
  requireFrame(setup.substitutions && typeof setup.substitutions === 'object' && !Array.isArray(setup.substitutions));
  const entries = Object.entries(setup.substitutions);
  requireFrame(entries.length <= MAX_SUBSTITUTIONS);
  for (const [specifier, sub] of entries) {
    requireFrame(typeof specifier === 'string' && specifier.length > 0 && specifier.length <= 512 && !specifier.includes('\0'));
    subs.set(specifier, validateOneSubstitution(sub));
  }
  return subs;
}

function resolveModulesConfig(setup, realRoot) {
  const moduleSwaps = new Map();
  const moduleFileMap = new Map();
  const errorSpecs = [];
  const promptErrorCodes = new Map();
  if (setup.modules === undefined) {
    return { ok: true, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
  }
  requireFrame(setup.modules && typeof setup.modules === 'object' && !Array.isArray(setup.modules));
  const entries = Object.entries(setup.modules);
  requireFrame(entries.length <= MAX_SUBSTITUTIONS);
  const allowedModKeys = new Set(['file', 'operations', 'swap', 'errors']);
  for (const [promptPath, mod] of entries) {
    requireFrame(isSafeRelativePath(promptPath));
    requireFrame(mod && typeof mod === 'object' && !Array.isArray(mod));
    for (const k of Object.keys(mod)) {
      requireFrame(allowedModKeys.has(k));
    }
    requireFrame(isSafeRelativePath(mod.file));
    const cleanOps = {};
    if (mod.operations !== undefined) {
      requireFrame(mod.operations && typeof mod.operations === 'object' && !Array.isArray(mod.operations));
      const opEntries = Object.entries(mod.operations);
      requireFrame(opEntries.length <= MAX_SUBSTITUTIONS);
      for (const [opName, params] of opEntries) {
        requireFrame(typeof opName === 'string' && opName.length > 0 && opName.length <= 256 && !opName.includes('\0'));
        requireFrame(Array.isArray(params) && params.length <= 64);
        for (const p of params) {
          requireFrame(typeof p === 'string' && p.length > 0 && p.length <= 256 && !p.includes('\0'));
        }
        cleanOps[opName] = [...params];
      }
    }
    const lexical = resolve(realRoot, mod.file);
    if (!isContainedIn(realRoot, lexical)) {
      return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
    }
    if (mod.swap !== undefined && mod.swap !== null) {
      const cleanSwap = validateOneSubstitution(mod.swap);
      const entry = { ...cleanSwap, operations: cleanOps, errorReexports: [] };
      moduleSwaps.set(pathToFileURL(lexical).href, entry);
      try {
        const realTarget = realpathSync(lexical);
        if (!isContainedIn(realRoot, realTarget)) {
          return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
        }
        moduleSwaps.set(pathToFileURL(realTarget).href, entry);
      } catch {
        // Swapped module file need not exist on disk if lexical path is contained.
      }
    } else {
      let realMod;
      try {
        realMod = realpathSync(lexical);
      } catch {
        return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
      }
      if (!isContainedIn(realRoot, realMod)) {
        return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
      }
      moduleFileMap.set(promptPath, pathToFileURL(realMod).href);
    }
    if (mod.errors !== undefined) {
      requireFrame(mod.errors && typeof mod.errors === 'object' && !Array.isArray(mod.errors));
      const errEntries = Object.entries(mod.errors);
      requireFrame(errEntries.length <= MAX_DECLARED_ERRORS);
      const codes = new Set();
      for (const [code, spec] of errEntries) {
        requireFrame(isValidErrorCode(code) && !code.startsWith('door-'));
        requireFrame(typeof spec === 'string' && spec.length > 0 && spec.length <= 1024 && !spec.includes('\0'));
        const hashIdx = spec.indexOf('#');
        requireFrame(hashIdx > 0 && hashIdx < spec.length - 1);
        const errFile = spec.slice(0, hashIdx);
        const errExport = spec.slice(hashIdx + 1);
        requireFrame(isSafeRelativePath(errFile) && isValidJsIdentifier(errExport));
        const lexicalErr = resolve(realRoot, errFile);
        if (!isContainedIn(realRoot, lexicalErr)) {
          return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
        }
        let realErr;
        try {
          realErr = realpathSync(lexicalErr);
        } catch {
          return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
        }
        if (!isContainedIn(realRoot, realErr)) {
          return { ok: false, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
        }
        codes.add(code);
        errorSpecs.push({
          promptPath,
          code,
          errUrl: pathToFileURL(realErr).href,
          errExport,
        });
      }
      promptErrorCodes.set(promptPath, codes);
    }
  }
  for (const spec of errorSpecs) {
    const swapEntry = moduleSwaps.get(spec.errUrl);
    if (swapEntry && !swapEntry.errorReexports.some(e => e.errExport === spec.errExport)) {
      swapEntry.errorReexports.push({ errUrl: spec.errUrl, errExport: spec.errExport });
    }
  }
  return { ok: true, moduleSwaps, moduleFileMap, errorSpecs, promptErrorCodes };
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
  const pinnedHashes = new Map();
  const pinnedLexicalUrls = new Map();
  if (hashEntries !== null) {
    if (hashEntries.length > MAX_HASHED_FILES) return { ok: false, pinnedSources: null };
    const verifiedCanonical = new Set();
    let totalPinnedBytes = 0;
    for (const [relPath, expected] of hashEntries) {
      if (!isSafeRelativePath(relPath)) return { ok: false, pinnedSources: null };
      const expectedLower = expected.toLowerCase();
      const lexical = resolve(realRoot, relPath);
      if (!isContainedIn(realRoot, lexical)) return { ok: false, pinnedSources: null };
      let realTarget;
      try {
        realTarget = realpathSync(lexical);
      } catch {
        return { ok: false, pinnedSources: null };
      }
      if (!isContainedIn(realRoot, realTarget)) return { ok: false, pinnedSources: null };
      const canonUrl = pathToFileURL(realTarget).href;
      if (pinnedHashes.has(canonUrl)) {
        if (pinnedHashes.get(canonUrl) !== expectedLower) return { ok: false, pinnedSources: null };
        pinnedLexicalUrls.set(pathToFileURL(lexical).href, canonUrl);
        continue;
      }
      let bytes;
      try {
        const st = statSync(realTarget);
        if (
          !st.isFile()
          || st.size > MAX_HASHED_FILE_BYTES
          || totalPinnedBytes + st.size > MAX_TOTAL_HASHED_BYTES
        ) {
          return { ok: false, pinnedSources: null };
        }
        bytes = readFileSync(realTarget);
        if (
          bytes.length > MAX_HASHED_FILE_BYTES
          || totalPinnedBytes + bytes.length > MAX_TOTAL_HASHED_BYTES
        ) {
          return { ok: false, pinnedSources: null };
        }
      } catch {
        return { ok: false, pinnedSources: null };
      }
      const actual = createHash('sha256').update(bytes).digest('hex');
      if (actual !== expectedLower) return { ok: false, pinnedSources: null };
      totalPinnedBytes += bytes.length;
      verifiedCanonical.add(realTarget);
      pinnedSources.set(canonUrl, bytes);
      pinnedHashes.set(canonUrl, actual);
      pinnedLexicalUrls.set(pathToFileURL(lexical).href, canonUrl);
      pinnedLexicalUrls.set(canonUrl, canonUrl);
    }
    // Fail closed if file_hashes was supplied (even empty `{}`) without verifying the exact
    // canonical entry module being imported.
    if (canonicalModulePath && !verifiedCanonical.has(canonicalModulePath)) {
      return { ok: false, pinnedSources: null };
    }
  }

  return { ok: true, pinnedSources, pinnedLexicalUrls, realRoot };
}

function nearestPackageType(filePath, realRoot, pinnedSources = null) {
  let cur = dirname(filePath);
  for (let depth = 0; depth < 64; depth += 1) {
    if (realRoot && cur !== realRoot && !isContainedIn(realRoot, cur)) break;
    const pkgPath = resolve(cur, 'package.json');
    try {
      const pkgUrl = pathToFileURL(pkgPath).href;
      let raw;
      if (pinnedSources?.has(pkgUrl)) {
        raw = pinnedSources.get(pkgUrl).toString('utf8');
      } else {
        const realPkg = realpathSync(pkgPath);
        if (realRoot && !isContainedIn(realRoot, realPkg)) {
          const parent = dirname(cur);
          if (parent === cur) break;
          cur = parent;
          continue;
        }
        const st = statSync(realPkg);
        if (!st.isFile() || st.size > MAX_PACKAGE_JSON_BYTES) break;
        raw = readFileSync(realPkg, 'utf8');
      }
      const pkg = JSON.parse(raw);
      if (pkg && typeof pkg === 'object') {
        if (pkg.type === 'module') return 'module';
        if (pkg.type === 'commonjs') return 'commonjs';
      }
      break;
    } catch {
      // Walk parent directory until root.
    }
    const parent = dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return null;
}

function detectJsFormatFromSource(sourceBytes) {
  if (!sourceBytes) return 'module';
  let src = Buffer.isBuffer(sourceBytes) ? sourceBytes.toString('utf8') : String(sourceBytes);
  if (src.startsWith('#!')) {
    const nl = src.indexOf('\n');
    src = nl === -1 ? '' : src.slice(nl + 1);
  }
  try {
    // Parse with Node's CJS wrapper without executing: valid CJS parses cleanly,
    // whereas static import/export declarations throw SyntaxError.
    new vm.Script(`(function(exports, require, module, __filename, __dirname) {\n${src}\n})`);
    return 'commonjs';
  } catch {
    return 'module';
  }
}

function formatForPinnedUrl(
  cleanUrl,
  hintedFormat,
  sourceBytes = null,
  realRoot = null,
  pinnedSources = null,
) {
  if (SUPPORTED_MODULE_FORMATS.has(hintedFormat)) {
    return hintedFormat;
  }
  if (cleanUrl.endsWith('.mjs')) return 'module';
  if (cleanUrl.endsWith('.cts')) return 'commonjs-typescript';
  if (cleanUrl.endsWith('.ts') || cleanUrl.endsWith('.mts')) return 'module-typescript';
  if (cleanUrl.endsWith('.cjs')) return 'commonjs';
  if (cleanUrl.endsWith('.json')) return 'json';
  if (cleanUrl.endsWith('.js')) {
    try {
      const pkgType = nearestPackageType(fileURLToPath(cleanUrl), realRoot, pinnedSources);
      if (pkgType) return pkgType;
    } catch {
      // Fall through to syntax detection on verified bytes.
    }
    return detectJsFormatFromSource(sourceBytes);
  }
  return 'module';
}

function shapeDbReply(reply, shapeSpec, fnName) {
  if (shapeSpec === 'raw') return reply;
  if (!reply || typeof reply !== 'object' || Array.isArray(reply)) {
    throw new TypeError(`database-reply-invalid:${fnName}`);
  }
  const columns = reply.columns === undefined || reply.columns === null ? [] : reply.columns;
  if (!Array.isArray(columns) || !columns.every(c => typeof c === 'string')) {
    throw new TypeError(`database-reply-invalid:${fnName}`);
  }
  const rows = reply.rows === undefined || reply.rows === null ? [] : reply.rows;
  if (!Array.isArray(rows) || !rows.every(r => Array.isArray(r) && (columns.length === 0 || r.length === columns.length))) {
    throw new TypeError(`database-reply-invalid:${fnName}`);
  }
  const extract = kind => {
    if (kind === 'raw') return reply;
    if (kind === 'none') return null;
    if (kind === 'columns') return [...columns];
    if (kind === 'rows') {
      if (new Set(columns).size !== columns.length) {
        throw new TypeError(`database-duplicate-column:${fnName}`);
      }
      return columns.length === 0 || rows.length === 0
        ? []
        : rows.map(r => Object.fromEntries(columns.map((c, i) => [c, r[i]])));
    }
    if (kind === 'row') {
      if (new Set(columns).size !== columns.length) {
        throw new TypeError(`database-duplicate-column:${fnName}`);
      }
      return columns.length === 0 || rows.length === 0
        ? null
        : Object.fromEntries(columns.map((c, i) => [c, rows[0][i]]));
    }
    if (kind === 'tuples') {
      return columns.length === 0 || rows.length === 0 ? [] : rows.map(r => [...r]);
    }
    if (kind === 'tuple') {
      return columns.length === 0 || rows.length === 0 ? null : [...rows[0]];
    }
    if (kind === 'scalar') {
      return columns.length === 0 || rows.length === 0 || rows[0].length === 0 ? null : rows[0][0];
    }
    if (kind === 'row_count') {
      if (Object.hasOwn(reply, 'rowCount')) {
        if (!Number.isInteger(reply.rowCount)) {
          throw new TypeError(`database-reply-invalid:${fnName}`);
        }
        return reply.rowCount;
      }
      return rows.length;
    }
    if (kind === 'changes') {
      if (Object.hasOwn(reply, 'affectedRows')) {
        if (!Number.isInteger(reply.affectedRows)) {
          throw new TypeError(`database-reply-invalid:${fnName}`);
        }
        return reply.affectedRows;
      }
      return 0;
    }
    if (kind === 'last_insert_id') {
      if (Object.hasOwn(reply, 'lastInsertId')) {
        if (reply.lastInsertId !== null && !Number.isInteger(reply.lastInsertId)) {
          throw new TypeError(`database-reply-invalid:${fnName}`);
        }
        return reply.lastInsertId;
      }
      return null;
    }
    throw new TypeError(`database-return-shape-unsupported:${fnName}`);
  };
  if (typeof shapeSpec === 'string') return extract(shapeSpec);
  const out = {};
  for (const [k, v] of Object.entries(shapeSpec)) out[k] = extract(v);
  return out;
}

function buildSubstitutionModuleSource(sub, bridgeKeyName, noswapToken, registerDbShape = null) {
  const ns = randomBytes(4).toString('hex');
  const getPortsVar = `__pdd_${ns}_getPorts`;
  const promptVar = `__pdd_${ns}_prompt`;
  const resourceVar = `__pdd_${ns}_resource`;
  const targetVar = `__pdd_${ns}_target`;
  const invokeVar = `__pdd_${ns}_invoke`;
  const executeVar = `__pdd_${ns}_execute`;
  const localQueryVar = `__pdd_${ns}_localQuery`;
  const keyExpr = JSON.stringify(bridgeKeyName);
  const exportsVar = `__pdd_${ns}_exports`;
  const reexportLines = [];
  const defaultEntries = [];
  const reservedExports = new Set();
  if (Array.isArray(sub.errorReexports) && noswapToken) {
    for (let i = 0; i < sub.errorReexports.length; i += 1) {
      const { errUrl, errExport } = sub.errorReexports[i];
      if (!isValidJsIdentifier(errExport) || reservedExports.has(errExport)) continue;
      reservedExports.add(errExport);
      const localMod = `__pdd_${ns}_errmod_${i}`;
      const localErr = `__pdd_${ns}_err_${i}`;
      const importUrl = JSON.stringify(`${errUrl}?pdd_noswap=${noswapToken}`);
      const exportKey = JSON.stringify(errExport);
      reexportLines.push(
        `import * as ${localMod} from ${importUrl};`,
        `const ${localErr} = ${localMod}[${exportKey}] ?? ${localMod}.default?.[${exportKey}];`,
        `export { ${localErr} as ${errExport} };`,
      );
      defaultEntries.push(`[${exportKey}]: ${localErr}`);
    }
  }
  const opLines = [];
  if (sub.kind === 'prompt') {
    const promptExpr = JSON.stringify(sub.prompt);
    const hasCustomInvoke = sub.operations && Object.hasOwn(sub.operations, 'invoke');
    if (sub.operations && typeof sub.operations === 'object') {
      let opIdx = 0;
      for (const [opName, paramNames] of Object.entries(sub.operations)) {
        if (!isValidJsIdentifier(opName) || reservedExports.has(opName)) continue;
        reservedExports.add(opName);
        const fnVar = `__pdd_${ns}_op_${opIdx}`;
        opIdx += 1;
        const opExpr = JSON.stringify(opName);
        if (Array.isArray(paramNames) && paramNames.length > 0) {
          const namesExpr = JSON.stringify(paramNames);
          opLines.push(
            `function ${fnVar}(...args) {`,
            `  const names = ${namesExpr};`,
            `  const input = {};`,
            `  for (let i = 0; i < names.length; i += 1) {`,
            `    if (i < args.length) input[names[i]] = args[i];`,
            `  }`,
            `  return ${getPortsVar}().invoke(${promptVar}, ${opExpr}, input);`,
            `}`,
            `export { ${fnVar} as ${opName} };`,
          );
        } else {
          opLines.push(
            `function ${fnVar}(input = {}) { return ${getPortsVar}().invoke(${promptVar}, ${opExpr}, input); }`,
            `export { ${fnVar} as ${opName} };`,
          );
        }
        defaultEntries.push(`[${opExpr}]: ${fnVar}`);
      }
    }
    if (!hasCustomInvoke && !reservedExports.has('invoke')) {
      defaultEntries.push(`invoke: ${invokeVar}`);
    }
    return [
      ...reexportLines,
      `const ${getPortsVar} = () => globalThis[Symbol.for(${keyExpr})]();`,
      `const ${promptVar} = ${promptExpr};`,
      `function ${invokeVar}(op, input) { return ${getPortsVar}().invoke(${promptVar}, op, input); }`,
      ...(hasCustomInvoke || reservedExports.has('invoke') ? [] : [`export { ${invokeVar} as invoke };`]),
      ...opLines,
      `const ${exportsVar} = Object.assign(Object.create(null), { ${defaultEntries.join(', ')} });`,
      `const ${targetVar} = new Proxy({}, {`,
      `  get(_t, prop) {`,
      `    if (prop === 'then' || typeof prop !== 'string') return undefined;`,
      `    if (Object.hasOwn(${exportsVar}, prop)) return ${exportsVar}[prop];`,
      `    return input => ${getPortsVar}().invoke(${promptVar}, prop, input);`,
      `  },`,
      `});`,
      `export default ${targetVar};`,
    ].join('\n') + '\n';
  }
  const resourceExpr = JSON.stringify(sub.resource);
  const returnsMap = sub.returns && typeof sub.returns === 'object' ? sub.returns : null;
  if (returnsMap !== null && typeof registerDbShape === 'function') {
    const allNames = new Set(Object.keys(returnsMap));
    if (sub.operations && typeof sub.operations === 'object') {
      for (const opName of Object.keys(sub.operations)) allNames.add(opName);
    }
    if (allNames.size === 0) allNames.add('query');
    let opIdx = 0;
    const exposedNames = new Set();
    for (const opName of allNames) {
      if (!isValidJsIdentifier(opName) || opName === 'resource' || reservedExports.has(opName)) {
        continue;
      }
      reservedExports.add(opName);
      exposedNames.add(opName);
      const fnVar = `__pdd_${ns}_dbop_${opIdx}`;
      opIdx += 1;
      if (Object.hasOwn(returnsMap, opName)) {
        const shapeId = registerDbShape(returnsMap[opName], opName);
        opLines.push(
          `async function ${fnVar}(sql, ...rest) {`,
          `  if (typeof sql !== 'string') throw new TypeError('database-call-unsupported');`,
          `  const params = rest.length === 0 || (rest.length === 1 && (rest[0] === undefined || rest[0] === null)) ? [] : (rest.length === 1 && typeof rest[0] === 'object' ? rest[0] : rest);`,
          `  const reply = await ${getPortsVar}().call('sql.local_query', { resource: ${resourceVar}, sql, params });`,
          `  return ${getPortsVar}().shapeDb(${shapeId}, reply);`,
          `}`,
          `export { ${fnVar} as ${opName} };`,
        );
      } else {
        opLines.push(
          `function ${fnVar}() { throw new TypeError('database-return-shape-unspecified'); }`,
          `export { ${fnVar} as ${opName} };`,
        );
      }
      defaultEntries.push(`[${JSON.stringify(opName)}]: ${fnVar}`);
    }
    const helperExports = [`${resourceVar} as resource`];
    const dbDefaultParts = [`resource: ${resourceVar}`, ...defaultEntries];
    if (!exposedNames.has('execute') && !reservedExports.has('execute')) {
      helperExports.push(`${executeVar} as execute`);
      dbDefaultParts.push(`execute: ${executeVar}`);
    }
    if (!exposedNames.has('localQuery') && !reservedExports.has('localQuery')) {
      helperExports.push(`${localQueryVar} as localQuery`);
      dbDefaultParts.push(`localQuery: ${localQueryVar}`);
    }
    return [
      ...reexportLines,
      `const ${getPortsVar} = () => globalThis[Symbol.for(${keyExpr})]();`,
      `const ${resourceVar} = ${resourceExpr};`,
      `function ${executeVar}(statement, params = []) {`,
      `  return ${getPortsVar}().call('sql.execute', { resource: ${resourceVar}, statement, params });`,
      `}`,
      `function ${localQueryVar}(sql, params = []) {`,
      `  return ${getPortsVar}().call('sql.local_query', { resource: ${resourceVar}, sql, params });`,
      `}`,
      `export { ${helperExports.join(', ')} };`,
      ...opLines,
      `export default { ${dbDefaultParts.join(', ')} };`,
    ].join('\n') + '\n';
  }
  const builtinNames = new Set(['resource', 'execute', 'localQuery', 'query']);
  if (sub.operations && typeof sub.operations === 'object') {
    let opIdx = 0;
    for (const opName of Object.keys(sub.operations)) {
      if (!isValidJsIdentifier(opName) || builtinNames.has(opName) || reservedExports.has(opName)) {
        continue;
      }
      reservedExports.add(opName);
      const fnVar = `__pdd_${ns}_dbop_${opIdx}`;
      opIdx += 1;
      opLines.push(
        `function ${fnVar}(sql, params = []) {`,
        `  return ${getPortsVar}().call('sql.local_query', { resource: ${resourceVar}, sql, params });`,
        `}`,
        `export { ${fnVar} as ${opName} };`,
      );
      defaultEntries.push(`[${JSON.stringify(opName)}]: ${fnVar}`);
    }
  }
  const dbDefaultParts = [
    `resource: ${resourceVar}`,
    `execute: ${executeVar}`,
    `localQuery: ${localQueryVar}`,
    `query: ${localQueryVar}`,
    ...defaultEntries,
  ];
  return [
    ...reexportLines,
    `const ${getPortsVar} = () => globalThis[Symbol.for(${keyExpr})]();`,
    `const ${resourceVar} = ${resourceExpr};`,
    `function ${executeVar}(statement, params = []) {`,
    `  return ${getPortsVar}().call('sql.execute', { resource: ${resourceVar}, statement, params });`,
    `}`,
    `function ${localQueryVar}(sql, params = []) {`,
    `  return ${getPortsVar}().call('sql.local_query', { resource: ${resourceVar}, sql, params });`,
    `}`,
    `export { ${resourceVar} as resource, ${executeVar} as execute, ${localQueryVar} as localQuery, ${localQueryVar} as query };`,
    ...opLines,
    `export default { ${dbDefaultParts.join(', ')} };`,
  ].join('\n') + '\n';
}

function installModuleHooks(
  pinnedSources,
  pinnedLexicalUrls,
  realRoot,
  substitutions,
  moduleSwaps,
  bridgeKeyName,
  noswapToken,
  onHashMismatch,
  registerDbShape = null,
) {
  const hasPins = Boolean(pinnedSources && pinnedSources.size > 0);
  const hasModSwaps = Boolean(moduleSwaps && moduleSwaps.size > 0);
  const needsHooks = hasPins || Boolean(realRoot) || Boolean(substitutions && substitutions.size > 0) || hasModSwaps;
  if (!needsHooks) return { ok: true, hook: null };
  if (typeof nodeModule.registerHooks !== 'function') {
    return { ok: false, hook: null };
  }
  const failHash = () => {
    if (typeof onHashMismatch === 'function') onHashMismatch();
    throw new ProtocolError('door-hash-mismatch');
  };
  const subPrefix = 'pdd-sub:///';
  const modSwapPrefix = 'pdd-modswap:///';
  const noswapSuffix = noswapToken ? `?pdd_noswap=${noswapToken}` : null;
  const verifiedNodeModules = { hashes: new Map(), totalBytes: 0 };
  const resolveCandidateFileUrl = (specifier, context) => {
    if (specifier.startsWith('file://')) {
      return specifier.split(/[?#]/)[0];
    }
    if (
      (specifier.startsWith('./') || specifier.startsWith('../') || specifier.startsWith('/'))
      && context.parentURL?.startsWith('file://')
    ) {
      try {
        return new URL(specifier, context.parentURL).href.split(/[?#]/)[0];
      } catch {
        return null;
      }
    }
    return null;
  };
  const matchSwappedUrl = candidateUrl => {
    if (!candidateUrl) return null;
    if (moduleSwaps.has(candidateUrl)) return candidateUrl;
    try {
      const realTarget = realpathSync(fileURLToPath(candidateUrl));
      if (realRoot && isContainedIn(realRoot, realTarget)) {
        const canonUrl = pathToFileURL(realTarget).href;
        if (moduleSwaps.has(canonUrl)) return canonUrl;
      }
    } catch {
      // ignore non-existent path
    }
    return null;
  };
  const hook = nodeModule.registerHooks({
    resolve(specifier, context, nextResolve) {
      if (noswapSuffix && specifier.endsWith(noswapSuffix)) {
        const bare = specifier.slice(0, -noswapSuffix.length);
        if (hasPins && pinnedLexicalUrls && pinnedLexicalUrls.has(bare)) {
          const canonUrl = pinnedLexicalUrls.get(bare);
          let liveCanon = null;
          try {
            liveCanon = pathToFileURL(realpathSync(fileURLToPath(bare))).href;
          } catch {
            liveCanon = canonUrl;
          }
          if (liveCanon !== canonUrl) {
            failHash();
          }
          return {
            url: canonUrl + noswapSuffix,
            format: formatForPinnedUrl(canonUrl, undefined, pinnedSources.get(canonUrl), realRoot, pinnedSources),
            shortCircuit: true,
          };
        }
        const resolved = nextResolve(bare, context);
        const cleanUrl = resolved.url.split(/[?#]/)[0];
        return {
          ...resolved,
          url: cleanUrl + noswapSuffix,
          shortCircuit: true,
        };
      }
      if (substitutions && substitutions.has(specifier)) {
        return {
          url: subPrefix + encodeURIComponent(specifier),
          format: 'module',
          shortCircuit: true,
        };
      }
      if (hasModSwaps) {
        const candidateUrl = resolveCandidateFileUrl(specifier, context);
        const matchedKey = matchSwappedUrl(candidateUrl);
        if (matchedKey) {
          return {
            url: modSwapPrefix + encodeURIComponent(matchedKey),
            format: 'module',
            shortCircuit: true,
          };
        }
      }
      // When hash pinning is active, intercept relative/file specifiers lexically BEFORE
      // Node follows a symlink that may have been swapped on disk after setup verification.
      const candidateUrl = resolveCandidateFileUrl(specifier, context);
      if (hasPins && pinnedLexicalUrls && candidateUrl && pinnedLexicalUrls.has(candidateUrl)) {
        const canonUrl = pinnedLexicalUrls.get(candidateUrl);
        // Verify the path was not swapped to a different symlink target after setup.
        let liveCanon = null;
        try {
          liveCanon = pathToFileURL(realpathSync(fileURLToPath(candidateUrl))).href;
        } catch {
          // Deleted file still falls back to setup-verified bytes only if not swapped.
          liveCanon = canonUrl;
        }
        if (liveCanon !== canonUrl) {
          failHash();
        }
        const suffixIdx = specifier.search(/[?#]/);
        const suffix = suffixIdx === -1 ? '' : specifier.slice(suffixIdx);
        return {
          url: canonUrl + suffix,
          format: formatForPinnedUrl(canonUrl, undefined, pinnedSources.get(canonUrl), realRoot, pinnedSources),
          shortCircuit: true,
        };
      }
      // Reject relative/file specifiers escaping realRoot BEFORE Node's resolver or
      // `--permission` checks touch the parent filesystem, preserving consistent
      // `door-hash-mismatch` diagnostics.
      if (realRoot && candidateUrl) {
        let candidatePath = null;
        try {
          candidatePath = resolve(fileURLToPath(candidateUrl));
        } catch {
          failHash();
        }
        if (!candidatePath || !isContainedIn(realRoot, candidatePath)) {
          failHash();
        }
      }
      let resolved;
      try {
        resolved = nextResolve(specifier, context);
      } catch (err) {
        if (err && err.code === 'ERR_ACCESS_DENIED') {
          failHash();
        }
        throw err;
      }
      // Match module swaps AFTER Node resolution too so extensionless require('./pricing'),
      // package #imports, and package self-references cannot bypass a swap.
      if (hasModSwaps && resolved?.url?.startsWith('file://')) {
        const cleanResolved = resolved.url.split(/[?#]/)[0];
        const matchedKey = matchSwappedUrl(cleanResolved);
        if (matchedKey) {
          return {
            url: modSwapPrefix + encodeURIComponent(matchedKey),
            format: 'module',
            shortCircuit: true,
          };
        }
      }
      // Enforce strict worktree containment and safe `node_modules`-only fallback on all
      // resolved `file://` URLs (blocks parent-directory `../node_modules` walks, symlink
      // escapes, symlinks into unpinned project source files, and `.node` binary addons).
      if (realRoot && resolved?.url?.startsWith('file://')) {
        const cleanResolved = resolved.url.split(/[?#]/)[0];
        let lexicalPath = null;
        let realTarget = null;
        try {
          lexicalPath = resolve(fileURLToPath(cleanResolved));
          if (!isContainedIn(realRoot, lexicalPath)) {
            failHash();
          }
          realTarget = realpathSync(lexicalPath);
        } catch {
          failHash();
        }
        if (!realTarget || !isContainedIn(realRoot, realTarget) || realTarget.toLowerCase().endsWith('.node')) {
          failHash();
        }
        if (hasPins) {
          const canonUrl = pathToFileURL(realTarget).href;
          if (!pinnedSources.has(cleanResolved) && !pinnedSources.has(canonUrl)) {
            if (
              !hasNodeModulesDirSegment(realRoot, lexicalPath)
              || !hasNodeModulesDirSegment(realRoot, realTarget)
            ) {
              failHash();
            }
          }
        }
      }
      return resolved;
    },
    load(url, context, nextLoad) {
      if (url.startsWith(subPrefix)) {
        const specifier = decodeURIComponent(url.slice(subPrefix.length));
        const sub = substitutions?.get(specifier);
        if (sub) {
          return {
            format: 'module',
            source: buildSubstitutionModuleSource(sub, bridgeKeyName, noswapToken, registerDbShape),
            shortCircuit: true,
          };
        }
      }
      if (url.startsWith(modSwapPrefix)) {
        const keyUrl = decodeURIComponent(url.slice(modSwapPrefix.length));
        const modSub = moduleSwaps?.get(keyUrl);
        if (modSub) {
          return {
            format: 'module',
            source: buildSubstitutionModuleSource(modSub, bridgeKeyName, noswapToken, registerDbShape),
            shortCircuit: true,
          };
        }
      }
      if (hasPins && url.startsWith('file://')) {
        let lookupUrl = url.split(/[?#]/)[0];
        if (!pinnedSources.has(lookupUrl)) {
          try {
            const realTarget = realpathSync(fileURLToPath(lookupUrl));
            if (realRoot && isContainedIn(realRoot, realTarget)) {
              lookupUrl = pathToFileURL(realTarget).href;
            }
          } catch {
            // fall through to safe node_modules / fail-closed checks below
          }
        }
        if (pinnedSources.has(lookupUrl)) {
          const bytes = pinnedSources.get(lookupUrl);
          return {
            format: formatForPinnedUrl(lookupUrl, context.format, bytes, realRoot, pinnedSources),
            source: bytes,
            shortCircuit: true,
          };
        }
        // Allow read-only npm package files strictly contained inside `<realRoot>/.../node_modules/`
        // (both lexical path and canonical realpath inside `node_modules` within `realRoot`,
        // rejecting native `.node` addons and mid-session disk tampering).
        const safeNmUrl = verifyContainedNodeModulesFile(realRoot, url, verifiedNodeModules);
        if (safeNmUrl) {
          return nextLoad(safeNmUrl, context);
        }
        // Fail closed: when file_hashes pinning is active, never load an unpinned non-node_modules
        // file: module (prevents symlink-swap escapes or unverified transitive disk reads).
        failHash();
      }
      // Enforce workspace containment for all loaded file: modules even when file_hashes is omitted.
      if (realRoot && url.startsWith('file://')) {
        const cleanUrl = url.split(/[?#]/)[0];
        let lexicalPath = null;
        let realTarget = null;
        try {
          lexicalPath = resolve(fileURLToPath(cleanUrl));
          if (!isContainedIn(realRoot, lexicalPath)) {
            failHash();
          }
          realTarget = realpathSync(lexicalPath);
        } catch {
          failHash();
        }
        if (!realTarget || !isContainedIn(realRoot, realTarget) || realTarget.toLowerCase().endsWith('.node')) {
          failHash();
        }
      }
      return nextLoad(url, context);
    },
  });
  return { ok: true, hook };
}

function validateEnvelopeJson(line) {
  // Reject duplicate top-level envelope keys and non-canonical/fractional/unsafe `id` tokens
  // before JSON.parse collapses duplicates or rounds large integers.
  let i = 0;
  const len = line.length;
  const skipWs = () => {
    while (i < len && (line[i] === ' ' || line[i] === '\t' || line[i] === '\r' || line[i] === '\n')) i += 1;
  };
  const readString = () => {
    requireFrame(line[i] === '"');
    const start = i;
    i += 1;
    while (i < len) {
      const ch = line[i];
      if (ch === '\\') { i += 2; continue; }
      if (ch === '"') { i += 1; return JSON.parse(line.slice(start, i)); }
      i += 1;
    }
    throw new ProtocolError('door-invalid-frame');
  };
  const skipValue = () => {
    skipWs();
    requireFrame(i < len);
    const ch = line[i];
    if (ch === '"') { readString(); return; }
    if (ch === '{' || ch === '[') {
      let depth = 0;
      while (i < len) {
        const c = line[i];
        if (c === '"') { readString(); continue; }
        if (c === '{' || c === '[') depth += 1;
        else if (c === '}' || c === ']') {
          depth -= 1;
          i += 1;
          if (depth === 0) return;
          continue;
        }
        i += 1;
      }
      throw new ProtocolError('door-invalid-frame');
    }
    while (i < len && line[i] !== ',' && line[i] !== '}' && line[i] !== ']' && !/\s/.test(line[i])) {
      i += 1;
    }
  };
  skipWs();
  if (i >= len || line[i] !== '{') return;
  i += 1;
  const seen = new Set();
  skipWs();
  if (i < len && line[i] === '}') return;
  while (i < len) {
    skipWs();
    const key = readString();
    requireFrame(!seen.has(key));
    seen.add(key);
    skipWs();
    requireFrame(line[i] === ':');
    i += 1;
    skipWs();
    if (key === 'id') {
      const tokStart = i;
      skipValue();
      const rawTok = line.slice(tokStart, i).trim();
      requireFrame(/^[1-9][0-9]{0,15}$/.test(rawTok) && Number.isSafeInteger(Number(rawTok)));
    } else {
      skipValue();
    }
    skipWs();
    if (line[i] === ',') { i += 1; continue; }
    if (line[i] === '}') return;
    throw new ProtocolError('door-invalid-frame');
  }
}

function parseFrameJson(line) {
  validateEnvelopeJson(line);
  const parsed = JSON.parse(line);
  if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
    if (Object.hasOwn(parsed, 'id')) {
      requireFrame(Number.isSafeInteger(parsed.id) && parsed.id > 0);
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
  let promptErrorCodes = new Map();
  let promptErrorClasses = new Map();
  let promptErrorByCode = new Map();
  let moduleFileMap = new Map();
  const loadedModulesByPrompt = new Map();
  const noswapToken = randomBytes(12).toString('hex');
  let moduleHook = null;
  let restoreFixedClock = null;
  let hashViolation = false;
  let loadedModule = typeof moduleOrLoader === 'function' ? null : moduleOrLoader;
  const rawModulePath = options.rawModulePath ?? null;
  const canonicalModulePath = options.canonicalModulePath ?? null;
  const explicitBaseDir = options.baseDir ?? null;
  const defaultBaseDir = explicitBaseDir
    ?? (rawModulePath ? dirname(rawModulePath) : process.cwd());
  const portsStore = new AsyncLocalStorage();
  const dbShapes = [];
  const registerDbShape = (shapeSpec, fnName) => {
    const id = dbShapes.length;
    dbShapes.push([shapeSpec, fnName]);
    return id;
  };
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
      coerceNonFinite: true,
    });
    requireFrame(serialized !== null);
    await write(serialized + '\n');
  }

  let reentryDepth = 0;

  async function answer(frame) {
    requireFrame(seenSetup);
    requireFrame(shape(frame, 'v', 'id', 'call') && frame.v === version);
    seenCall = true;
    const { id, call } = frame;
    requireFrame(Number.isSafeInteger(id) && id > previous);
    previous = id;
    requireFrame(shape(call, 'op', 'input') || (shape(call, 'prompt', 'op', 'input')
      && typeof call.prompt === 'string' && call.prompt.length > 0 && call.prompt.length <= 512));
    requireFrame(typeof call.op === 'string' && call.op.length > 0 && call.op.length <= 128);
    const hasConfiguredModules = Boolean(
      activeSetup?.modules && Object.keys(activeSetup.modules).length > 0,
    );
    let module;
    if (hasConfiguredModules) {
      if (!call.prompt || !moduleFileMap.has(call.prompt)) {
        await send({ id, error: { code: 'door-application-error' } });
        return;
      }
      module = loadedModulesByPrompt.get(call.prompt);
      if (!module) {
        try {
          module = await import(moduleFileMap.get(call.prompt));
          loadedModulesByPrompt.set(call.prompt, module);
        } catch (err) {
          if (hashViolation || (err instanceof ProtocolError && err.code === 'door-hash-mismatch')) {
            hashViolation = true;
            await send({ id, error: { code: 'door-hash-mismatch', declared: false } });
            return;
          }
          throw err;
        }
      }
    } else {
      module = await ensureModule();
    }
    let active = true;
    let tail = Promise.resolve();
    let broken = false;
    function exchange(kind, payload) {
      requireFrame(active);
      const work = tail.then(async () => {
        requireFrame(!broken);
        await send({ id, [kind]: payload });
        let { value } = await stream.next();
        // A prompt may call this program back before it answers.
        while (kind === 'invoke' && shape(value, 'v', 'id', 'call')) {
          requireFrame(reentryDepth < MAX_REENTRY_DEPTH);
          reentryDepth += 1;
          try {
            await answer(value);
          } finally {
            reentryDepth -= 1;
          }
          if (hashViolation) {
            throw new ProtocolError('door-hash-mismatch');
          }
          ({ value } = await stream.next());
        }
        const key = kind === 'invoke' ? 'invoke_result' : 'reply';
        requireFrame(value?.id === id);
        if (shape(value, 'id', 'error') && isSafeErrorObject(value.error)) {
          const wireMsg = value.error.message ?? value.error.code;
          const ErrorClass = kind === 'invoke' && value.error.declared !== false
            ? promptErrorByCode.get(payload.prompt)?.get(value.error.code)
            : undefined;
          const defineErrorProp = (obj, prop, val) => {
            try {
              if (obj[prop] === val) return;
            } catch {
              // getter threw; overwrite as own property
            }
            try {
              Object.defineProperty(obj, prop, {
                value: val,
                configurable: true,
                writable: true,
                enumerable: false,
              });
            } catch {
              // preserve typed error instance even if property is non-configurable
            }
          };
          let err;
          if (typeof ErrorClass === 'function') {
            try {
              err = new ErrorClass(wireMsg);
            } catch {
              err = Object.create(ErrorClass.prototype);
            }
            defineErrorProp(err, 'message', wireMsg);
          } else {
            err = new Error(wireMsg);
          }
          defineErrorProp(err, 'code', value.error.code);
          defineErrorProp(err, 'declared', Boolean(value.error.declared));
          if (value.error.details !== undefined) {
            defineErrorProp(err, 'details', value.error.details);
          }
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
      shapeDb: (shapeId, reply) => {
        const entry = dbShapes[shapeId];
        if (!entry) throw new TypeError('database-return-shape-unsupported');
        return shapeDbReply(reply, entry[0], entry[1]);
      },
    };
    let reply;
    try {
      const handler = Object.hasOwn(module, call.op) ? module[call.op] : module.execute;
      const declaredParams = hasConfiguredModules
        ? activeSetup?.modules?.[call.prompt]?.operations?.[call.op]
        : undefined;
      const inputKeys = call.input !== null && typeof call.input === 'object' && !Array.isArray(call.input)
        ? Object.keys(call.input)
        : [];
      const spreadNamed = Array.isArray(declaredParams)
        && declaredParams.length > 0
        && inputKeys.length > 0
        && inputKeys.every(k => declaredParams.includes(k));
      const result = await portsStore.run(ports, () => (
        typeof module.dispatch === 'function'
          ? module.dispatch(call.prompt, call.op, call.input, ports)
          : spreadNamed
            ? handler(...declaredParams.map(p => call.input[p]), ports)
            : handler(call.input, ports)
      ));
      reply = { result: result === undefined ? null : result };
    } catch (error) {
      if (hashViolation || (error instanceof ProtocolError && error.code === 'door-hash-mismatch')) {
        hashViolation = true;
      } else if (error instanceof ProtocolError) {
        throw error;
      } else {
        let routeCodes = declaredErrors;
        let routeClasses = [];
        if (call.prompt && activeSetup?.modules && Object.hasOwn(activeSetup.modules, call.prompt)) {
          const modCodes = promptErrorCodes.get(call.prompt);
          routeCodes = modCodes && modCodes.size > 0
            ? new Set([...declaredErrors, ...modCodes])
            : declaredErrors;
          routeClasses = promptErrorClasses.get(call.prompt) ?? [];
        } else if (!call.prompt && promptErrorClasses.size === 1) {
          const [[onlyPrompt, onlyClasses]] = promptErrorClasses.entries();
          const modCodes = promptErrorCodes.get(onlyPrompt);
          routeCodes = modCodes && modCodes.size > 0
            ? new Set([...declaredErrors, ...modCodes])
            : declaredErrors;
          routeClasses = onlyClasses;
        }
        reply = { error: sanitizeApplicationError(error, routeCodes, routeClasses) };
      }
    } finally {
      active = false;
      await tail;
    }
    if (hashViolation) {
      await send({ id, error: { code: 'door-hash-mismatch', declared: false } });
      return;
    }
    requireFrame(!broken);
    await send({ id, ...reply });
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
        const resolvedMods = resolveModulesConfig(setup, verified.realRoot);
        if (!resolvedMods.ok) {
          await send({ v: version, error: { code: 'door-hash-mismatch' } });
          return;
        }
        if (setup.fixed_time !== undefined && setup.fixed_time !== null) {
          requireFrame(typeof setup.fixed_time === 'string');
          restoreFixedClock = installFixedClock(setup.fixed_time);
        }
        activeSetup = setup;
        moduleFileMap = resolvedMods.moduleFileMap;
        promptErrorCodes = resolvedMods.promptErrorCodes;
        promptErrorClasses = new Map();
        promptErrorByCode = new Map();
        const hookRes = installModuleHooks(
          verified.pinnedSources,
          verified.pinnedLexicalUrls,
          verified.realRoot,
          substitutions,
          resolvedMods.moduleSwaps,
          bridgeKeyName,
          noswapToken,
          () => { hashViolation = true; },
          registerDbShape,
        );
        if (!hookRes.ok) {
          await send({ v: version, error: { code: 'door-hash-mismatch' } });
          return;
        }
        moduleHook = hookRes.hook;
        try {
          const importedErrorMods = new Map();
          for (const spec of resolvedMods.errorSpecs) {
            const importUrl = resolvedMods.moduleSwaps.has(spec.errUrl)
              ? `${spec.errUrl}?pdd_noswap=${noswapToken}`
              : spec.errUrl;
            let errMod = importedErrorMods.get(importUrl);
            if (!errMod) {
              errMod = await import(importUrl);
              importedErrorMods.set(importUrl, errMod);
            }
            const ErrorClass = errMod?.[spec.errExport] ?? errMod?.default?.[spec.errExport];
            requireFrame(typeof ErrorClass === 'function');
            if (!promptErrorClasses.has(spec.promptPath)) {
              promptErrorClasses.set(spec.promptPath, []);
            }
            promptErrorClasses.get(spec.promptPath).push([ErrorClass, spec.code]);
            if (!promptErrorByCode.has(spec.promptPath)) {
              promptErrorByCode.set(spec.promptPath, new Map());
            }
            promptErrorByCode.get(spec.promptPath).set(spec.code, ErrorClass);
          }
          await ensureModule();
        } catch (err) {
          if (hashViolation || (err instanceof ProtocolError && err.code === 'door-hash-mismatch')) {
            await send({ v: version, error: { code: 'door-hash-mismatch' } });
            return;
          }
          throw err;
        }
        if (hashViolation) {
          await send({ v: version, error: { code: 'door-hash-mismatch' } });
          return;
        }
        await send({ v: version, setup_ok: true });
        continue;
      }

      await answer(frame);
      if (hashViolation) return;
    }
  } finally {
    delete globalThis[bridgeSym];
    if (typeof restoreFixedClock === 'function') {
      restoreFixedClock();
    }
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
