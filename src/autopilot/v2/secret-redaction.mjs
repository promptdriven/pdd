// Prompt: prompts/autopilot-v2/secret-redaction.prompt.md

import { types } from 'node:util';
import { redactSecrets, rememberSecrets } from '../../secret-redaction.mjs';

export const FAIL_CLOSED_REDACTED = '[redaction-failed: output suppressed]';

const ENV_SECRET_KEY_RE = /token|secret|password|passwd|credential|authorization|cookie|api[_-]?key|_key$|webhook|private[_-]?key|signing[_-]?key|access[_-]?key|dsn/i;
const TOKEN_COUNT_KEY_RE = /(?:^|[_-])(?:tokens|token[_-]?count)$/i;
const TRIVIAL_VALUE_RE = /^(?:0|1|true|false|yes|no)$/i;
const ESC = String.fromCharCode(0x1b);
const ANSI_CSI_RE = new RegExp(`${ESC}\\[[0-9:;<=>?]*[ -/]*[@-~]`, 'g');
const ANSI_OSC_RE = new RegExp(`${ESC}\\][^\\x07\\x1b\\r\\n]*(?:\\x07|${ESC}\\\\)`, 'g');
const SLACK_WEBHOOK_RE = /https?:\/\/hooks\.slack(?:-gov)?\.com(?::\d+)?\/(?:services|workflows|triggers)\/[^\s"'<>)\]]+/gi;
const DISCORD_WEBHOOK_RE = /https?:\/\/(?:(?:canary|ptb)\.)?discord(?:app)?\.com(?::\d+)?\/api\/(?:v\d+\/)?webhooks\/[^\s"'<>)\]]+/gi;
const CREDENTIAL_URL_RE = /(?<![a-z0-9+.-])([a-z][a-z0-9+.-]{0,31}:\/\/)[^\s/@"'<>:]*:[^\s/@"'<>]*@/gi;
const URL_FRAGMENT_RE = /#[^\s"'<>]+/g;
const FRAGMENT_SECRET_RE = /([#&][A-Za-z0-9_-]{0,40}(?:access_token|refresh_token|id_token|token|api[_-]?key|secret|password|auth)=)[^&#\s"'<>]+/gi;
const PREFIXED_SECRET_KV_RE = /(?<![A-Za-z0-9_])((?:[A-Za-z0-9_][A-Za-z0-9_-]{0,63})?_(?:token|secret|password|passwd|credential|cookie|auth|(?:api|private|signing|access|secret|encryption|master|auth|session|webhook)[_-]key)|(?:api|private|signing|access|secret|encryption|master|auth|session|webhook)[_-]key)["']?\s*[:=]\s*(?:"(?:\\.|[^"\\])*(?:"|\\?$)|'(?:\\.|[^'\\])*(?:'|\\?$)|[^\s,;&"'<>]+)/gi;
const GITHUB_TOKEN_RE = /(?<![A-Za-z0-9])(?:gh[pousr]_|github_pat_)[A-Za-z0-9_]+/g;
const SLACK_TOKEN_RE = /(?<![A-Za-z0-9])xox[baprs]-[A-Za-z0-9-]{10,}(?![A-Za-z0-9])/g;
const AWS_ACCESS_KEY_RE = /(?<![A-Za-z0-9])(?:AKIA|ASIA)[0-9A-Z]{16}(?![A-Za-z0-9])/g;
const BIDI_OVERRIDE_RE = /[\u202a-\u202e\u2066-\u2069]/g;
const MAX_JSON_DEPTH = 32;

const isRegistrableSecret = v => typeof v === 'string' && v.trim().length >= 4 && !TRIVIAL_VALUE_RE.test(v.trim());
const isBinaryOrUrl = v => v instanceof URL || Buffer.isBuffer(v) || ArrayBuffer.isView(v) || types.isAnyArrayBuffer(v);
const unwrapBoxed = v => (types.isStringObject(v) ? String.prototype.valueOf.call(v) : types.isNumberObject(v) ? Number.prototype.valueOf.call(v) : types.isBooleanObject(v) ? Boolean.prototype.valueOf.call(v) : types.isBigIntObject(v) ? BigInt.prototype.valueOf.call(v) : types.isSymbolObject(v) ? Symbol.prototype.valueOf.call(v) : v);

function collectSafeRedactorSecrets(env, extraSecrets = []) {
  const collected = [];
  if (env && typeof env === 'object') for (const [key, value] of Object.entries(env)) if (ENV_SECRET_KEY_RE.test(key) && isRegistrableSecret(value) && !(TOKEN_COUNT_KEY_RE.test(key) && /^\d+$/.test(value.trim()))) collected.push(value);
  if (Array.isArray(extraSecrets)) for (const value of extraSecrets) if (isRegistrableSecret(value)) collected.push(value);
  return [...new Set(collected)];
}
function stripUnsafeControlChars(text) {
  let out = '';
  for (let i = 0; i < text.length; i += 1) { const c = text.charCodeAt(i); if (c === 0x09 || c === 0x0a || (c >= 0x20 && c !== 0x7f && (c < 0x80 || c > 0x9f))) out += text[i]; }
  return out.replace(BIDI_OVERRIDE_RE, '');
}
function redactStrict(value, extraSecrets, redactor) {
  if (value === null || value === undefined) return '';
  let out = redactor(stripUnsafeControlChars((typeof value === 'string' ? value : String(value)).replace(ANSI_CSI_RE, '').replace(ANSI_OSC_RE, '').replace(/\r\n/g, '\n')), collectSafeRedactorSecrets(process.env, extraSecrets));
  if (typeof out !== 'string') throw new TypeError('Redactor must return a string');
  out = out.replace(SLACK_WEBHOOK_RE, '[redacted]').replace(DISCORD_WEBHOOK_RE, '[redacted]').replace(CREDENTIAL_URL_RE, '$1[redacted]@').replace(URL_FRAGMENT_RE, frag => frag.replace(FRAGMENT_SECRET_RE, '$1[redacted]')).replace(PREFIXED_SECRET_KV_RE, '$1=[redacted]').replace(GITHUB_TOKEN_RE, '[redacted]').replace(SLACK_TOKEN_RE, '[redacted]').replace(AWS_ACCESS_KEY_RE, '[redacted]');
  return stripUnsafeControlChars(out);
}

function redactBinaryOrUrl(val, extraSecrets, redactor) {
  if (val instanceof URL) return redactStrict(val.href, extraSecrets, redactor);
  if (Buffer.isBuffer(val) || ArrayBuffer.isView(val)) {
    return redactStrict(Buffer.from(val.buffer, val.byteOffset, val.byteLength).toString('utf8'), extraSecrets, redactor);
  }
  return redactStrict(Buffer.from(val).toString('utf8'), extraSecrets, redactor);
}

function sanitizeSecretArray(arr, seen, depth, allowFiniteNum, extraSecrets, redactor) {
  if (depth > MAX_JSON_DEPTH) throw new RangeError('Maximum JSON depth exceeded');
  if (seen.has(arr)) throw new TypeError('Circular reference detected');
  seen.add(arr);
  try {
    return arr.map((rawItem) => {
      const item = unwrapBoxed(rawItem);
      if (item === null || item === undefined || typeof item === 'function' || typeof item === 'symbol') return null;
      if (typeof item === 'bigint') throw new TypeError('BigInt is not JSON-serializable');
      if (typeof item === 'number' && Number.isFinite(item) && allowFiniteNum) return item;
      if (typeof item !== 'object' || isBinaryOrUrl(item)) return '[redacted]';
      if (Array.isArray(item)) return sanitizeSecretArray(item, seen, depth + 1, allowFiniteNum, extraSecrets, redactor);
      return sanitizeJsonValue(item, seen, depth + 1, extraSecrets, redactor);
    });
  } finally {
    seen.delete(arr);
  }
}

function sanitizeJsonValue(rawVal, seen, depth, extraSecrets, redactor) {
  if (depth > MAX_JSON_DEPTH) throw new RangeError('Maximum JSON depth exceeded');
  const val = unwrapBoxed(rawVal);
  if (val === null || typeof val === 'boolean') return val;
  if (typeof val === 'string') return redactStrict(val, extraSecrets, redactor);
  if (typeof val === 'number') return Number.isFinite(val) ? val : null;
  if (typeof val === 'bigint') throw new TypeError('BigInt is not JSON-serializable');
  if (val === undefined || typeof val === 'function' || typeof val === 'symbol') return null;
  if (val instanceof Date) return Number.isNaN(val.getTime()) ? null : val.toISOString();
  if (isBinaryOrUrl(val)) return redactBinaryOrUrl(val, extraSecrets, redactor);
  if (typeof val !== 'object') return null;
  if (seen.has(val)) throw new TypeError('Circular reference detected');
  seen.add(val);
  try {
    if (val instanceof Error) {
      const errObj = { name: redactStrict(val.name, extraSecrets, redactor), message: redactStrict(val.message, extraSecrets, redactor) };
      if (val.code !== undefined) errObj.code = redactStrict(String(val.code), extraSecrets, redactor);
      return errObj;
    }
    if (Array.isArray(val)) return val.map(item => sanitizeJsonValue(item, seen, depth + 1, extraSecrets, redactor));
    const out = {};
    for (const key of Object.keys(val)) {
      const entryVal = unwrapBoxed(val[key]);
      if (entryVal === undefined || typeof entryVal === 'function' || typeof entryVal === 'symbol') continue;
      if (typeof entryVal === 'bigint') throw new TypeError('BigInt is not JSON-serializable');
      const safeKey = redactStrict(key, extraSecrets, redactor);
      if (ENV_SECRET_KEY_RE.test(key)) {
        const isCount = TOKEN_COUNT_KEY_RE.test(key);
        if (typeof entryVal === 'number' && Number.isFinite(entryVal) && isCount) out[safeKey] = entryVal;
        else if (entryVal === null) out[safeKey] = null;
        else if (typeof entryVal !== 'object' || isBinaryOrUrl(entryVal)) out[safeKey] = '[redacted]';
        else if (Array.isArray(entryVal)) out[safeKey] = sanitizeSecretArray(entryVal, seen, depth + 1, isCount, extraSecrets, redactor);
        else out[safeKey] = sanitizeJsonValue(entryVal, seen, depth + 1, extraSecrets, redactor);
      } else {
        out[safeKey] = sanitizeJsonValue(entryVal, seen, depth + 1, extraSecrets, redactor);
      }
    }
    return out;
  } finally {
    seen.delete(val);
  }
}

export function registerEnvSecrets(env = process.env, extraSecrets = []) {
  const unique = collectSafeRedactorSecrets(env, extraSecrets);
  if (unique.length > 0) rememberSecrets(...unique);
  return unique.length;
}
export function redactOutbound(text, extraSecrets = [], options = {}) {
  try { return redactStrict(text, extraSecrets, options?.redactor ?? redactSecrets); } catch { return FAIL_CLOSED_REDACTED; }
}
export function redactJsonLine(obj, extraSecrets = [], options = {}) {
  try { return JSON.stringify(sanitizeJsonValue(obj, new WeakSet(), 0, extraSecrets, options?.redactor ?? redactSecrets)).replace(/\u2028/g, '\\u2028').replace(/\u2029/g, '\\u2029'); }
  catch { return JSON.stringify({ redacted: true, error: FAIL_CLOSED_REDACTED }); }
}
