// Prompt: prompts/cli/code-checks.prompt.md

import { isDeepStrictEqual } from 'node:util';
import { exactValue, parseScenarioJson } from '../runtime-seam.mjs';

export const SUPPORTED_CHECK_OPS = Object.freeze([
  'equals',
  'not_equals',
  'one_of',
  'all_in',
  'contains',
  'not_contains',
  'equals_ignore_case',
  'exists',
  'count',
  'at_least',
  'at_most',
  'lt',
  'lte',
  'gt',
  'gte',
  'integer_relation',
]);

const SUPPORTED_OP_SET = new Set(SUPPORTED_CHECK_OPS);
const SUPPORTED_TARGETS = new Set(['result', 'world', 'calls', 'error', 'input']);
const CANONICAL_ARRAY_INDEX_RE = /^(?:0|[1-9][0-9]*)$/;
const EXACT_INT_STR_RE = /^-?(?:0|[1-9][0-9]*)$/;

const isPlainObject = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const isValidPointer = pointer => typeof pointer === 'string' && (pointer === '' || (pointer.startsWith('/') && !/~(?:[^01]|$)/.test(pointer)));
const codePointLength = text => [...text].length;
const casefoldUnicode = text => text.replaceAll('ß', 'ss').replaceAll('ẞ', 'ss').toLowerCase();

export function resolveJsonPointer(root, pointer) {
  if (!isValidPointer(pointer)) return { found: false, invalid: true };
  if (root === undefined) return { found: false, missing: true };
  if (pointer === '') return { found: true, value: root };
  const tokens = pointer.slice(1).split('/').map(t => t.replaceAll('~1', '/').replaceAll('~0', '~'));
  let cur = root;
  for (const token of tokens) {
    if (Array.isArray(cur)) {
      if (!CANONICAL_ARRAY_INDEX_RE.test(token)) return { found: false, missing: true };
      const idx = Number(token);
      if (!Number.isSafeInteger(idx) || idx < 0 || idx >= cur.length) return { found: false, missing: true };
      cur = cur[idx];
    } else if (isPlainObject(cur)) {
      if (!Object.hasOwn(cur, token)) return { found: false, missing: true };
      cur = cur[token];
    } else {
      return { found: false, missing: true };
    }
  }
  return { found: true, value: cur };
}

function findDuplicateJsonKey(text) {
  let i = 0;
  const n = text.length;
  const skipWs = () => {
    while (i < n && (text[i] === ' ' || text[i] === '\t' || text[i] === '\r' || text[i] === '\n')) i++;
  };
  const readString = () => {
    const start = i;
    i++; // opening quote
    while (i < n) {
      const ch = text[i++];
      if (ch === '\\') {
        if (i >= n) return null;
        i++;
      } else if (ch === '"') {
        try {
          return JSON.parse(text.slice(start, i));
        } catch {
          return null;
        }
      }
    }
    return null;
  };
  const scanValue = () => {
    skipWs();
    if (i >= n) return null;
    const ch = text[i];
    if (ch === '{') {
      i++;
      skipWs();
      const seen = new Set();
      if (i < n && text[i] === '}') {
        i++;
        return null;
      }
      while (i < n) {
        skipWs();
        if (text[i] !== '"') return null;
        const key = readString();
        if (key === null) return null;
        if (seen.has(key)) return key;
        seen.add(key);
        skipWs();
        if (text[i] !== ':') return null;
        i++;
        const dup = scanValue();
        if (dup !== null) return dup;
        skipWs();
        if (text[i] === ',') {
          i++;
          continue;
        }
        if (text[i] === '}') {
          i++;
          return null;
        }
        return null;
      }
      return null;
    }
    if (ch === '[') {
      i++;
      skipWs();
      if (i < n && text[i] === ']') {
        i++;
        return null;
      }
      while (i < n) {
        const dup = scanValue();
        if (dup !== null) return dup;
        skipWs();
        if (text[i] === ',') {
          i++;
          continue;
        }
        if (text[i] === ']') {
          i++;
          return null;
        }
        return null;
      }
      return null;
    }
    if (ch === '"') {
      readString();
      return null;
    }
    while (i < n && !' \t\r\n,]}'.includes(text[i])) i++;
    return null;
  };
  return scanValue();
}

export function parseStrictScenarioJson(text) {
  if (typeof text !== 'string') return { ok: false, reason: 'JSON source is not a string.' };
  let value;
  try {
    value = parseScenarioJson(text);
  } catch (err) {
    return { ok: false, reason: err?.message ?? 'Invalid JSON.' };
  }
  const dup = findDuplicateJsonKey(text);
  if (dup !== null) return { ok: false, reason: `Duplicate JSON key "${dup}".` };
  return { ok: true, value };
}

export function resolveStepInputRefs(input, priorStepResults) {
  if (isPlainObject(input) && Object.hasOwn(input, '$step_result')) {
    return { ok: false, reason: 'Root step input cannot be a $step_result reference.' };
  }
  const visit = node => {
    if (Array.isArray(node)) {
      const out = [];
      for (const item of node) {
        const res = visit(item);
        if (!res.ok) return res;
        out.push(res.value);
      }
      return { ok: true, value: out };
    }
    if (isPlainObject(node)) {
      const keys = Object.keys(node);
      if (keys.length === 1 && keys[0] === '$step_result') {
        const ref = node.$step_result;
        if (!isPlainObject(ref) || typeof ref.step_id !== 'string' || !isValidPointer(ref.path ?? '')) {
          return { ok: false, reason: 'Malformed $step_result reference.' };
        }
        const prior = priorStepResults.get(ref.step_id);
        if (!prior || prior.error || prior.not_run) {
          return { ok: false, reason: `Referenced prior step "${ref.step_id}" did not produce a result.` };
        }
        const resolved = resolveJsonPointer(prior.result, ref.path ?? '');
        if (!resolved.found) {
          return { ok: false, reason: `Referenced $step_result pointer "${ref.path ?? ''}" is missing on step "${ref.step_id}".` };
        }
        return { ok: true, value: resolved.value };
      }
      const out = {};
      for (const key of keys) {
        const res = visit(node[key]);
        if (!res.ok) return res;
        out[key] = res.value;
      }
      return { ok: true, value: out };
    }
    return { ok: true, value: node };
  };
  return visit(input);
}

export function checkSupportError(check) {
  if (!isPlainObject(check)) return 'A check is unsupported.';
  if (Object.hasOwn(check, 'html') && check.html !== undefined) {
    return 'HTML DOM checks are not supported in local code mode.';
  }
  if (typeof check.target !== 'string' || !SUPPORTED_TARGETS.has(check.target)) {
    return 'A check is unsupported.';
  }
  if (typeof check.op !== 'string' || !SUPPORTED_OP_SET.has(check.op)) {
    return 'A check is unsupported.';
  }
  if (!isValidPointer(check.path)) return 'A check is unsupported.';
  return null;
}

function isExactInteger(value) {
  return typeof value === 'bigint' || (typeof value === 'number' && Number.isSafeInteger(value));
}

function toBigIntIfExact(value) {
  if (typeof value === 'bigint') return value;
  if (typeof value === 'number' && Number.isSafeInteger(value)) return BigInt(value);
  return null;
}

function compareExactNumbers(left, right) {
  if ((typeof left !== 'number' && typeof left !== 'bigint') || (typeof right !== 'number' && typeof right !== 'bigint')) {
    return null;
  }
  if ((typeof left === 'number' && !Number.isFinite(left)) || (typeof right === 'number' && !Number.isFinite(right))) {
    return null;
  }
  const lb = toBigIntIfExact(left);
  const rb = toBigIntIfExact(right);
  if (lb !== null && rb !== null) return lb < rb ? -1 : lb > rb ? 1 : 0;
  if (typeof left === 'bigint' && typeof right === 'number') {
    const floorB = BigInt(Math.floor(right));
    if (left < floorB) return -1;
    if (left > floorB) return 1;
    return right === Math.floor(right) ? 0 : -1;
  }
  if (typeof left === 'number' && typeof right === 'bigint') {
    const rev = compareExactNumbers(right, left);
    return rev === null ? null : -rev;
  }
  return left < right ? -1 : left > right ? 1 : 0;
}

function targetSource(target, observation) {
  if (target === 'result') {
    if (observation.hasError) return { unavailable: false, missing: true };
    return { unavailable: false, value: observation.result };
  }
  if (target === 'error') {
    if (!observation.hasError) return { unavailable: false, missing: true };
    return { unavailable: false, value: observation.error };
  }
  if (target === 'input') {
    return { unavailable: false, value: observation.input };
  }
  if (target === 'world') {
    if (!observation.worldAvailable) {
      return { unavailable: true, reason: 'Real-port mode has no world snapshot bridge.' };
    }
    return { unavailable: false, value: observation.world };
  }
  if (target === 'calls') {
    if (!observation.callsAvailable) {
      return { unavailable: true, reason: 'Real-port mode does not observe resource call counts.' };
    }
    return { unavailable: false, value: observation.calls };
  }
  return { unavailable: true, reason: `Unsupported check target "${String(target)}".` };
}

function readTargetValue(target, path, jsonPath, observation) {
  const src = targetSource(target, observation);
  if (src.unavailable) return { unavailable: true, reason: src.reason };
  if (src.missing) return { found: false, missing: true };
  const resolved = resolveJsonPointer(src.value, path);
  if (!resolved.found) return resolved;
  if (jsonPath === undefined) return resolved;
  if (typeof resolved.value !== 'string') return { found: false, invalidJson: true };
  const parsed = parseStrictScenarioJson(resolved.value);
  if (!parsed.ok) return { found: false, invalidJson: true };
  return resolveJsonPointer(parsed.value, jsonPath);
}

function extractRefSpec(check) {
  if (Object.hasOwn(check, 'ref_target') || Object.hasOwn(check, 'ref_path')) {
    return { target: check.ref_target, path: check.ref_path, jsonPath: check.ref_json_path };
  }
  if (isPlainObject(check.value) && (Object.hasOwn(check.value, 'ref_target') || Object.hasOwn(check.value, 'ref_path'))) {
    return { target: check.value.ref_target, path: check.value.ref_path, jsonPath: check.value.ref_json_path };
  }
  return null;
}

function measureValue(value, measure) {
  if (measure === 'length') {
    if (typeof value === 'string') return codePointLength(value);
    if (Array.isArray(value)) return value.length;
    if (isPlainObject(value)) return Object.keys(value).length;
    return null;
  }
  if (typeof value === 'bigint') return value;
  if (typeof value === 'number' && Number.isFinite(value)) return value;
  return null;
}

function countValue(value, target) {
  if (target === 'calls' && isPlainObject(value) && Object.values(value).every(v => isExactInteger(v))) {
    return Object.values(value).filter(v => (typeof v === 'bigint' ? v > 0n : v > 0)).length;
  }
  if (typeof value === 'string') return codePointLength(value);
  if (Array.isArray(value)) return value.length;
  if (isPlainObject(value)) return Object.keys(value).length;
  return null;
}

function evaluateIntegerRelation(value, relation, observation) {
  if (!isPlainObject(relation) || !['eq', 'le', 'ge'].includes(relation.compare)) {
    return { ok: false, unavailable: false };
  }
  const evalExpr = expr => {
    if (!isPlainObject(expr)) return { ok: false };
    if (Object.hasOwn(expr, 'integer')) {
      const raw = expr.integer;
      if (typeof raw === 'string' && EXACT_INT_STR_RE.test(raw)) return { ok: true, value: BigInt(raw) };
      const big = toBigIntIfExact(raw);
      if (big !== null) return { ok: true, value: big };
      return { ok: false };
    }
    if (Object.hasOwn(expr, 'ref_target')) {
      const ref = readTargetValue(expr.ref_target, expr.ref_path ?? '', expr.ref_json_path, observation);
      if (ref.unavailable) return { ok: false, unavailable: true, reason: ref.reason };
      if (!ref.found) return { ok: false };
      const big = toBigIntIfExact(ref.value);
      return big === null ? { ok: false } : { ok: true, value: big };
    }
    if (Object.hasOwn(expr, 'field')) {
      const field = resolveJsonPointer(value, expr.field);
      if (!field.found) return { ok: false };
      const big = toBigIntIfExact(field.value);
      return big === null ? { ok: false } : { ok: true, value: big };
    }
    if (Array.isArray(expr.sum)) {
      let total = 0n;
      for (const child of expr.sum) {
        const res = evalExpr(child);
        if (!res.ok) return res;
        total += res.value;
      }
      return { ok: true, value: total };
    }
    if (Array.isArray(expr.product)) {
      const terms = [];
      for (const child of expr.product) {
        const res = evalExpr(child);
        if (!res.ok) return res;
        terms.push(res.value);
      }
      return { ok: true, value: terms.reduce((acc, term) => acc * term, 1n) };
    }
    return { ok: false };
  };
  const left = evalExpr(relation.left);
  if (!left.ok) return left;
  const right = evalExpr(relation.right);
  if (!right.ok) return right;
  const passed = relation.compare === 'eq' ? left.value === right.value
    : relation.compare === 'le' ? left.value <= right.value
      : left.value >= right.value;
  return { ok: true, passed };
}

function buildCheckResult(check, { status, expected, actual, reason }) {
  return {
    criterion_id: check.criterion_id,
    ...(check.target !== 'result' ? { target: check.target } : {}),
    path: check.path,
    ...(check.json_path !== undefined ? { json_path: check.json_path } : {}),
    ...(check.op !== 'equals' ? { op: check.op } : {}),
    status,
    expected,
    ...(status !== 'not run' ? { actual } : {}),
    ...(reason ? { reason } : {}),
  };
}

export function evaluateCodeCheck(check, observation) {
  const unsupported = checkSupportError(check);
  if (unsupported) {
    return buildCheckResult(check, { status: 'not run', expected: check.value, reason: unsupported });
  }

  const resolved = readTargetValue(check.target, check.path, check.json_path, observation);
  if (resolved.unavailable) {
    return buildCheckResult(check, { status: 'not run', expected: check.value, reason: resolved.reason });
  }

  const op = check.op;
  const refSpec = extractRefSpec(check);
  let expected = op === 'exists' && !Object.hasOwn(check, 'value') ? true : check.value;
  let refResolved = null;
  if (refSpec && op !== 'integer_relation') {
    refResolved = readTargetValue(refSpec.target, refSpec.path, refSpec.jsonPath, observation);
    if (refResolved.unavailable) {
      return buildCheckResult(check, { status: 'not run', expected, reason: refResolved.reason });
    }
    if (refResolved.found) expected = refResolved.value;
  }

  const present = resolved.found === true;
  const invalidJson = resolved.invalidJson === true;
  const value = present ? resolved.value : undefined;
  const missingActual = invalidJson ? { invalid_json: true } : { missing: true };

  if (op === 'exists') {
    const passed = !invalidJson && present === Boolean(expected);
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected: Boolean(expected), actual: invalidJson ? { invalid_json: true } : present });
  }

  if (op === 'equals') {
    const hasExpected = !refSpec || refResolved?.found === true;
    const passed = present && hasExpected && isDeepStrictEqual(exactValue(value), exactValue(expected));
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'not_equals') {
    const hasExpected = !refSpec || refResolved?.found === true;
    const passed = present && hasExpected && !isDeepStrictEqual(exactValue(value), exactValue(expected));
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'one_of') {
    const passed = present && Array.isArray(expected) && expected.some(item => isDeepStrictEqual(exactValue(value), exactValue(item)));
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'all_in') {
    const passed = present && Array.isArray(value) && Array.isArray(expected)
      && value.every(item => expected.some(allowed => isDeepStrictEqual(exactValue(item), exactValue(allowed))));
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'contains') {
    const hasExpected = !refSpec || refResolved?.found === true;
    const passed = present && hasExpected && typeof value === 'string' && typeof expected === 'string' && value.includes(expected);
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'not_contains') {
    const hasExpected = !refSpec || refResolved?.found === true;
    const passed = present && hasExpected && typeof value === 'string' && typeof expected === 'string' && !value.includes(expected);
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'equals_ignore_case') {
    const hasExpected = !refSpec || refResolved?.found === true;
    const passed = present && hasExpected && typeof value === 'string' && typeof expected === 'string'
      && casefoldUnicode(value) === casefoldUnicode(expected);
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: present ? value : missingActual });
  }

  if (op === 'count') {
    const counted = present ? countValue(value, check.target) : null;
    const passed = counted !== null && isExactInteger(expected) && compareExactNumbers(counted, expected) === 0;
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: counted !== null ? counted : present ? value : missingActual });
  }

  if (op === 'at_least' || op === 'at_most' || op === 'lt' || op === 'lte' || op === 'gt' || op === 'gte') {
    const measure = check.measure ?? 'value';
    const measured = present ? measureValue(value, measure) : null;
    const bound = (!refSpec || refResolved?.found === true) ? (measure === 'length' && refSpec ? measureValue(expected, 'length') : expected) : null;
    const cmp = measured !== null && bound !== null ? compareExactNumbers(measured, bound) : null;
    const passed = cmp !== null && (
      (op === 'at_least' || op === 'gte') ? cmp >= 0
        : (op === 'at_most' || op === 'lte') ? cmp <= 0
          : op === 'gt' ? cmp > 0 : cmp < 0
    );
    return buildCheckResult(check, { status: passed ? 'passed' : 'failed', expected, actual: measured !== null ? measured : present ? value : missingActual });
  }

  if (op === 'integer_relation') {
    if (!present) {
      return buildCheckResult(check, { status: 'failed', expected, actual: missingActual });
    }
    const rel = evaluateIntegerRelation(value, expected, observation);
    if (rel.unavailable) {
      return buildCheckResult(check, { status: 'not run', expected, reason: rel.reason });
    }
    return buildCheckResult(check, { status: rel.ok && rel.passed ? 'passed' : 'failed', expected, actual: value });
  }

  return buildCheckResult(check, { status: 'not run', expected, reason: 'A check is unsupported.' });
}
