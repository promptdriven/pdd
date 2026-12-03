// Prompt: prompts/autopilot/workflow-loader.prompt.md

import { execFileSync } from 'node:child_process';
import { closeSync, constants, fstatSync, lstatSync, mkdirSync, openSync, readFileSync, realpathSync, writeSync } from 'node:fs';
import { basename, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

export const PLAYBOOK_NAMES = Object.freeze([
  'WORKFLOW.md', 'BACKLOG-PLANNER.md', 'ISSUE-CLASSIFIER.md', 'ISSUE-BEEFER.md',
  'SOLVE.md', 'BREAK-IT.md', 'REVIEW.md', 'LAND.md', 'INVESTIGATE.md',
]);
export const IMMUTABLE_PROTECTED_PATHS = Object.freeze([
  '.github/workflows/**', '.github/actions/**', 'CODEOWNERS', '.github/CODEOWNERS',
  'docs/CODEOWNERS', 'WORKFLOW.md', '.pdd/autopilot/**', 'pdd.json',
  'package.json', 'pyproject.toml', 'Cargo.toml', 'go.mod', 'Gemfile',
  'pom.xml', 'build.gradle', 'build.gradle.kts', 'Makefile',
]);

const PLAYBOOK_SET = new Set(PLAYBOOK_NAMES);
const FORBIDDEN_KEYS = new Set(['__proto__', 'constructor', 'prototype', '<<']);
const TOP_KEYS = new Set([
  'mode', 'allow_same_family_in_observe', 'base', 'label', 'require_label', 'exclude_labels', 'max_concurrent', 'max_triage_per_tick', 'max_turns', 'timeout_minutes',
  'max_cost_usd', 'max_repair_rounds', 'verify_command', 'merge_strategy', 'trusted_users', 'protected_paths', 'hooks', 'metrics', 'resources', 'providers',
]);
const HOOK_KEYS = new Set(['after_create', 'before_remove']);
const METRICS_KEYS = new Set(['timezone', 'day_start', 'window', 'days', 'weeks', 'by', 'scope']);
const RESOURCES_KEYS = new Set(['profile', 'max_parallel', 'min_free_ram_gb', 'min_free_disk_gb', 'max_cpu_load', 'quota_backoff_ms']);
const RESOURCE_PROFILES = new Set(['laptop', 'vm', 'custom']);
const METRICS_DAY_START_RE = /^([01]\d|2[0-3]):[0-5]\d$/;
const METRICS_WINDOW_RE = /^(?:today|yesterday|([1-9]\d{0,3})([hdw]))$/i;
const PROVIDER_KEYS = new Set(['family', 'cmd', 'read_only_cmd', 'prompt_via', 'model', 'account_pool']);
const ESC_MAP = { '\\': '\\', '"': '"', '/': '/', n: '\n', r: '\r', t: '\t', b: '\b', f: '\f', '0': '\0' };
const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}$/;
const IDENT_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/;
const NUM_RE = /^-?(?:0|[1-9]\d*)(?:\.\d+)?$/;
const MISSING_GIT_RE = /does not exist in|exists on disk, but not in|not a valid object name|invalid object name|unknown revision|not a git repository/i;
const MAX_YAML_DEPTH = 32;

export class WorkflowValidationError extends Error {
  constructor(message, { code = 'workflow_validation_error', field = null, cause } = {}) {
    super(message, cause !== undefined ? { cause } : undefined);
    this.name = 'WorkflowValidationError'; this.code = code; this.field = field;
  }
}

const fail = (msg, code = 'workflow_validation_error', field = null, cause) => { throw new WorkflowValidationError(msg, { code, field, cause }); };
const own = (obj, k) => (Object.hasOwn(obj, k) ? obj[k] : undefined);
function isPlainObj(v) {
  if (v === null || typeof v !== 'object' || Array.isArray(v)) return false;
  const proto = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
}
const isSeqLine = s => s === '-' || s.startsWith('- ');
const hasCtrl = s => [...s].some(c => { const n = c.charCodeAt(0); return n < 0x20 || n === 0x7f; });
const checkKeys = (obj, allowed, p = '') => { for (const k of Object.keys(obj)) if (!allowed.has(k)) fail(`Unknown key "${p}${k}"`, 'unknown_key', `${p}${k}`); };
const reqInt = (v, min, max, f) => (Number.isInteger(v) && v >= min && v <= max ? (v === 0 ? 0 : v) : fail(`${f} must be int ${min}..${max}`, 'invalid_field', f));
const deepFreeze = v => { if (v && typeof v === 'object') { Object.freeze(v); Object.values(v).forEach(deepFreeze); } return v; };

function readQuoted(s, start, lineNo) {
  const q = s[start]; let out = '';
  for (let i = start + 1; i < s.length; i += 1) {
    const ch = s[i];
    if (q === '"') {
      if (ch === '"') return { value: out, end: i + 1 };
      if (ch === '\\') {
        const esc = s[++i];
        if (esc === undefined) fail(`Line ${lineNo}: unclosed escape`, 'yaml_syntax');
        if (Object.hasOwn(ESC_MAP, esc)) out += ESC_MAP[esc];
        else if (esc === 'u' && /^[0-9a-fA-F]{4}$/.test(s.slice(i + 1, i + 5))) { out += String.fromCharCode(Number.parseInt(s.slice(i + 1, i + 5), 16)); i += 4; }
        else fail(`Line ${lineNo}: invalid escape "\\${esc}"`, 'yaml_syntax');
      } else out += ch;
    } else if (ch === "'") {
      if (s[i + 1] === "'") { out += "'"; i += 1; } else return { value: out, end: i + 1 };
    } else out += ch;
  }
  fail(`Line ${lineNo}: unclosed quote`, 'yaml_syntax');
}

function stripInlineComment(line, lineNo) {
  for (let i = 0; i < line.length; i += 1) {
    const ch = line[i];
    if ((ch === '"' || ch === "'") && (i === 0 || /[\s:[\]{},-]/.test(line[i - 1]))) i = readQuoted(line, i, lineNo).end - 1;
    else if (ch === '#' && (i === 0 || line[i - 1] === ' ' || line[i - 1] === '\t')) return line.slice(0, i);
  }
  return line;
}

function splitKeyValue(content, lineNo) {
  let key, rest;
  if (content[0] === '"' || content[0] === "'") {
    const q = readQuoted(content, 0, lineNo); const tail = content.slice(q.end);
    if (!tail.startsWith(':') || (tail.length > 1 && tail[1] !== ' ' && tail[1] !== '\t')) fail(`Line ${lineNo}: expected ":" after quoted key`, 'yaml_syntax');
    key = q.value; rest = tail.slice(1).trim();
  } else {
    const m = /^([A-Za-z0-9_.-]+):(?:([ \t]+.*)|$)/.exec(content);
    if (!m) fail(`Line ${lineNo}: invalid YAML mapping entry`, 'yaml_syntax');
    key = m[1]; rest = (m[2] ?? '').trim();
  }
  if (!key || FORBIDDEN_KEYS.has(key)) fail(`Line ${lineNo}: forbidden YAML key "${key}"`, 'yaml_syntax', key || null);
  return { key, rest };
}

function scanFlow(s, openCh, closeCh, lineNo, depth) {
  if (depth > MAX_YAML_DEPTH) fail(`Line ${lineNo}: maximum YAML nesting depth exceeded`, 'yaml_syntax');
  let bDepth = 0, cDepth = 0, start = 1; const parts = [];
  for (let i = 0; i < s.length; i += 1) {
    const ch = s[i];
    if (ch === '"' || ch === "'") { i = readQuoted(s, i, lineNo).end - 1; continue; }
    if (ch === '[') bDepth += 1; else if (ch === ']') bDepth -= 1; else if (ch === '{') cDepth += 1; else if (ch === '}') cDepth -= 1;
    if (bDepth < 0 || cDepth < 0) fail(`Line ${lineNo}: unmatched "${ch}"`, 'yaml_syntax');
    if (bDepth + cDepth + depth > MAX_YAML_DEPTH) fail(`Line ${lineNo}: maximum YAML nesting depth exceeded`, 'yaml_syntax');
    if (i > 0 && ch === closeCh && bDepth === 0 && cDepth === 0) {
      if (s.slice(i + 1).trim() !== '') fail(`Line ${lineNo}: trailing text after "${closeCh}"`, 'yaml_syntax');
      const tail = s.slice(start, i).trim();
      if (parts.length > 0 && !tail) fail(`Line ${lineNo}: trailing comma in flow collection`, 'yaml_syntax');
      if (tail) parts.push(tail);
      return parts;
    }
    if (ch === ',' && ((openCh === '[' && bDepth === 1 && cDepth === 0) || (openCh === '{' && cDepth === 1 && bDepth === 0))) {
      const seg = s.slice(start, i).trim();
      if (!seg) fail(`Line ${lineNo}: empty flow collection element`, 'yaml_syntax');
      parts.push(seg); start = i + 1;
    }
  }
  fail(`Line ${lineNo}: unclosed "${openCh}"`, 'yaml_syntax');
}

function parseValue(raw, lineNo, depth = 0) {
  if (depth > MAX_YAML_DEPTH) fail(`Line ${lineNo}: maximum YAML nesting depth exceeded`, 'yaml_syntax');
  const s = raw.trim();
  if (!s) fail(`Line ${lineNo}: empty YAML value`, 'yaml_syntax');
  if (/^[&*!%@`|>]/.test(s) || /^[-?](?:\s|$)/.test(s)) fail(`Line ${lineNo}: unsupported YAML syntax "${s[0]}"`, 'yaml_syntax');
  if (s[0] === '"' || s[0] === "'") {
    const q = readQuoted(s, 0, lineNo);
    if (s.slice(q.end).trim() !== '') fail(`Line ${lineNo}: trailing text after quoted string`, 'yaml_syntax');
    return q.value;
  }
  if (s[0] === '[') return scanFlow(s, '[', ']', lineNo, depth).map(el => parseValue(el, lineNo, depth + 1));
  if (s[0] === '{') {
    const obj = {};
    for (const item of scanFlow(s, '{', '}', lineNo, depth)) {
      const { key, rest } = splitKeyValue(item, lineNo);
      if (!rest) fail(`Line ${lineNo}: missing value for "${key}"`, 'yaml_syntax', key);
      if (Object.hasOwn(obj, key)) fail(`Line ${lineNo}: duplicate YAML key "${key}"`, 'yaml_syntax', key);
      obj[key] = parseValue(rest, lineNo, depth + 1);
    }
    return obj;
  }
  if (s[0] === ']' || s[0] === '}' || /:(?:\s|$)/.test(s) || s.includes('"') || s.includes("'")) fail(`Line ${lineNo}: malformed unquoted scalar`, 'yaml_syntax');
  if (s === 'true' || s === 'false') return s === 'true';
  if (s === 'null' || s === '~') return null;
  if (NUM_RE.test(s)) { const n = Number(s); if (Number.isFinite(n)) return n === 0 ? 0 : n; }
  return s;
}

function parseBlock(entries, startIdx, indent, isArr, allowSiblingMap = false, depth = 0) {
  if (depth > MAX_YAML_DEPTH) fail(`Line ${entries[startIdx]?.lineNo ?? 1}: maximum YAML nesting depth exceeded`, 'yaml_syntax');
  const out = isArr ? [] : {}; let idx = startIdx;
  while (idx < entries.length) {
    const cur = entries[idx];
    if (cur.indent < indent) break;
    if (cur.indent > indent) fail(`Line ${cur.lineNo}: unexpected indentation`, 'yaml_syntax');
    if (isArr && !isSeqLine(cur.content)) { if (allowSiblingMap) break; fail(`Line ${cur.lineNo}: expected "- "`, 'yaml_syntax'); }
    if (!isArr && isSeqLine(cur.content)) fail(`Line ${cur.lineNo}: unexpected sequence item inside mapping`, 'yaml_syntax');
    const parsed = isArr ? { key: null, rest: cur.content.slice(1).trim() } : splitKeyValue(cur.content, cur.lineNo);
    if (!isArr && Object.hasOwn(out, parsed.key)) fail(`Line ${cur.lineNo}: duplicate YAML key "${parsed.key}"`, 'yaml_syntax', parsed.key);
    idx += 1;
    let val;
    if (parsed.rest !== '') {
      val = parseValue(parsed.rest, cur.lineNo, depth + 1);
      if (idx < entries.length && entries[idx].indent > indent) fail(`Line ${entries[idx].lineNo}: unexpected indentation after value`, 'yaml_syntax');
    } else if (idx < entries.length && entries[idx].indent > indent) {
      [val, idx] = parseBlock(entries, idx, entries[idx].indent, isSeqLine(entries[idx].content), false, depth + 1);
    } else if (!isArr && idx < entries.length && entries[idx].indent === indent && isSeqLine(entries[idx].content)) {
      [val, idx] = parseBlock(entries, idx, indent, true, true, depth + 1);
    } else if (isArr) fail(`Line ${cur.lineNo}: empty sequence item is not allowed`, 'yaml_syntax');
    else val = null;
    if (isArr) out.push(val); else out[parsed.key] = val;
  }
  return [out, idx];
}

export function parseYamlFrontmatter(markdownText) {
  if (typeof markdownText !== 'string') fail('Frontmatter input must be a string', 'yaml_syntax');
  const lines = markdownText.replace(/\r\n?/g, '\n').split('\n');
  if (lines[0] !== '---') fail('Missing opening "---" YAML frontmatter delimiter on line 1', 'yaml_syntax');
  const closeIdx = lines.findIndex((line, i) => i > 0 && (line === '---' || line.trim() === '...'));
  if (closeIdx < 0 || lines[closeIdx] !== '---') fail('Missing closing "---" or disallowed "..." marker', 'yaml_syntax');
  const entries = [];
  for (let i = 1; i < closeIdx; i += 1) {
    const raw = lines[i], lineNo = i + 1;
    if (/^[ ]*\t/.test(raw)) fail(`Line ${lineNo}: tabs are not allowed for indentation`, 'yaml_syntax');
    const stripped = stripInlineComment(raw, lineNo), content = stripped.trim();
    if (!content) continue;
    if (content === '...') fail(`Line ${lineNo}: YAML document marker "..." is not allowed`, 'yaml_syntax');
    entries.push({ lineNo, indent: stripped.length - stripped.trimStart().length, content });
  }
  const body = lines.slice(closeIdx + 1).join('\n');
  if (entries.length === 0) return { frontmatter: {}, body };
  if (entries[0].indent !== 0 || isSeqLine(entries[0].content)) fail(`Line ${entries[0].lineNo}: YAML root must be a column-0 mapping`, 'yaml_syntax');
  const [frontmatter, nextIdx] = parseBlock(entries, 0, 0, false);
  if (nextIdx !== entries.length) fail(`Line ${entries[nextIdx].lineNo}: unexpected trailing YAML content`, 'yaml_syntax');
  return { frontmatter, body };
}

function isValidBranchRef(ref) {
  if (typeof ref !== 'string' || !/^[A-Za-z0-9_][A-Za-z0-9._/+-]{0,199}$/.test(ref)) return false;
  if (ref === 'HEAD' || ref.startsWith('refs/') || /\/$|\.$|\/\/|\.\./.test(ref)) return false;
  return ref.split('/').every(seg => seg.length > 0 && !seg.startsWith('.') && !seg.endsWith('.lock'));
}

function validateArgv(argv, field) {
  if (!Array.isArray(argv) || argv.length === 0) fail(`${field} must be a non-empty string array`, 'invalid_field', field);
  argv.forEach((a, i) => { if (typeof a !== 'string' || hasCtrl(a) || (i === 0 && (!a || /\s/.test(a)))) fail(`${field}[${i}] is invalid`, 'invalid_field', field); });
  return [...argv];
}

const normalizeExe = arg => basename(arg.replace(/\\/g, '/')).toLowerCase().replace(/\.(?:exe|cmd|bat)$/, '');
const ENV_LONG_1_RE = /^--(?:ignore-environment|null|debug|list-signal-handling|(?:default|ignore|block)-signal(?:=.*)?|(?:unset|chdir|argv0)=.*)$/;
const ENV_LONG_VAL_RE = /^--(?:unset|chdir|argv0)$/;
const ENV_SHORT_RE = /^-[i0v]*(?:([uCPUaS])(.*))?$/;
const MAX_ENV_SPLITS = 16;

function splitEnvString(str) {
  const out = []; let cur = '', inTok = false, quote = '';
  for (let i = 0; i < str.length; i += 1) {
    const ch = str[i], next = str[i + 1];
    if (quote) {
      if (ch === quote) quote = '';
      else if (ch === '\\' && (next === quote || next === '\\')) cur += str[++i];
      else cur += ch;
    } else if (!inTok && ch === '#') break;
    else if (ch === '\\' && next === 'c') break;
    else if (ch === '\\' && next === '_') { if (inTok) { out.push(cur); cur = ''; inTok = false; } i += 1; }
    else if (ch === '\\' && (next === '"' || next === "'" || next === '\\' || next === '#' || next === ' ')) { cur += str[++i]; inTok = true; }
    else if (ch === '"' || ch === "'") { quote = ch; inTok = true; }
    else if (/\s/.test(ch)) { if (inTok) { out.push(cur); cur = ''; inTok = false; } }
    else { cur += ch; inTok = true; }
  }
  if (inTok) out.push(cur);
  return out;
}

export function unwrapEnvArgv(argv, field = null) {
  let queue = [...argv], idx = 0, splits = 0;
  const spliceSplit = (str) => {
    if ((splits += 1) > MAX_ENV_SPLITS) fail(`${field || 'provider command'} exceeds env split-string limit`, 'invalid_field', field);
    if (str !== undefined) { queue = [...splitEnvString(str), ...queue.slice(idx)]; idx = 0; }
  };
  while (idx < queue.length) {
    const exe = normalizeExe(queue[idx]);
    if (exe !== 'env') return { exe, effectiveArgv: idx === 0 ? queue : queue.slice(idx), cmdStart: splits === 0 ? idx : 0 };
    idx += 1; let pastOpts = false, sawVar = false;
    while (idx < queue.length) {
      const tok = queue[idx];
      if (!pastOpts && tok === '--') { pastOpts = true; idx += 1; continue; }
      if (!pastOpts && !sawVar) {
        if (tok === '-' || ENV_LONG_1_RE.test(tok)) { idx += 1; continue; }
        if (ENV_LONG_VAL_RE.test(tok)) { idx += 2; continue; }
        if (tok === '--split-string' || tok.startsWith('--split-string=')) { idx += 1; spliceSplit(tok.length > 14 ? tok.slice(15) : queue[idx++]); continue; }
        const sm = tok.length > 1 ? ENV_SHORT_RE.exec(tok) : null;
        if (sm) { idx += 1; if (sm[1] === 'S') spliceSplit(sm[2] || queue[idx++]); else if (sm[1] && !sm[2]) idx += 1; continue; }
      }
      if (tok.indexOf('=') > 0 && (pastOpts || sawVar || !tok.startsWith('-'))) { sawVar = true; idx += 1; continue; }
      break;
    }
  }
  return { exe: '', effectiveArgv: [], cmdStart: 0 };
}

function validateProvider(name, raw) {
  const f = `providers.${name}`;
  if (!IDENT_RE.test(name) || FORBIDDEN_KEYS.has(name) || !isPlainObj(raw)) fail(`${f} must be a valid provider mapping`, 'invalid_field', f);
  checkKeys(raw, PROVIDER_KEYS, `${f}.`);
  const family = own(raw, 'family'), promptVia = own(raw, 'prompt_via');
  if (typeof family !== 'string' || !IDENT_RE.test(family)) fail(`${f}.family is invalid`, 'invalid_field', `${f}.family`);
  const cmd = validateArgv(own(raw, 'cmd'), `${f}.cmd`), readOnlyCmd = validateArgv(own(raw, 'read_only_cmd'), `${f}.read_only_cmd`);
  if (promptVia !== 'stdin' && promptVia !== 'file') fail(`${f}.prompt_via must be "stdin" or "file"`, 'invalid_field', `${f}.prompt_via`);
  if (promptVia === 'file') {
    for (const [argv, sub] of [[cmd, 'cmd'], [readOnlyCmd, 'read_only_cmd']]) {
      if (argv[0].includes('{prompt_file}') || !argv.slice(1).some(a => a.includes('{prompt_file}'))) {
        fail(`${f}.${sub} with prompt_via "file" requires "{prompt_file}" in argv[1..]`, 'invalid_field', `${f}.${sub}`);
      }
    }
  }
  for (const argv of [cmd, readOnlyCmd]) {
    const { exe, effectiveArgv } = unwrapEnvArgv(argv, f);
    if (!exe.trim() || effectiveArgv[0]?.includes('{prompt_file}')) fail(`${f} missing valid executable`, 'invalid_field', f);
    const lower = effectiveArgv.map(a => a.toLowerCase());
    const isAgy = name.toLowerCase() === 'agy' || exe === 'agy';
    const hasPlan = lower.some((a, i) => a === '--mode=plan' || (a === '--mode' && lower[i + 1] === 'plan'));
    const hasDisable = lower.some(a => a === '--disable-slash-commands' || a.startsWith('--disable-slash-commands='));
    if (isAgy && hasPlan && hasDisable) fail(`${f} must never combine "--mode plan" with "--disable-slash-commands"`, 'forbidden_agy_flags', f);
  }
  const rawModel = own(raw, 'model'), rawPool = own(raw, 'account_pool');
  const model = rawModel === undefined ? '' : rawModel, accountPool = rawPool === undefined ? '' : rawPool;
  if (typeof model !== 'string' || hasCtrl(model) || /\s/.test(model) || model.startsWith('-')) fail(`${f}.model is invalid`, 'invalid_field', `${f}.model`);
  if (typeof accountPool !== 'string' || (accountPool !== '' && !IDENT_RE.test(accountPool))) fail(`${f}.account_pool is invalid`, 'invalid_field', `${f}.account_pool`);
  return { family, cmd, read_only_cmd: readOnlyCmd, prompt_via: promptVia, model, account_pool: accountPool };
}

export function validateWorkflowConfig(raw) {
  if (!isPlainObj(raw)) fail('Workflow config must be a YAML mapping', 'invalid_config');
  checkKeys(raw, TOP_KEYS);
  const rawMode = own(raw, 'mode'), mode = rawMode === undefined ? 'observe' : rawMode;
  if (mode !== 'observe' && mode !== 'auto') fail('mode must be "observe" or "auto"', 'invalid_field', 'mode');
  const rawAllowSame = own(raw, 'allow_same_family_in_observe'), allowSame = rawAllowSame === undefined ? false : rawAllowSame;
  if (typeof allowSame !== 'boolean') fail('allow_same_family_in_observe must be boolean', 'invalid_field', 'allow_same_family_in_observe');
  const rawReqLabel = own(raw, 'require_label'), requireLabel = rawReqLabel === undefined ? false : rawReqLabel;
  if (typeof requireLabel !== 'boolean') fail('require_label must be boolean', 'invalid_field', 'require_label');
  const rawExclVal = own(raw, 'exclude_labels'), rawExcl = rawExclVal === undefined ? [] : rawExclVal, exclLabels = [];
  if (!Array.isArray(rawExcl)) fail('exclude_labels must be an array of non-empty trimmed strings', 'invalid_field', 'exclude_labels');
  for (let i = 0; i < rawExcl.length; i += 1) { const l = own(rawExcl, i); if (typeof l !== 'string' || !l || l !== l.trim() || hasCtrl(l)) fail('exclude_labels must be an array of non-empty trimmed strings', 'invalid_field', 'exclude_labels'); exclLabels.push(l); }
  const rawMaxTriage = own(raw, 'max_triage_per_tick'), maxTriage = rawMaxTriage === undefined ? 10 : reqInt(rawMaxTriage, 1, 50, 'max_triage_per_tick');
  const base = own(raw, 'base'), label = own(raw, 'label'), maxCost = own(raw, 'max_cost_usd'), mergeStrategy = own(raw, 'merge_strategy');
  if (!isValidBranchRef(base) || base.startsWith('origin/')) fail('base must be a valid git branch name', 'invalid_field', 'base');
  if (typeof label !== 'string' || !label || label !== label.trim() || hasCtrl(label)) fail('label is invalid', 'invalid_field', 'label');
  if (typeof maxCost !== 'number' || !Number.isFinite(maxCost) || maxCost <= 0 || maxCost > 500) fail('max_cost_usd must be in (0, 500]', 'invalid_field', 'max_cost_usd');
  const rawVerify = own(raw, 'verify_command'), verifyCmd = rawVerify === undefined ? '' : rawVerify;
  if (typeof verifyCmd !== 'string' || /[\0\r\n]/.test(verifyCmd)) fail('verify_command must be a single-line string', 'invalid_field', 'verify_command');
  if (!['merge-queue', 'squash', 'merge'].includes(mergeStrategy)) fail('merge_strategy is invalid', 'invalid_field', 'merge_strategy');
  const rawUsersVal = own(raw, 'trusted_users'), rawUsers = rawUsersVal === undefined ? [] : rawUsersVal;
  if (!Array.isArray(rawUsers) || rawUsers.some(u => typeof u !== 'string' || !LOGIN_RE.test(u))) fail('trusted_users contains invalid username', 'invalid_field', 'trusted_users');
  const rawProtected = own(raw, 'protected_paths');
  if (!Array.isArray(rawProtected) || rawProtected.length === 0 || rawProtected.some(p => typeof p !== 'string' || !p || p !== p.trim() || p.startsWith('/') || p.includes('\\') || hasCtrl(p) || p.split('/').some(s => !s || s === '.' || s === '..'))) {
    fail('protected_paths must be a non-empty array of repo-relative globs', 'invalid_field', 'protected_paths');
  }
  const rawHooksVal = own(raw, 'hooks'), rawHooks = rawHooksVal === undefined ? {} : rawHooksVal;
  if (!isPlainObj(rawHooks)) fail('hooks must be a mapping', 'invalid_field', 'hooks');
  checkKeys(rawHooks, HOOK_KEYS, 'hooks.');
  const rawAfter = own(rawHooks, 'after_create'), rawBefore = own(rawHooks, 'before_remove');
  const hooks = { after_create: rawAfter === undefined ? '' : rawAfter, before_remove: rawBefore === undefined ? '' : rawBefore };
  if (typeof hooks.after_create !== 'string' || hooks.after_create.includes('\0') || typeof hooks.before_remove !== 'string' || hooks.before_remove.includes('\0')) fail('hooks values must be NUL-free strings', 'invalid_field', 'hooks');
  const rawMetricsVal = own(raw, 'metrics'), rawMetrics = rawMetricsVal === undefined ? {} : rawMetricsVal;
  if (!isPlainObj(rawMetrics)) fail('metrics must be a mapping', 'invalid_field', 'metrics');
  checkKeys(rawMetrics, METRICS_KEYS, 'metrics.');
  const mTz = own(rawMetrics, 'timezone') ?? '', mDay = own(rawMetrics, 'day_start') ?? '', mWin = own(rawMetrics, 'window') ?? '';
  if (typeof mTz !== 'string' || hasCtrl(mTz)) fail('metrics.timezone must be a string', 'invalid_field', 'metrics.timezone');
  if (mTz) { try { new Intl.DateTimeFormat('en-US', { timeZone: mTz }).format(new Date(0)); } catch { fail(`metrics.timezone "${mTz}" is invalid`, 'invalid_field', 'metrics.timezone'); } }
  if (typeof mDay !== 'string' || (mDay && !METRICS_DAY_START_RE.test(mDay))) fail('metrics.day_start must be HH:MM', 'invalid_field', 'metrics.day_start');
  const mWinMatch = typeof mWin === 'string' && mWin ? METRICS_WINDOW_RE.exec(mWin) : null;
  if (typeof mWin !== 'string' || (mWin && (!mWinMatch || (mWinMatch[2] && Number(mWinMatch[1]) > (mWinMatch[2].toLowerCase() === 'h' ? 8760 : (mWinMatch[2].toLowerCase() === 'd' ? 365 : 52)))))) fail('metrics.window is invalid', 'invalid_field', 'metrics.window');
  const metrics = { timezone: mTz, day_start: mDay, window: mWin };
  if (own(rawMetrics, 'days') !== undefined) metrics.days = reqInt(own(rawMetrics, 'days'), 1, 365, 'metrics.days');
  if (own(rawMetrics, 'weeks') !== undefined) metrics.weeks = reqInt(own(rawMetrics, 'weeks'), 1, 52, 'metrics.weeks');
  if (own(rawMetrics, 'by') !== undefined) {
    const mBy = own(rawMetrics, 'by');
    if (typeof mBy !== 'string' || !['day', 'week'].includes(mBy.trim().toLowerCase())) fail('metrics.by must be day or week', 'invalid_field', 'metrics.by');
    metrics.by = mBy.trim().toLowerCase();
  }
  if (own(rawMetrics, 'scope') !== undefined) {
    const mScope = own(rawMetrics, 'scope');
    if (typeof mScope !== 'string' || !['autopilot', 'all'].includes(mScope.trim().toLowerCase())) fail('metrics.scope must be autopilot or all', 'invalid_field', 'metrics.scope');
    metrics.scope = mScope.trim().toLowerCase();
  }
  const rawResVal = own(raw, 'resources'), rawRes = rawResVal === undefined ? {} : rawResVal;
  if (!isPlainObj(rawRes)) fail('resources must be a mapping', 'invalid_field', 'resources');
  checkKeys(rawRes, RESOURCES_KEYS, 'resources.');
  const resources = {}, reqNum = (k, lo, hi, allowNull = false) => { const v = own(rawRes, k); if (v === undefined) return; if (v === null && allowNull) { resources[k] = null; return; } if (typeof v !== 'number' || !Number.isFinite(v) || v < lo || v > hi) fail(`resources.${k} must be ${allowNull ? 'null or ' : ''}${lo}..${hi}`, 'invalid_field', `resources.${k}`); resources[k] = v; };
  if (own(rawRes, 'profile') !== undefined) { const p = own(rawRes, 'profile'); if (typeof p !== 'string' || !RESOURCE_PROFILES.has(p.trim().toLowerCase())) fail('resources.profile must be laptop, vm, or custom', 'invalid_field', 'resources.profile'); resources.profile = p.trim().toLowerCase(); }
  if (own(rawRes, 'max_parallel') !== undefined) resources.max_parallel = reqInt(own(rawRes, 'max_parallel'), 1, 16, 'resources.max_parallel');
  reqNum('min_free_ram_gb', 0.25, 512); reqNum('min_free_disk_gb', 0.5, 4096); reqNum('max_cpu_load', 0.1, 256, true);
  if (own(rawRes, 'quota_backoff_ms') !== undefined) resources.quota_backoff_ms = reqInt(own(rawRes, 'quota_backoff_ms'), 0, 3_600_000, 'resources.quota_backoff_ms');
  const rawProviders = own(raw, 'providers'), defaultProvider = isPlainObj(rawProviders) ? own(rawProviders, 'default') : undefined;
  if (!isPlainObj(rawProviders) || typeof defaultProvider !== 'string' || !defaultProvider) fail('providers.default is required', 'invalid_field', 'providers.default');
  const rawReviewer = own(rawProviders, 'reviewer'), reviewer = rawReviewer === undefined ? '' : rawReviewer;
  if (typeof reviewer !== 'string') fail('providers.reviewer must be a string', 'invalid_field', 'providers.reviewer');
  const providers = { default: defaultProvider, reviewer }, defined = new Set();
  for (const [k, v] of Object.entries(rawProviders)) { if (k !== 'default' && k !== 'reviewer') { providers[k] = validateProvider(k, v); defined.add(k); } }
  if (!defined.has(providers.default)) fail(`providers.default "${providers.default}" is not defined`, 'invalid_field', 'providers.default');
  if (providers.reviewer && !defined.has(providers.reviewer)) fail(`providers.reviewer "${providers.reviewer}" is not defined`, 'invalid_field', 'providers.reviewer');
  return deepFreeze({
    mode, allow_same_family_in_observe: allowSame, base, label, require_label: requireLabel, exclude_labels: [...new Set(exclLabels)],
    max_concurrent: reqInt(own(raw, 'max_concurrent'), 1, 16, 'max_concurrent'), max_triage_per_tick: maxTriage, max_turns: reqInt(own(raw, 'max_turns'), 1, 100, 'max_turns'),
    timeout_minutes: reqInt(own(raw, 'timeout_minutes'), 1, 240, 'timeout_minutes'), max_cost_usd: maxCost,
    max_repair_rounds: reqInt(own(raw, 'max_repair_rounds'), 0, 5, 'max_repair_rounds'), verify_command: verifyCmd,
    merge_strategy: mergeStrategy, trusted_users: [...new Set(rawUsers)],
    protected_paths: [...new Set([...IMMUTABLE_PROTECTED_PATHS, ...rawProtected])], hooks, metrics, resources, providers,
  });
}

function normalizeBaseRef(baseRef = 'main') {
  if (typeof baseRef !== 'string') fail('baseRef must be a string', 'invalid_base_ref', 'baseRef');
  const branch = baseRef.startsWith('origin/') ? baseRef.slice(7) : baseRef;
  if (!isValidBranchRef(branch)) fail(`Invalid baseRef "${baseRef}"`, 'invalid_base_ref', 'baseRef');
  return `origin/${branch}`;
}

function verifyGitBlobTree({ cwd, trustedRef, repoPath, exec, strict }) {
  const segs = repoPath.split('/'); let oid = null;
  for (let i = 0; i < segs.length; i += 1) {
    const p = segs.slice(0, i + 1).join('/'), isLeaf = i === segs.length - 1, raw = exec(['ls-tree', '--full-tree', '-z', trustedRef, '--', p], { cwd });
    if (typeof raw !== 'string') { if (strict) fail('gitExec must return string', 'untrusted_load_error'); return { found: true, oid: null }; }
    const entries = (strict ? raw.split('\0') : raw.split(/\0|\r?\n/)).filter(Boolean); if (entries.length === 0) return { found: !strict, oid: null };
    const m = entries.length === 1 ? /^(\d{6}) (blob|tree|commit) ([0-9a-f]{4,64})\t(.+)$/.exec(entries[0]) : null;
    if (!m || m[4] !== p) { if (strict) fail(`Malformed git ls-tree output for ${trustedRef}:${p}`, 'untrusted_load_error'); return { found: true, oid: null }; }
    if (m[1] === '120000') fail(`Refusing git symlink "${p}" on ${trustedRef}`, 'symlink_rejected', 'name');
    if (!isLeaf) { if (m[1] !== '040000' || m[2] !== 'tree') return { found: !strict, oid: null }; }
    else if (m[2] !== 'blob' || (m[1] !== '100644' && m[1] !== '100755')) fail(`Refusing non-regular git entry "${p}" (${m[1]}) on ${trustedRef}`, 'untrusted_load_error', 'name');
    else oid = m[3];
  }
  return { found: true, oid };
}

function readFromOrigin({ cwd, trustedRef, repoPath, gitExec }) {
  const exec = gitExec ?? ((args, opts) => execFileSync('git', args, { ...opts, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024 }));
  try {
    const tree = gitExec ? null : verifyGitBlobTree({ cwd, trustedRef, repoPath, exec, strict: true });
    if (tree && !tree.found) return { found: false };
    const content = exec(tree?.oid ? ['cat-file', 'blob', tree.oid] : ['show', `${trustedRef}:${repoPath}`], { cwd });
    if (content === null || content === undefined) return { found: false };
    if (typeof content !== 'string') fail('gitExec must return string or null', 'untrusted_load_error');
    if (gitExec) { try { verifyGitBlobTree({ cwd, trustedRef, repoPath, exec, strict: false }); } catch (e) { if (e instanceof WorkflowValidationError) throw e; } }
    return { found: true, content };
  } catch (err) {
    if (err instanceof WorkflowValidationError) throw err;
    const msg = [err?.stderr, err?.message].filter(Boolean).map(v => (Buffer.isBuffer(v) ? v.toString('utf8') : String(v))).join('\n');
    if (err?.notFound === true || (err?.code !== 'ENOENT' && MISSING_GIT_RE.test(msg))) return { found: false };
    fail(`Failed to read trusted ${trustedRef}:${repoPath}`, 'untrusted_load_error', null, err);
  }
}

const readBundled = name => readFileSync(fileURLToPath(new URL(`./playbooks/${name}`, import.meta.url)), 'utf8');
function detectOriginBranch(cwd, gitExec) {
  if (gitExec) return 'main';
  const exec = args => execFileSync('git', args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 65_536 }).trim();
  try { const sym = exec(['symbolic-ref', '--short', 'refs/remotes/origin/HEAD']), br = sym.startsWith('origin/') ? sym.slice(7) : ''; if (isValidBranchRef(br)) return br; } catch {}
  for (const cand of ['main', 'master']) { try { exec(['rev-parse', '--verify', '--quiet', `origin/${cand}^{commit}`]); return cand; } catch {} }
  return 'main';
}

export function loadWorkflow({ cwd = process.cwd(), baseRef, gitExec } = {}) {
  const trustedRef = normalizeBaseRef(baseRef !== undefined ? baseRef : detectOriginBranch(cwd, gitExec)), res = readFromOrigin({ cwd, trustedRef, repoPath: 'WORKFLOW.md', gitExec });
  const raw = res.found ? res.content : readBundled('WORKFLOW.md'), { frontmatter, body } = parseYamlFrontmatter(raw);
  if (!res.found && baseRef === undefined && frontmatter.base === 'main') frontmatter.base = trustedRef.slice(7);
  return { config: validateWorkflowConfig(frontmatter), body, source: res.found ? 'origin-base' : 'bundled', sourceRef: res.found ? `${trustedRef}:WORKFLOW.md` : 'bundled:WORKFLOW.md', raw };
}

export function loadPlaybook(name, { cwd = process.cwd(), baseRef, gitExec } = {}) {
  if (typeof name !== 'string' || !PLAYBOOK_SET.has(name)) fail(`Unknown playbook "${String(name)}"`, 'invalid_playbook_name', 'name');
  const trustedRef = normalizeBaseRef(baseRef !== undefined ? baseRef : detectOriginBranch(cwd, gitExec)), repoPath = name === 'WORKFLOW.md' ? 'WORKFLOW.md' : `.pdd/autopilot/${name}`;
  const res = readFromOrigin({ cwd, trustedRef, repoPath, gitExec });
  return { name, content: res.found ? res.content : readBundled(name), source: res.found ? 'origin-base' : 'bundled', sourceRef: res.found ? `${trustedRef}:${repoPath}` : `bundled:${name}` };
}

export function ejectPlaybook(name, { cwd = process.cwd(), force = false } = {}) {
  if (typeof name !== 'string' || !PLAYBOOK_SET.has(name)) fail(`Unknown playbook "${String(name)}"`, 'invalid_playbook_name', 'name');
  const rel = name === 'WORKFLOW.md' ? ['WORKFLOW.md'] : ['.pdd', 'autopilot', name];
  let cur = realpathSync(cwd);
  for (const seg of rel.slice(0, -1)) {
    cur = join(cur, seg); let st = null;
    try { st = lstatSync(cur); } catch (e) { if (e.code !== 'ENOENT') throw e; }
    if (!st) { mkdirSync(cur, { mode: 0o755 }); st = lstatSync(cur); }
    if (st.isSymbolicLink()) fail(`Refusing symlink directory "${seg}"`, 'symlink_rejected', 'cwd');
    if (!st.isDirectory()) fail(`Target parent "${seg}" is not a directory`, 'invalid_target', 'cwd');
  }
  const target = join(cur, rel.at(-1)); let existed = false;
  try {
    const st = lstatSync(target);
    if (st.isSymbolicLink()) fail(`Refusing symlink target "${name}"`, 'symlink_rejected', 'name');
    if (!st.isFile()) fail(`Target "${name}" is not a regular file`, 'invalid_target', 'name');
    if (!force) fail(`Target "${name}" already exists; pass force: true to overwrite`, 'file_exists', 'name');
    existed = true;
  } catch (e) { if (e instanceof WorkflowValidationError) throw e; if (e.code !== 'ENOENT') throw e; }
  const flags = constants.O_WRONLY | (existed ? constants.O_TRUNC : constants.O_CREAT | constants.O_EXCL) | (constants.O_NOFOLLOW || 0);
  let fd;
  try {
    fd = openSync(target, flags, 0o644);
    if (!fstatSync(fd).isFile()) fail(`Target "${name}" is not a regular file`, 'invalid_target', 'name');
    writeSync(fd, readBundled(name), 0, 'utf8');
  } catch (e) {
    if (e instanceof WorkflowValidationError) throw e;
    if (e.code === 'ELOOP') fail(`Refusing symlink target "${name}"`, 'symlink_rejected', 'name', e);
    if (e.code === 'EEXIST') fail(`Target "${name}" already exists`, 'file_exists', 'name', e);
    throw e;
  } finally { if (fd !== undefined) closeSync(fd); }
  return { writtenPath: join(resolve(cwd), ...rel), overwritten: existed };
}
