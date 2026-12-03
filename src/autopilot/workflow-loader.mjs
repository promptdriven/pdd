// Prompt: prompts/autopilot/workflow-loader.prompt.md

import { execFileSync } from 'node:child_process';
import { closeSync, constants, fstatSync, lstatSync, mkdirSync, openSync, readFileSync, realpathSync, writeSync } from 'node:fs';
import { basename, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

export const PLAYBOOK_NAMES = Object.freeze([
  'WORKFLOW.md', 'TOPIC-SHARDER.md', 'BACKLOG-PLANNER.md', 'ISSUE-CLASSIFIER.md',
  'ISSUE-BEEFER.md', 'PROMPT-SPACE.md', 'SOLVE.md', 'BREAK-IT.md',
  'REVIEW.md', 'LAND.md', 'INVESTIGATE.md',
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
  'mode', 'allow_same_family_in_observe', 'require_cross_family_in_auto', 'base', 'label', 'require_label',
  'exclude_labels', 'max_concurrent', 'max_triage_per_tick', 'max_turns', 'timeout_minutes', 'max_cost_usd',
  'max_repair_rounds', 'verify_command', 'merge_strategy', 'trusted_users', 'protected_paths', 'hooks',
  'metrics', 'resources', 'providers', 'buffer_minutes', 'max_open_prs', 'appears_twice_action',
  'prompt_space_handoff', 'pr_style', 'max_batch_size', 'closed_history_days', 'deeper_context',
]);
const HOOK_KEYS = new Set(['after_create', 'before_remove']);
const METRICS_KEYS = new Set(['timezone', 'day_start', 'window']);
const RESOURCES_KEYS = new Set(['profile', 'max_parallel', 'min_free_ram_gb', 'min_free_disk_gb', 'max_cpu_load', 'quota_backoff_ms']);
const DEEPER_KEYS = new Set(['sibling_repos', 'read_only_docs', 'read_only_logs', 'mcp_servers']);
const PROVIDER_KEYS = new Set(['family', 'cmd', 'read_only_cmd', 'prompt_via', 'model', 'account_pool']);
const RESOURCE_PROFILES = new Set(['laptop', 'server', 'vm', 'custom']);
const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}$/;
const IDENT_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/;
const DAY_START_RE = /^([01]\d|2[0-3]):[0-5]\d$/;
const WINDOW_RE = /^(?:today|yesterday|([1-9]\d{0,3})([hdw]))$/i;
const MISSING_GIT_RE = /does not exist in|exists on disk, but not in|not a valid object name|invalid object name|unknown revision|not a git repository/i;
const MAX_DEPTH = 32;

export class WorkflowValidationError extends Error {
  constructor(message, { code = 'workflow_validation_error', field = null, cause } = {}) {
    super(message, cause !== undefined ? { cause } : undefined);
    this.name = 'WorkflowValidationError'; this.code = code; this.field = field;
  }
}

const fail = (msg, code = 'workflow_validation_error', field = null, cause) => { throw new WorkflowValidationError(msg, { code, field, cause }); };
const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const hasCtrl = s => [...s].some(c => { const n = c.charCodeAt(0); return n < 0x20 || n === 0x7f; });
const checkKeys = (obj, allowed, p = '') => { for (const k of Object.keys(obj)) if (!allowed.has(k)) fail(`Unknown key "${p}${k}"`, 'unknown_key', `${p}${k}`); };
const reqInt = (v, lo, hi, f) => (Number.isInteger(v) && v >= lo && v <= hi ? (v === 0 ? 0 : v) : fail(`${f} must be int ${lo}..${hi}`, 'invalid_field', f));
const deepFreeze = v => { if (v && typeof v === 'object') { Object.freeze(v); Object.values(v).forEach(deepFreeze); } return v; };

function stripComment(line) {
  let q = '';
  for (let i = 0; i < line.length; i += 1) {
    const ch = line[i];
    if (q) { if (ch === '\\' && q === '"') i += 1; else if (ch === q) q = ''; }
    else if (ch === '"' || ch === "'") q = ch;
    else if (ch === '#' && (i === 0 || line[i - 1] === ' ' || line[i - 1] === '\t')) return line.slice(0, i);
  }
  return line;
}

function splitFlow(inner, lineNo) {
  const parts = []; let cur = '', q = '', depth = 0;
  for (let i = 0; i < inner.length; i += 1) {
    const ch = inner[i];
    if (q) { cur += ch; if (ch === '\\' && q === '"' && i + 1 < inner.length) cur += inner[++i]; else if (ch === q) q = ''; }
    else if (ch === '"' || ch === "'") { q = ch; cur += ch; }
    else if (ch === '[' || ch === '{') { depth += 1; cur += ch; }
    else if (ch === ']' || ch === '}') { depth -= 1; if (depth < 0) fail(`Line ${lineNo}: unmatched "${ch}"`, 'yaml_syntax'); cur += ch; }
    else if (ch === ',' && depth === 0) { const s = cur.trim(); if (!s) fail(`Line ${lineNo}: empty flow item`, 'yaml_syntax'); parts.push(s); cur = ''; }
    else cur += ch;
  }
  if (q || depth !== 0) fail(`Line ${lineNo}: unclosed flow collection`, 'yaml_syntax');
  if (cur.trim()) parts.push(cur.trim()); else if (parts.length > 0) fail(`Line ${lineNo}: trailing comma`, 'yaml_syntax');
  return parts;
}

function parseScalar(raw, lineNo, depth = 0) {
  if (depth > MAX_DEPTH) fail(`Line ${lineNo}: maximum nesting depth exceeded`, 'yaml_syntax');
  const s = raw.trim();
  if (!s) fail(`Line ${lineNo}: empty value`, 'yaml_syntax');
  if (/^[&*!%@`|>]/.test(s)) fail(`Line ${lineNo}: unsupported YAML syntax`, 'yaml_syntax');
  if (s.startsWith('"')) { try { return JSON.parse(s); } catch { fail(`Line ${lineNo}: invalid double-quoted string`, 'yaml_syntax'); } }
  if (s.startsWith("'")) { if (!s.endsWith("'") || s.length < 2) fail(`Line ${lineNo}: unclosed single quote`, 'yaml_syntax'); return s.slice(1, -1).replaceAll("''", "'"); }
  if (s.startsWith('[')) { if (!s.endsWith(']')) fail(`Line ${lineNo}: unclosed "["`, 'yaml_syntax'); return splitFlow(s.slice(1, -1), lineNo).map(el => parseScalar(el, lineNo, depth + 1)); }
  if (s.startsWith('{')) {
    if (!s.endsWith('}')) fail(`Line ${lineNo}: unclosed "{"`, 'yaml_syntax');
    const obj = {};
    for (const item of splitFlow(s.slice(1, -1), lineNo)) {
      const m = /^([A-Za-z0-9_.-]+|"[^"]+"):\s*(.+)$/.exec(item);
      if (!m) fail(`Line ${lineNo}: invalid flow map entry`, 'yaml_syntax');
      const k = m[1].startsWith('"') ? JSON.parse(m[1]) : m[1];
      if (FORBIDDEN_KEYS.has(k) || Object.hasOwn(obj, k)) fail(`Line ${lineNo}: invalid/duplicate key "${k}"`, 'yaml_syntax', k);
      obj[k] = parseScalar(m[2], lineNo, depth + 1);
    }
    return obj;
  }
  if (s === 'true') return true;
  if (s === 'false') return false;
  if (s === 'null' || s === '~') return null;
  if (/^-?(?:0|[1-9]\d*)(?:\.\d+)?$/.test(s)) { const n = Number(s); if (Number.isFinite(n)) return n === 0 ? 0 : n; }
  if (/:(?:\s|$)/.test(s)) fail(`Line ${lineNo}: malformed unquoted scalar`, 'yaml_syntax');
  return s;
}

function parseBlock(rows, idx, indent, isArr, depth = 0) {
  if (depth > MAX_DEPTH) fail('Maximum YAML nesting depth exceeded', 'yaml_syntax');
  const out = isArr ? [] : {};
  while (idx < rows.length) {
    const r = rows[idx];
    if (r.indent < indent) break;
    if (r.indent > indent) fail(`Line ${r.lineNo}: unexpected indentation`, 'yaml_syntax');
    const seq = r.text === '-' || r.text.startsWith('- ');
    if (isArr && !seq) break;
    if (!isArr && seq) fail(`Line ${r.lineNo}: unexpected sequence item`, 'yaml_syntax');
    let key = null, rest = '';
    if (seq) rest = r.text.slice(1).trim();
    else {
      const m = /^([A-Za-z0-9_.-]+):(?:([ \t]+.*)|$)/.exec(r.text);
      if (!m) fail(`Line ${r.lineNo}: invalid YAML mapping`, 'yaml_syntax');
      key = m[1]; rest = (m[2] ?? '').trim();
      if (FORBIDDEN_KEYS.has(key) || Object.hasOwn(out, key)) fail(`Line ${r.lineNo}: invalid/duplicate key "${key}"`, 'yaml_syntax', key);
    }
    idx += 1;
    let val;
    if (rest !== '') val = parseScalar(rest, r.lineNo, depth + 1);
    else if (idx < rows.length && rows[idx].indent > indent) [val, idx] = parseBlock(rows, idx, rows[idx].indent, rows[idx].text.startsWith('- '), depth + 1);
    else if (!isArr && idx < rows.length && rows[idx].indent === indent && rows[idx].text.startsWith('- ')) [val, idx] = parseBlock(rows, idx, indent, true, depth + 1);
    else if (isArr) fail(`Line ${r.lineNo}: empty sequence item`, 'yaml_syntax');
    else val = null;
    if (isArr) out.push(val); else out[key] = val;
  }
  return [out, idx];
}

export function parseYamlFrontmatter(markdownText) {
  if (typeof markdownText !== 'string') fail('Frontmatter input must be a string', 'yaml_syntax');
  const lines = markdownText.replace(/\r\n?/g, '\n').split('\n');
  if (lines[0] !== '---') fail('Missing opening "---" YAML frontmatter delimiter on line 1', 'yaml_syntax');
  const closeIdx = lines.findIndex((l, i) => i > 0 && (l === '---' || l.trim() === '...'));
  if (closeIdx < 0 || lines[closeIdx] !== '---') fail('Missing closing "---" delimiter', 'yaml_syntax');
  const rawFm = lines.slice(1, closeIdx).join('\n').trim(), body = lines.slice(closeIdx + 1).join('\n');
  if (!rawFm) return { frontmatter: {}, body };
  if (rawFm.startsWith('{')) {
    let parsed; try { parsed = JSON.parse(rawFm); } catch { fail('Invalid JSON frontmatter', 'yaml_syntax'); }
    if (!isPlainObj(parsed)) fail('JSON frontmatter must be an object', 'yaml_syntax');
    return { frontmatter: parsed, body };
  }
  const rows = [];
  for (let i = 1; i < closeIdx; i += 1) {
    const raw = lines[i], lineNo = i + 1;
    if (/^[ ]*\t/.test(raw)) fail(`Line ${lineNo}: tabs are not allowed for indentation`, 'yaml_syntax');
    const cleaned = stripComment(raw), text = cleaned.trim();
    if (!text) continue;
    if (text === '...') fail(`Line ${lineNo}: disallowed "..." marker`, 'yaml_syntax');
    rows.push({ lineNo, indent: cleaned.length - cleaned.trimStart().length, text });
  }
  if (rows.length === 0) return { frontmatter: {}, body };
  if (rows[0].indent !== 0 || rows[0].text.startsWith('- ')) fail(`Line ${rows[0].lineNo}: YAML root must be a column-0 mapping`, 'yaml_syntax');
  const [frontmatter, nextIdx] = parseBlock(rows, 0, 0, false);
  if (nextIdx !== rows.length) fail(`Line ${rows[nextIdx].lineNo}: unexpected trailing YAML`, 'yaml_syntax');
  return { frontmatter, body };
}

const isValidBranchRef = ref => typeof ref === 'string' && /^[A-Za-z0-9_][A-Za-z0-9._/+-]{0,199}$/.test(ref) && ref !== 'HEAD' && !ref.startsWith('refs/') && !/\/$|\.$|\/\/|\.\./.test(ref) && ref.split('/').every(s => s.length > 0 && !s.startsWith('.') && !s.endsWith('.lock'));
const normalizeExe = arg => basename(String(arg || '').replace(/\\/g, '/')).toLowerCase().replace(/\.(?:exe|cmd|bat)$/, '');

export function unwrapEnvArgv(argv, field = null) {
  if (!Array.isArray(argv)) return { exe: '', effectiveArgv: [], cmdStart: 0 };
  let idx = 0;
  while (idx < argv.length && normalizeExe(argv[idx]) === 'env') {
    idx += 1;
    while (idx < argv.length && (argv[idx] === '--' || argv[idx] === '-' || argv[idx] === '-i' || /^[A-Za-z_][A-Za-z0-9_]*=/.test(argv[idx]))) idx += 1;
  }
  const effectiveArgv = argv.slice(idx);
  const exe = effectiveArgv[0] ? normalizeExe(effectiveArgv[0]) : '';
  if (field && !exe) fail(`${field} missing executable`, 'invalid_field', field);
  return { exe, effectiveArgv, cmdStart: idx };
}

function validateProvider(name, raw) {
  const f = `providers.${name}`;
  if (!IDENT_RE.test(name) || FORBIDDEN_KEYS.has(name) || !isPlainObj(raw)) fail(`${f} must be a valid provider mapping`, 'invalid_field', f);
  checkKeys(raw, PROVIDER_KEYS, `${f}.`);
  const family = own(raw, 'family'), promptVia = own(raw, 'prompt_via') ?? 'stdin';
  if (typeof family !== 'string' || !IDENT_RE.test(family)) fail(`${f}.family is invalid`, 'invalid_field', `${f}.family`);
  const reqArgv = (a, sub) => {
    if (!Array.isArray(a) || a.length === 0 || a.some((x, i) => typeof x !== 'string' || hasCtrl(x) || (i === 0 && (!x || /\s/.test(x))))) fail(`${f}.${sub} is invalid`, 'invalid_field', `${f}.${sub}`);
    const { exe, effectiveArgv } = unwrapEnvArgv(a, `${f}.${sub}`);
    const lo = effectiveArgv.map(x => x.toLowerCase());
    if ((name.toLowerCase() === 'agy' || exe === 'agy') && lo.some((x, i) => x === '--mode=plan' || (x === '--mode' && lo[i + 1] === 'plan')) && lo.some(x => x === '--disable-slash-commands' || x.startsWith('--disable-slash-commands='))) {
      fail(`${f} must never combine "--mode plan" with "--disable-slash-commands"`, 'forbidden_agy_flags', f);
    }
    if (promptVia === 'file' && (a[0].includes('{prompt_file}') || !a.slice(1).some(x => x.includes('{prompt_file}')))) fail(`${f}.${sub} requires "{prompt_file}"`, 'invalid_field', `${f}.${sub}`);
    return [...a];
  };
  if (promptVia !== 'stdin' && promptVia !== 'file') fail(`${f}.prompt_via must be "stdin" or "file"`, 'invalid_field', `${f}.prompt_via`);
  const cmd = reqArgv(own(raw, 'cmd'), 'cmd'), readOnlyCmd = reqArgv(own(raw, 'read_only_cmd'), 'read_only_cmd');
  const model = own(raw, 'model') ?? '', accountPool = own(raw, 'account_pool') ?? '';
  if (typeof model !== 'string' || hasCtrl(model) || /\s/.test(model) || model.startsWith('-')) fail(`${f}.model is invalid`, 'invalid_field', `${f}.model`);
  if (typeof accountPool !== 'string' || (accountPool !== '' && !IDENT_RE.test(accountPool))) fail(`${f}.account_pool is invalid`, 'invalid_field', `${f}.account_pool`);
  return { family, cmd, read_only_cmd: readOnlyCmd, prompt_via: promptVia, model, account_pool: accountPool };
}

export function validateWorkflowConfig(raw) {
  if (!isPlainObj(raw)) fail('Workflow config must be a YAML mapping', 'invalid_config');
  checkKeys(raw, TOP_KEYS);
  const mode = own(raw, 'mode') ?? 'observe';
  if (mode !== 'observe' && mode !== 'auto') fail('mode must be "observe" or "auto"', 'invalid_field', 'mode');
  const allowSame = own(raw, 'allow_same_family_in_observe') ?? true;
  if (typeof allowSame !== 'boolean') fail('allow_same_family_in_observe must be boolean', 'invalid_field', 'allow_same_family_in_observe');
  const reqCrossAuto = own(raw, 'require_cross_family_in_auto') ?? true;
  if (typeof reqCrossAuto !== 'boolean') fail('require_cross_family_in_auto must be boolean', 'invalid_field', 'require_cross_family_in_auto');
  const base = own(raw, 'base') ?? 'main', label = own(raw, 'label') ?? 'pdd:autopilot';
  if (!isValidBranchRef(base) || base.startsWith('origin/')) fail('base must be a valid git branch name', 'invalid_field', 'base');
  if (typeof label !== 'string' || !label || label !== label.trim() || hasCtrl(label)) fail('label is invalid', 'invalid_field', 'label');
  const reqLabel = own(raw, 'require_label') ?? false;
  if (typeof reqLabel !== 'boolean') fail('require_label must be boolean', 'invalid_field', 'require_label');
  const rawExcl = own(raw, 'exclude_labels') ?? [];
  if (!Array.isArray(rawExcl) || rawExcl.some(l => typeof l !== 'string' || !l || l !== l.trim() || hasCtrl(l))) fail('exclude_labels is invalid', 'invalid_field', 'exclude_labels');
  const maxCost = own(raw, 'max_cost_usd') ?? 15;
  if (typeof maxCost !== 'number' || !Number.isFinite(maxCost) || maxCost <= 0 || maxCost > 500) fail('max_cost_usd must be in (0, 500]', 'invalid_field', 'max_cost_usd');
  const verifyCmd = own(raw, 'verify_command') ?? '', mergeStrategy = own(raw, 'merge_strategy') ?? 'merge-queue';
  if (typeof verifyCmd !== 'string' || /[\0\r\n]/.test(verifyCmd)) fail('verify_command must be single-line', 'invalid_field', 'verify_command');
  if (!['merge-queue', 'squash', 'merge'].includes(mergeStrategy)) fail('merge_strategy is invalid', 'invalid_field', 'merge_strategy');
  const rawUsers = own(raw, 'trusted_users') ?? [];
  if (!Array.isArray(rawUsers) || rawUsers.some(u => typeof u !== 'string' || !LOGIN_RE.test(u))) fail('trusted_users contains invalid username', 'invalid_field', 'trusted_users');
  const rawProt = own(raw, 'protected_paths') ?? [];
  if (!Array.isArray(rawProt) || rawProt.some(p => typeof p !== 'string' || !p || p !== p.trim() || p.startsWith('/') || p.includes('\\') || hasCtrl(p) || p.split('/').some(s => !s || s === '.' || s === '..'))) fail('protected_paths is invalid', 'invalid_field', 'protected_paths');
  const appearsTwice = own(raw, 'appears_twice_action') ?? 'ask_human';
  if (appearsTwice !== 'ask_human' && appearsTwice !== 'auto_pr') fail('appears_twice_action must be ask_human or auto_pr', 'invalid_field', 'appears_twice_action');
  const psHandoff = own(raw, 'prompt_space_handoff') ?? 'auto-continue';
  if (psHandoff !== 'auto-continue' && psHandoff !== 'pause-for-approval') fail('prompt_space_handoff must be auto-continue or pause-for-approval', 'invalid_field', 'prompt_space_handoff');
  const prStyle = own(raw, 'pr_style') ?? '2-pr';
  if (prStyle !== '2-pr' && prStyle !== '1-pr') fail('pr_style must be 2-pr or 1-pr', 'invalid_field', 'pr_style');
  const maxOpenPrs = own(raw, 'max_open_prs') ?? null;
  if (maxOpenPrs !== null && (!Number.isInteger(maxOpenPrs) || maxOpenPrs < 1 || maxOpenPrs > 500)) fail('max_open_prs must be null or 1..500', 'invalid_field', 'max_open_prs');
  const maxBatch = own(raw, 'max_batch_size') ?? null;
  if (maxBatch !== null && (!Number.isInteger(maxBatch) || maxBatch < 1 || maxBatch > 50)) fail('max_batch_size must be null or 1..50', 'invalid_field', 'max_batch_size');

  const rawHooks = own(raw, 'hooks') ?? {};
  if (!isPlainObj(rawHooks)) fail('hooks must be a mapping', 'invalid_field', 'hooks');
  checkKeys(rawHooks, HOOK_KEYS, 'hooks.');
  const hooks = { after_create: own(rawHooks, 'after_create') ?? '', before_remove: own(rawHooks, 'before_remove') ?? '' };
  if (typeof hooks.after_create !== 'string' || hooks.after_create.includes('\0') || typeof hooks.before_remove !== 'string' || hooks.before_remove.includes('\0')) fail('hooks values invalid', 'invalid_field', 'hooks');

  const rawMet = own(raw, 'metrics') ?? {};
  if (!isPlainObj(rawMet)) fail('metrics must be a mapping', 'invalid_field', 'metrics');
  checkKeys(rawMet, METRICS_KEYS, 'metrics.');
  const mTz = own(rawMet, 'timezone') ?? '', mDay = own(rawMet, 'day_start') ?? '', mWin = own(rawMet, 'window') ?? '';
  if (typeof mTz !== 'string' || hasCtrl(mTz)) fail('metrics.timezone invalid', 'invalid_field', 'metrics.timezone');
  if (mTz) { try { new Intl.DateTimeFormat('en-US', { timeZone: mTz }).format(new Date(0)); } catch { fail(`metrics.timezone "${mTz}" is invalid`, 'invalid_field', 'metrics.timezone'); } }
  if (typeof mDay !== 'string' || (mDay && !DAY_START_RE.test(mDay))) fail('metrics.day_start must be HH:MM', 'invalid_field', 'metrics.day_start');
  const mWinMatch = typeof mWin === 'string' && mWin ? WINDOW_RE.exec(mWin) : null;
  const maxUnit = mWinMatch?.[2]?.toLowerCase() === 'h' ? 8760 : (mWinMatch?.[2]?.toLowerCase() === 'w' ? 52 : 365);
  if (typeof mWin !== 'string' || (mWin && (!mWinMatch || (mWinMatch[2] && Number(mWinMatch[1]) > maxUnit)))) fail('metrics.window is invalid', 'invalid_field', 'metrics.window');

  const rawRes = own(raw, 'resources') ?? {};
  if (!isPlainObj(rawRes)) fail('resources must be a mapping', 'invalid_field', 'resources');
  checkKeys(rawRes, RESOURCES_KEYS, 'resources.');
  const resources = {};
  if (own(rawRes, 'profile') !== undefined) { const p = String(own(rawRes, 'profile')).trim().toLowerCase(); if (!RESOURCE_PROFILES.has(p)) fail('resources.profile invalid', 'invalid_field', 'resources.profile'); resources.profile = p === 'vm' ? 'server' : p; }
  if (own(rawRes, 'max_parallel') !== undefined) resources.max_parallel = reqInt(own(rawRes, 'max_parallel'), 1, 16, 'resources.max_parallel');
  for (const [k, lo, hi, allowNull] of [['min_free_ram_gb', 0.25, 512, false], ['min_free_disk_gb', 0.5, 4096, false], ['max_cpu_load', 0.1, 256, true]]) {
    const v = own(rawRes, k); if (v === undefined) continue;
    if (v === null && allowNull) { resources[k] = null; continue; }
    if (typeof v !== 'number' || !Number.isFinite(v) || v < lo || v > hi) fail(`resources.${k} invalid`, 'invalid_field', `resources.${k}`);
    resources[k] = v;
  }
  if (own(rawRes, 'quota_backoff_ms') !== undefined) resources.quota_backoff_ms = reqInt(own(rawRes, 'quota_backoff_ms'), 0, 3_600_000, 'resources.quota_backoff_ms');

  const rawDeep = own(raw, 'deeper_context') ?? {};
  if (!isPlainObj(rawDeep)) fail('deeper_context must be a mapping', 'invalid_field', 'deeper_context');
  checkKeys(rawDeep, DEEPER_KEYS, 'deeper_context.');
  const strList = (k) => { const v = own(rawDeep, k) ?? []; if (!Array.isArray(v) || v.some(x => typeof x !== 'string' || !x.trim() || hasCtrl(x))) fail(`deeper_context.${k} invalid`, 'invalid_field', `deeper_context.${k}`); return v.map(x => x.trim()); };
  const deeperContext = { sibling_repos: strList('sibling_repos'), read_only_docs: strList('read_only_docs'), read_only_logs: strList('read_only_logs'), mcp_servers: strList('mcp_servers') };

  const rawProvs = own(raw, 'providers'), defProv = isPlainObj(rawProvs) ? own(rawProvs, 'default') : undefined;
  if (!isPlainObj(rawProvs) || typeof defProv !== 'string' || !defProv) fail('providers.default is required', 'invalid_field', 'providers.default');
  const reviewer = own(rawProvs, 'reviewer') ?? '';
  if (typeof reviewer !== 'string') fail('providers.reviewer must be string', 'invalid_field', 'providers.reviewer');
  const providers = { default: defProv, reviewer }, defined = new Set();
  for (const [k, v] of Object.entries(rawProvs)) if (k !== 'default' && k !== 'reviewer') { providers[k] = validateProvider(k, v); defined.add(k); }
  if (!defined.has(providers.default)) fail(`providers.default "${providers.default}" is not defined`, 'invalid_field', 'providers.default');
  if (providers.reviewer && !defined.has(providers.reviewer)) fail(`providers.reviewer "${providers.reviewer}" is not defined`, 'invalid_field', 'providers.reviewer');

  return deepFreeze({
    mode, allow_same_family_in_observe: allowSame, require_cross_family_in_auto: reqCrossAuto, base, label,
    require_label: reqLabel, exclude_labels: [...new Set(rawExcl)],
    max_concurrent: reqInt(own(raw, 'max_concurrent') ?? 2, 1, 16, 'max_concurrent'),
    max_triage_per_tick: reqInt(own(raw, 'max_triage_per_tick') ?? 10, 1, 50, 'max_triage_per_tick'),
    max_turns: reqInt(own(raw, 'max_turns') ?? 25, 1, 100, 'max_turns'),
    timeout_minutes: reqInt(own(raw, 'timeout_minutes') ?? 30, 1, 240, 'timeout_minutes'),
    max_cost_usd: maxCost,
    max_repair_rounds: reqInt(own(raw, 'max_repair_rounds') ?? 3, 0, 5, 'max_repair_rounds'),
    buffer_minutes: reqInt(own(raw, 'buffer_minutes') ?? 0, 0, 10080, 'buffer_minutes'),
    max_open_prs: maxOpenPrs,
    appears_twice_action: appearsTwice,
    prompt_space_handoff: psHandoff,
    pr_style: prStyle,
    max_batch_size: maxBatch,
    closed_history_days: reqInt(own(raw, 'closed_history_days') ?? 120, 1, 365, 'closed_history_days'),
    verify_command: verifyCmd, merge_strategy: mergeStrategy, trusted_users: [...new Set(rawUsers)],
    protected_paths: [...new Set([...IMMUTABLE_PROTECTED_PATHS, ...rawProt])],
    hooks, metrics: { timezone: mTz, day_start: mDay, window: mWin }, resources, deeper_context: deeperContext, providers,
  });
}

function normalizeBaseRef(baseRef = 'main') {
  if (typeof baseRef !== 'string') fail('baseRef must be a string', 'invalid_base_ref', 'baseRef');
  const branch = baseRef.startsWith('origin/') ? baseRef.slice(7) : baseRef;
  if (!isValidBranchRef(branch)) fail(`Invalid baseRef "${baseRef}"`, 'invalid_base_ref', 'baseRef');
  return `origin/${branch}`;
}

function verifyGitBlob({ cwd, trustedRef, repoPath, exec, strict }) {
  const segs = repoPath.split('/'); let oid = null;
  for (let i = 0; i < segs.length; i += 1) {
    const p = segs.slice(0, i + 1).join('/'), isLeaf = i === segs.length - 1, raw = exec(['ls-tree', '--full-tree', '-z', trustedRef, '--', p], { cwd });
    if (typeof raw !== 'string') { if (strict) fail('gitExec must return string', 'untrusted_load_error'); return { found: true, oid: null }; }
    const entries = (strict ? raw.split('\0') : raw.split(/\0|\r?\n/)).filter(Boolean);
    if (entries.length === 0) return { found: !strict, oid: null };
    const m = entries.length === 1 ? /^(\d{6}) (blob|tree|commit) ([0-9a-f]{4,64})\t(.+)$/.exec(entries[0]) : null;
    if (!m || m[4] !== p) { if (strict) fail(`Malformed git ls-tree for ${trustedRef}:${p}`, 'untrusted_load_error'); return { found: true, oid: null }; }
    if (m[1] === '120000') fail(`Refusing git symlink "${p}" on ${trustedRef}`, 'symlink_rejected', 'name');
    if (!isLeaf) { if (m[1] !== '040000' || m[2] !== 'tree') return { found: !strict, oid: null }; }
    else if (m[2] !== 'blob' || (m[1] !== '100644' && m[1] !== '100755')) fail(`Refusing non-regular git entry "${p}" on ${trustedRef}`, 'untrusted_load_error', 'name');
    else oid = m[3];
  }
  return { found: true, oid };
}

function readFromOrigin({ cwd, trustedRef, repoPath, gitExec }) {
  const exec = gitExec ?? ((args, opts) => execFileSync('git', args, { ...opts, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024 }));
  try {
    const tree = gitExec ? null : verifyGitBlob({ cwd, trustedRef, repoPath, exec, strict: true });
    if (tree && !tree.found) return { found: false };
    const content = exec(tree?.oid ? ['cat-file', 'blob', tree.oid] : ['show', `${trustedRef}:${repoPath}`], { cwd });
    if (content == null) return { found: false };
    if (typeof content !== 'string') fail('gitExec must return string or null', 'untrusted_load_error');
    if (gitExec) { try { verifyGitBlob({ cwd, trustedRef, repoPath, exec, strict: false }); } catch (e) { if (e instanceof WorkflowValidationError) throw e; } }
    return { found: true, content };
  } catch (err) {
    if (err instanceof WorkflowValidationError) throw err;
    const msg = [err?.stderr, err?.message].filter(Boolean).map(v => (Buffer.isBuffer(v) ? v.toString('utf8') : String(v))).join('\n');
    if (err?.notFound === true || (err?.code !== 'ENOENT' && MISSING_GIT_RE.test(msg))) return { found: false };
    fail(`Failed to read trusted ${trustedRef}:${repoPath}`, 'untrusted_load_error', null, err);
  }
}

const bundledPath = name => fileURLToPath(new URL(`./playbooks/${name}`, import.meta.url));
const readBundled = name => readFileSync(bundledPath(name), 'utf8');
function detectOriginBranch(cwd, gitExec) {
  if (gitExec) return 'main';
  const exec = args => execFileSync('git', args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 65_536 }).trim();
  try { const sym = exec(['symbolic-ref', '--short', 'refs/remotes/origin/HEAD']), br = sym.startsWith('origin/') ? sym.slice(7) : ''; if (isValidBranchRef(br)) return br; } catch {}
  for (const cand of ['main', 'master']) { try { exec(['rev-parse', '--verify', '--quiet', `origin/${cand}^{commit}`]); return cand; } catch {} }
  return 'main';
}

export function loadWorkflow({ cwd = process.cwd(), baseRef, gitExec } = {}) {
  const trustedRef = normalizeBaseRef(baseRef !== undefined ? baseRef : detectOriginBranch(cwd, gitExec));
  const res = readFromOrigin({ cwd, trustedRef, repoPath: 'WORKFLOW.md', gitExec });
  const raw = res.found ? res.content : readBundled('WORKFLOW.md');
  const { frontmatter, body } = parseYamlFrontmatter(raw);
  if (!res.found && baseRef === undefined && frontmatter.base === 'main') frontmatter.base = trustedRef.slice(7);
  return { config: validateWorkflowConfig(frontmatter), body, source: res.found ? 'origin-base' : 'bundled', sourceRef: res.found ? `${trustedRef}:WORKFLOW.md` : 'bundled:WORKFLOW.md', raw };
}

export function loadPlaybook(name, { cwd = process.cwd(), baseRef, gitExec } = {}) {
  if (typeof name !== 'string' || !PLAYBOOK_SET.has(name)) fail(`Unknown playbook "${String(name)}"`, 'invalid_playbook_name', 'name');
  const trustedRef = normalizeBaseRef(baseRef !== undefined ? baseRef : detectOriginBranch(cwd, gitExec));
  const repoPath = name === 'WORKFLOW.md' ? 'WORKFLOW.md' : `.pdd/autopilot/${name}`;
  const res = readFromOrigin({ cwd, trustedRef, repoPath, gitExec });
  return { name, content: res.found ? res.content : readBundled(name), bundledFile: bundledPath(name), source: res.found ? 'origin-base' : 'bundled', sourceRef: res.found ? `${trustedRef}:${repoPath}` : `bundled:${name}` };
}

export function ejectPlaybook(name, { cwd = process.cwd(), force = false } = {}) {
  if (typeof name !== 'string' || !PLAYBOOK_SET.has(name)) fail(`Unknown playbook "${String(name)}"`, 'invalid_playbook_name', 'name');
  const rel = name === 'WORKFLOW.md' ? ['WORKFLOW.md'] : ['.pdd', 'autopilot', name];
  let cur = realpathSync(cwd);
  for (const seg of rel.slice(0, -1)) {
    cur = join(cur, seg); let st = null;
    try { st = lstatSync(cur); } catch (e) { if (e.code !== 'ENOENT') throw e; }
    if (!st) { mkdirSync(cur, { mode: 0o755 }); st = lstatSync(cur); }
    if (st.isSymbolicLink() || !st.isDirectory()) fail(`Refusing invalid parent "${seg}"`, st.isSymbolicLink() ? 'symlink_rejected' : 'invalid_target', 'cwd');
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
  const fd = openSync(target, flags, 0o644);
  try {
    if (!fstatSync(fd).isFile()) fail(`Target "${name}" is not a regular file`, 'invalid_target', 'name');
    writeSync(fd, readBundled(name), 0, 'utf8');
  } finally { closeSync(fd); }
  return { writtenPath: join(resolve(cwd), ...rel), overwritten: existed };
}
