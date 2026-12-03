// Prompt: prompts/autopilot/verify-gate.prompt.md

import { existsSync, lstatSync } from 'node:fs';
import { isAbsolute, join, posix, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { detectShadowBinaries, formatShadowBinaryError } from '../core/gate/prove-guards.mjs';
import { detectRepoTestCommand } from '../core/prove.mjs';
import { loadVerifyConfig } from '../core/verify-paths.mjs';
import { isCandidateScenarioJsonPath, isPddScenarioJsonFile } from '../shared/test-paths.mjs';
import { isLintableStoryPath } from '../story-lint.mjs';
import { FAIL_CLOSED_REDACTED, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';
import { IMMUTABLE_PROTECTED_PATHS } from './workflow-loader.mjs';
import { buildChildEnv, runBoundedProcess } from './workspace-runner.mjs';

const DEFAULT_PDD_BIN_PATH = fileURLToPath(new URL('../../bin/pdd.mjs', import.meta.url));
const SHA40_RE = /^[0-9a-f]{40}$/i, DRIVE_RE = /^[A-Za-z]:/, DOT_ESC = String.fromCharCode(1);
const SAFE_INLINE_ENV = new Set(['PYTHONPATH', 'NODE_ENV', 'CI', 'TZ', 'LANG', 'GOFLAGS', 'RUST_BACKTRACE', 'CARGO_TERM_COLOR']);

const own = (o, k) => (o !== null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const escDot = s => s.split('/').map(p => (p.startsWith('.') ? `${DOT_ESC}${p.slice(1)}` : p)).join('/');
const isSha40 = v => typeof v === 'string' && SHA40_RE.test(v);
const statSafe = p => { try { return lstatSync(p); } catch (e) { return own(e, 'code') === 'ENOENT' ? null : e; } };
const deepFreeze = v => { if (v !== null && typeof v === 'object' && !Object.isFrozen(v)) { for (const k of Object.keys(v)) deepFreeze(v[k]); Object.freeze(v); } return v; };
const makeReceipt = ({ headSha = null, baseSha = null, checkedAt, passed = false, reviewBeforeExecRequired = false, untrustedScriptEdits = [], checks = [] }) => deepFreeze({
  headSha, baseSha, checkedAt, passed: Boolean(passed), reviewBeforeExecRequired: Boolean(reviewBeforeExecRequired), untrustedScriptEdits: [...untrustedScriptEdits], checks: checks.map(c => ({ ...c })),
});

export function isPddRepo(worktreePath) {
  if (typeof worktreePath !== 'string' || !worktreePath) return false;
  return existsSync(join(worktreePath, 'pdd.json')) || existsSync(join(worktreePath, 'prompts')) || existsSync(join(worktreePath, 'user_stories'));
}

function normalizeRel(entry) {
  if (typeof entry !== 'string') return { safe: false, label: '<invalid-path-entry>' };
  const parts = entry.replaceAll('\\', '/').split('/');
  if (!entry.trim() || hasCtrl(entry) || entry.includes('"') || entry.startsWith('/') || entry.startsWith('\\') || DRIVE_RE.test(entry) || parts.includes('..')) {
    return { safe: false, label: redactOutbound(entry).trim() || '<unsafe-path>' };
  }
  const segs = parts.filter(s => s.length > 0 && s !== '.');
  return segs.length === 0 ? { safe: false, label: '<unsafe-path>' } : { safe: true, norm: segs.join('/'), segs };
}

function matchGlob(lowerPath, lowerGlob) {
  if (lowerGlob.endsWith('/**') && !lowerGlob.slice(0, -3).includes('*')) { const d = lowerGlob.slice(0, -3); return lowerPath === d || lowerPath.startsWith(`${d}/`); }
  const hit = (p, g) => posix.matchesGlob(p, g) || posix.matchesGlob(escDot(p), escDot(g));
  return hit(lowerPath, lowerGlob) || (!lowerGlob.includes('/') && hit(posix.basename(lowerPath), lowerGlob));
}

export function detectBuildScriptEdits(changedFiles, protectedPaths = IMMUTABLE_PROTECTED_PATHS) {
  if (!Array.isArray(changedFiles)) return { hasUntrustedScriptEdits: true, matchedFiles: ['<invalid-changed-files>'] };
  const globs = [...new Set([...IMMUTABLE_PROTECTED_PATHS, ...(Array.isArray(protectedPaths) ? protectedPaths : [])])].map(g => String(g).toLowerCase());
  const seen = new Set();
  for (const raw of ownItems(changedFiles)) {
    const p = normalizeRel(raw);
    if (!p.safe) seen.add(p.label);
    else if (p.segs.some(s => s.toLowerCase() === '.git') || globs.some(g => matchGlob(p.norm.toLowerCase(), g))) seen.add(p.norm);
  }
  const matchedFiles = [...seen];
  return { hasUntrustedScriptEdits: matchedFiles.length > 0, matchedFiles };
}

const hasStoryChanges = (changedFiles, wtRoot = null) => changedFiles.some(raw => {
  const p = normalizeRel(raw);
  if (!p.safe) return false;
  return isLintableStoryPath(p.norm) || (isCandidateScenarioJsonPath(p.norm) && (!wtRoot || isPddScenarioJsonFile(wtRoot, p.norm)));
});

function parseSafeCommand(rawCmd) {
  if (Array.isArray(rawCmd)) {
    const items = ownItems(rawCmd);
    if (!items.length || items.some(x => typeof x !== 'string' || hasCtrl(x)) || !items[0] || /\s/.test(items[0])) return { ok: false, reason: 'invalid verify_command array' };
    return { ok: true, bin: items[0], args: items.slice(1), envOverrides: {} };
  }
  if (typeof rawCmd !== 'string' || !rawCmd.trim() || hasCtrl(rawCmd) || /`|[$][({]/.test(rawCmd)) return { ok: false, reason: 'unsafe verify_command' };
  const s = rawCmd.trim(), tokens = [];
  let q = '', cur = '', has = false;
  for (let i = 0; i < s.length; i += 1) {
    const ch = s[i];
    if (!q) {
      if (';|&><()'.includes(ch)) return { ok: false, reason: `disallowed metachar "${ch}"` };
      if (/\s/.test(ch)) { if (has) { tokens.push(cur); cur = ''; has = false; } }
      else if (ch === '"' || ch === "'") { q = ch; has = true; }
      else { cur += ch; has = true; }
    } else if (ch === q) q = '';
    else cur += ch;
  }
  if (q) return { ok: false, reason: 'unclosed quote in verify_command' };
  if (has) tokens.push(cur);
  const envOverrides = {};
  let idx = 0;
  while (idx < tokens.length && /^[A-Za-z_][A-Za-z0-9_]*=/.test(tokens[idx])) {
    const eq = tokens[idx].indexOf('='), key = tokens[idx].slice(0, eq);
    if (!SAFE_INLINE_ENV.has(key)) return { ok: false, reason: `inline env "${key}" disallowed` };
    envOverrides[key] = tokens[idx++].slice(eq + 1);
  }
  return idx >= tokens.length ? { ok: false, reason: 'missing executable' } : { ok: true, bin: tokens[idx], args: tokens.slice(idx + 1), envOverrides };
}

function summarizeOutput(stdout, stderr, fallback, passed) {
  const lines = String(passed ? (stderr || stdout) : `${stdout}\n${stderr}`).slice(-16384).split(/\r?\n/).map(l => l.trim()).filter(Boolean);
  const raw = redactOutbound((passed ? lines.at(-1) : lines.slice(-10).join('\n')) || fallback || (passed ? 'ok' : 'failed'));
  if (raw === FAIL_CLOSED_REDACTED) return raw;
  const max = passed ? 500 : 1400;
  return raw.length <= max ? raw : `${raw.slice(0, max - 1)}…`;
}

const defaultExecFn = (bin, args, { cwd, env, timeoutMs }) => runBoundedProcess(bin, args, { cwd, env, timeoutMs, stallTimeoutMs: timeoutMs, graceMs: 500 });

async function runStep(execImpl, name, bin, args, { cwd, env, timeoutMs }) {
  const start = Date.now(), command = redactOutbound([bin, ...args].join(' '));
  let r;
  try {
    const raw = await execImpl(bin, args, { cwd, env, timeoutMs, maxBuffer: 8 * 1024 * 1024 });
    const code = own(raw, 'exitCode') ?? own(raw, 'status') ?? own(raw, 'code');
    r = { exitCode: Number.isInteger(code) ? code : null, stdout: String(own(raw, 'stdout') ?? ''), stderr: String(own(raw, 'stderr') ?? ''), timedOut: own(raw, 'timedOut') === true, signal: own(raw, 'exitSignal') ?? own(raw, 'signal') ?? null, error: own(raw, 'error')?.message ?? (typeof own(raw, 'error') === 'string' ? own(raw, 'error') : null) };
  } catch (err) { r = { exitCode: null, stdout: '', stderr: '', timedOut: false, signal: null, error: err?.message || String(err) }; }
  const passed = r.exitCode === 0 && !r.timedOut && !r.signal && !r.error;
  const fb = r.timedOut ? 'command timed out' : (r.signal ? `signal ${r.signal}` : (r.error || (passed ? 'ok' : `exit ${r.exitCode}`)));
  return { check: { name, command, exitCode: r.exitCode, durationMs: Math.max(0, Date.now() - start), passed, summary: summarizeOutput(r.stdout, r.stderr, fb, passed) }, stdout: r.stdout, passed };
}

export async function runVerifyGate(rawOpts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env === undefined ? process.env : opts.env;
  registerEnvSecrets(env);
  const rawNow = typeof opts.now === 'function' ? opts.now() : (opts.now ?? Date.now());
  const checkedAt = new Date(Number.isFinite(rawNow) ? rawNow : Date.now()).toISOString();
  const failEarly = (name, msg) => makeReceipt({ checkedAt, passed: false, checks: [{ name, command: name, exitCode: null, durationMs: 0, passed: false, summary: redactOutbound(msg) }] });
  if (!Number.isFinite(rawNow)) return failEarly('preflight-time', 'Invalid clock timestamp');
  const config = isPlainObj(opts.config) ? opts.config : {}, worktreePath = opts.worktreePath;
  if (typeof worktreePath !== 'string' || !worktreePath.trim() || hasCtrl(worktreePath)) return failEarly('preflight-worktree', 'Invalid worktreePath');
  const wtStat = statSafe(resolve(worktreePath));
  if (wtStat instanceof Error || wtStat?.isSymbolicLink() || (!opts.execFn && !wtStat?.isDirectory())) return failEarly('preflight-worktree', 'Invalid or symlink worktreePath');
  const rawBase = opts.baseRef ?? own(config, 'base') ?? 'main', branch = typeof rawBase === 'string' && rawBase.startsWith('origin/') ? rawBase.slice(7) : String(rawBase);
  const trustedBaseRef = `origin/${branch}`;
  if (!isSha40(opts.expectedHeadSha)) return failEarly('preflight-sha', 'expectedHeadSha must be a 40-hex SHA');
  const expectedSha = opts.expectedHeadSha.toLowerCase(), pddBin = opts.pddBinPath ?? DEFAULT_PDD_BIN_PATH;
  if (typeof pddBin !== 'string' || !isAbsolute(pddBin)) return failEarly('preflight-pdd-bin', 'pddBinPath must be absolute');
  const timeoutMs = Number.isFinite(opts.timeoutMs) && opts.timeoutMs > 0 ? opts.timeoutMs : ((own(config, 'timeout_minutes') ?? 30) * 60_000);
  const hasRealGit = Boolean(wtStat?.isDirectory() && statSafe(join(resolve(worktreePath), '.git')));
  const execImpl = opts.execFn ?? defaultExecFn, gitImpl = opts.gitExec ?? (hasRealGit ? defaultExecFn : execImpl);
  const childEnv = buildChildEnv({ baseEnv: env }), gitEnv = { ...childEnv, GIT_TERMINAL_PROMPT: '0' }, checks = [];
  const step = (n, b, a, e = childEnv) => runStep(execImpl, n, b, a, { cwd: worktreePath, env: e, timeoutMs });
  const gitStep = (n, a) => runStep(gitImpl, n, 'git', a, { cwd: worktreePath, env: gitEnv, timeoutMs });

  const stStep = await gitStep('git-status', ['status', '--porcelain']), dirty = stStep.stdout.split(/\r?\n/).filter(l => l.trim().length > 0);
  if (!stStep.passed || dirty.length > 0) { checks.push(dirty.length ? { ...stStep.check, passed: false, summary: `Working tree is dirty (${dirty.length} change(s))` } : stStep.check); return makeReceipt({ checkedAt, passed: false, checks }); }
  checks.push(stStep.check);

  const hdStep = await gitStep('git-head', ['rev-parse', '--verify', 'HEAD']), actualHeadSha = isSha40(hdStep.stdout.trim()) ? hdStep.stdout.trim().toLowerCase() : null;
  if (!hdStep.passed || actualHeadSha !== expectedSha) { checks.push({ ...hdStep.check, passed: false, summary: `HEAD SHA mismatch: expected ${expectedSha}, got ${actualHeadSha ?? 'invalid'}` }); return makeReceipt({ headSha: actualHeadSha, checkedAt, passed: false, checks }); }
  checks.push(hdStep.check);

  const bsStep = await gitStep('git-base', ['rev-parse', '--verify', trustedBaseRef]), baseSha = isSha40(bsStep.stdout.trim()) ? bsStep.stdout.trim().toLowerCase() : null;
  if (!bsStep.passed || !baseSha) { checks.push({ ...bsStep.check, passed: false, summary: `Invalid base SHA for ${trustedBaseRef}` }); return makeReceipt({ headSha: actualHeadSha, checkedAt, passed: false, checks }); }
  checks.push(bsStep.check);

  const dfStep = await gitStep('git-diff', ['diff', '--no-renames', '--name-only', '-z', `${trustedBaseRef}...HEAD`]);
  const changedFiles = (dfStep.stdout.includes('\0') ? dfStep.stdout.split('\0') : dfStep.stdout.split(/\r?\n/)).filter(Boolean);
  checks.push(dfStep.passed ? { ...dfStep.check, summary: redactOutbound(changedFiles.length ? changedFiles.join(', ').slice(0, 500) : '0 changed files') } : dfStep.check);
  if (!dfStep.passed) return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: false, checks });

  const scriptCheck = detectBuildScriptEdits(changedFiles, own(config, 'protected_paths'));
  if (scriptCheck.hasUntrustedScriptEdits && opts.reviewBeforeExecApproved !== true) {
    checks.push({ name: 'review-before-exec', command: 'detectBuildScriptEdits', exitCode: 1, durationMs: 0, passed: false, summary: `Protected build/config edits require review: ${scriptCheck.matchedFiles.join(', ')}` });
    return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: false, reviewBeforeExecRequired: true, untrustedScriptEdits: scriptCheck.matchedFiles, checks });
  }
  const shadowBins = hasRealGit ? detectShadowBinaries(worktreePath, { touchedFiles: changedFiles, baseSha }) : [];
  if (shadowBins.length > 0) {
    checks.push({ name: 'shadow-binaries', command: 'detectShadowBinaries', exitCode: 1, durationMs: 0, passed: false, summary: shadowBins.map(h => formatShadowBinaryError(h, { rerun: 'pdd prove' }).formatted).join('\n') });
    return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: false, untrustedScriptEdits: scriptCheck.matchedFiles, checks });
  }

  const storyEdited = hasStoryChanges(changedFiles, hasRealGit ? worktreePath : null);
  const pddRepo = opts.isPddRepo ?? (hasRealGit ? isPddRepo(worktreePath) : true);
  const focused = opts.testMode !== 'full_local';
  let pddProvePassed = false;
  if (pddRepo || storyEdited) {
    checks.push((await step('pdd-lint', process.execPath, [pddBin, 'lint', '--diff', trustedBaseRef])).check);
    if (opts.runPddTest === true || (opts.runPddTest !== false && storyEdited)) {
      checks.push((await step('pdd-test', process.execPath, [pddBin, 'test'])).check);
    }
    const baseVerifyCfg = hasRealGit ? loadVerifyConfig(worktreePath, { gitRef: trustedBaseRef }) : null;
    const hasTrustedVerify = Boolean(baseVerifyCfg && baseVerifyCfg.loadStatus !== 'absent');
    if (opts.runPddProve === true || (opts.runPddProve !== false && (!hasRealGit || hasTrustedVerify))) {
      const proveStep = await step('pdd-prove', process.execPath, [pddBin, 'prove', '--base', trustedBaseRef, ...(focused && baseVerifyCfg?.paths?.length > 0 ? ['--focused'] : [])]);
      checks.push(proveStep.check);
      pddProvePassed = proveStep.passed;
    }
  }
  const rawVerify = own(config, 'verify_command'), hasExplicit = typeof rawVerify === 'string' && rawVerify.trim() !== '';
  const shouldRunRepoTests = opts.runRepoTests !== false && (!pddProvePassed || hasExplicit);
  if (shouldRunRepoTests) {
    const resolvedVerify = hasExplicit ? rawVerify : detectRepoTestCommand(worktreePath, { env: childEnv });
    if (resolvedVerify) {
      const cmd = parseSafeCommand(resolvedVerify);
      if (cmd.ok) checks.push((await step('repo-tests', cmd.bin, cmd.args, { ...childEnv, ...cmd.envOverrides })).check);
      else checks.push({ name: 'repo-tests', command: redactOutbound(String(resolvedVerify)), exitCode: null, durationMs: 0, passed: false, summary: cmd.reason });
    }
  }

  const postHd = await gitStep('git-head-post', ['rev-parse', '--verify', 'HEAD']), postSha = isSha40(postHd.stdout.trim()) ? postHd.stdout.trim().toLowerCase() : null;
  checks.push(!postHd.passed || postSha !== actualHeadSha ? { ...postHd.check, passed: false, summary: `HEAD drifted during verify: expected ${actualHeadSha}` } : postHd.check);
  return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: checks.every(c => c.passed), reviewBeforeExecRequired: false, untrustedScriptEdits: scriptCheck.matchedFiles, checks });
}

export function verifyReceiptMatchesHead(receipt, headSha) {
  if (!isSha40(headSha)) return { valid: false, reason: 'invalid-head-sha' };
  if (!isPlainObj(receipt)) return { valid: false, reason: 'invalid-receipt' };
  if (!isSha40(own(receipt, 'headSha'))) return { valid: false, reason: 'invalid-receipt-head-sha' };
  if (own(receipt, 'reviewBeforeExecRequired') === true) return { valid: false, reason: 'review-before-exec-required' };
  if (own(receipt, 'passed') !== true) return { valid: false, reason: 'receipt-not-passed' };
  if (own(receipt, 'headSha').toLowerCase() !== headSha.toLowerCase()) return { valid: false, reason: 'head-sha-mismatch' };
  const checks = own(receipt, 'checks');
  if (checks !== undefined && (!Array.isArray(checks) || ownItems(checks).some(c => !isPlainObj(c) || own(c, 'passed') === false || (own(c, 'exitCode') !== undefined && own(c, 'exitCode') !== 0)))) {
    return { valid: false, reason: 'invalid-or-failed-checks' };
  }
  return { valid: true, reason: 'ok' };
}

// 5-line AI completeness closing lock (replaces deterministic Markdown phase parsers)
export function formatClosingLines(issueNumbers = [], reviewJson = null) {
  const nums = [...new Set((Array.isArray(issueNumbers) ? issueNumbers : []).filter(n => Number.isSafeInteger(n) && n > 0))];
  const allComplete = isPlainObj(reviewJson) && own(reviewJson, 'all_phases_complete') === true;
  if (allComplete) return { allComplete: true, lines: nums.map(n => `Closes #${n}`), remainingItems: [] };
  const remaining = isPlainObj(reviewJson) && Array.isArray(own(reviewJson, 'remaining_items')) ? own(reviewJson, 'remaining_items').filter(x => typeof x === 'string' && x.trim()).map(x => x.trim()) : [];
  const lines = [...nums.map(n => `Part of #${n}`), ...(remaining.length ? ['', '### Remaining items', ...remaining.map(r => `- [ ] ${r}`)] : [])];
  return { allComplete: false, lines, remainingItems: remaining };
}
