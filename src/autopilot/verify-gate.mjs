// Prompt: prompts/autopilot/verify-gate.prompt.md

import { execFile } from 'node:child_process';
import { lstatSync, mkdtempSync, rmSync, symlinkSync, unlinkSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { isAbsolute, join, posix, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { detectShadowBinaries, formatShadowBinaryError } from '../core/gate/prove-guards.mjs';
import { detectRepoTestCommand } from '../core/prove.mjs';
import { detectHostCapabilities, evaluatePerfBudget, extractPerfMetric, loadVerifyConfig, matchCapabilities, matchExternalChecks, matchPerfChecks } from '../core/verify-paths.mjs';
import { isCandidateScenarioJsonPath, isPddScenarioJsonFile } from '../shared/test-paths.mjs';
import { isLintableStoryPath } from '../story-lint.mjs';
import { FAIL_CLOSED_REDACTED, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';
import { buildChildEnv } from './workspace-runner.mjs';

const DEFAULT_PDD_BIN_PATH = fileURLToPath(new URL('../../bin/pdd.mjs', import.meta.url));
const SHA40_RE = /^[0-9a-f]{40}$/i, DRIVE_RE = /^[A-Za-z]:/, DOT_ESC = String.fromCharCode(1), MAX_SUMMARY = 500, MAX_FAIL_SUMMARY = 1500, MAX_FAIL_LINES = 12, MAX_TAIL = 16384;
const SAFE_INLINE_ENV = new Set(['PYTHONPATH', 'NODE_ENV', 'CI', 'TZ', 'LANG', 'GOFLAGS', 'RUST_BACKTRACE', 'CARGO_TERM_COLOR']);
export const UNTRUSTED_SCRIPT_GLOBS = Object.freeze((
  '**/pdd.json workflow.md .pdd/autopilot/** **/package.json **/.npmrc **/.yarnrc **/.yarnrc.yml **/.pnpmfile.cjs **/pnpm-workspace.yaml '
  + '**/vitest.config.* **/jest.config.* **/mocha.opts **/.mocharc.* **/ava.config.* **/playwright.config.* **/babel.config.* **/webpack.config.* '
  + '**/vite.config.* **/rollup.config.* **/esbuild.config.* **/tsup.config.* **/gulpfile.* **/gruntfile.* **/.oxlintrc.json **/.dependency-cruiser.* '
  + '**/eslint.config.* **/.eslintrc* **/biome.json **/biome.jsonc **/pyproject.toml **/setup.py **/setup.cfg **/pytest.ini **/tox.ini '
  + '**/noxfile.py **/conftest.py **/makefile **/gnumakefile **/justfile **/taskfile.yml **/taskfile.yaml **/rakefile **/cmakelists.txt '
  + '**/build.gradle **/build.gradle.kts **/settings.gradle **/settings.gradle.kts **/pom.xml **/meson.build **/build.bazel **/workspace.bazel '
  + '**/scripts/** **/tools/** **/*.sh **/*.bash **/*.zsh **/*.bat **/*.cmd **/*.ps1 **/cargo.toml **/build.rs **/.cargo/** **/gemfile **/package.swift **/gradlew **/run-test.rb **/ctesttestfile.cmake '
  + '**/go.mod **/dockerfile **/dockerfile.* **/docker-compose*.yml **/docker-compose*.yaml **/flake.nix **/shell.nix **/default.nix '
  + '.github/workflows/** .github/actions/** .gitlab-ci.yml .circleci/** .buildkite/** **/.husky/** **/.githooks/** '
  + '.gitmodules .gitattributes **/test/helpers/** **/tests/helpers/** **/test/setup.* **/tests/setup.* **/test/preload.* **/tests/preload.* '
  + '**/test/register.* **/tests/register.* **/test/global-setup.* **/tests/global-setup.*'
).split(' '));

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

function isValidBranchRef(ref) {
  if (typeof ref !== 'string' || !ref || ref.length > 200 || ref !== ref.trim() || hasCtrl(ref) || /\s/.test(ref)) return false;
  if (ref === '@' || ref === 'HEAD' || ref.startsWith('refs/') || /^[-/]|\/$|\.$|\/\/|\.\.|@\{|[:~^?*[\]\\;&|$`<>(){}'"]/.test(ref)) return false;
  return ref.split('/').every(s => s.length > 0 && !s.startsWith('.') && !s.endsWith('.lock'));
}
function normalizeSafeRelPath(entry) {
  if (typeof entry !== 'string') return { safe: false, label: '<invalid-path-entry>' };
  if (!entry.trim() || hasCtrl(entry) || entry.includes('"') || entry.startsWith('/') || entry.startsWith('\\') || DRIVE_RE.test(entry)) {
    return { safe: false, label: redactOutbound(entry).trim() || '<unsafe-path>' };
  }
  const rawParts = entry.replaceAll('\\', '/').split('/');
  if (rawParts.includes('..')) return { safe: false, label: redactOutbound(entry).trim() || '<unsafe-path>' };
  const segs = rawParts.filter(s => s.length > 0 && s !== '.'), rawPosix = entry.includes('\\') ? entry.split('/').filter(s => s.length > 0 && s !== '.').join('/') : null;
  return segs.length === 0 ? { safe: false, label: '<unsafe-path>' } : { safe: true, norm: segs.join('/'), segs, rawPosix: rawPosix || null };
}
function matchPattern(lowerPath, lowerGlob) {
  if (lowerGlob.startsWith('**/') && lowerGlob.endsWith('/**')) {
    const mid = lowerGlob.slice(3, -3);
    return lowerPath === mid || lowerPath.startsWith(`${mid}/`) || lowerPath.includes(`/${mid}/`) || lowerPath.endsWith(`/${mid}`);
  }
  if (lowerGlob.endsWith('/**') && !lowerGlob.slice(0, -3).includes('*')) {
    const dir = lowerGlob.slice(0, -3);
    return lowerPath === dir || lowerPath.startsWith(`${dir}/`);
  }
  const ep = escDot(lowerPath), eg = escDot(lowerGlob);
  if (lowerGlob.startsWith('**/') && !lowerGlob.slice(3).includes('/')) {
    const base = posix.basename(lowerPath), pat = lowerGlob.slice(3);
    return posix.matchesGlob(lowerPath, lowerGlob) || posix.matchesGlob(ep, eg) || posix.matchesGlob(base, pat) || posix.matchesGlob(escDot(base), escDot(pat));
  }
  return posix.matchesGlob(lowerPath, lowerGlob) || posix.matchesGlob(ep, eg);
}

export function detectBuildScriptEdits(changedFiles) {
  if (!Array.isArray(changedFiles)) return { hasUntrustedScriptEdits: true, matchedFiles: ['<invalid-changed-files>'] };
  const seen = new Set();
  for (let i = 0; i < changedFiles.length; i += 1) {
    const parsed = normalizeSafeRelPath(own(changedFiles, i));
    if (!parsed.safe) { seen.add(parsed.label); continue; }
    if (parsed.segs.some(s => s.toLowerCase() === '.git') || UNTRUSTED_SCRIPT_GLOBS.some(g => matchPattern(parsed.norm.toLowerCase(), g))) seen.add(parsed.norm);
    else if (parsed.rawPosix && UNTRUSTED_SCRIPT_GLOBS.some(g => matchPattern(parsed.rawPosix.toLowerCase(), g))) seen.add(parsed.rawPosix);
  }
  const matchedFiles = [...seen];
  return { hasUntrustedScriptEdits: matchedFiles.length > 0, matchedFiles };
}

function hasStoryChanges(changedFiles, realWorktreeRoot = null) {
  for (const raw of changedFiles) {
    const p = normalizeSafeRelPath(raw);
    if (!p.safe) continue;
    const base = p.segs.at(-1).toLowerCase(), head = p.segs[0].toLowerCase();
    if (isLintableStoryPath(p.norm)) return true;
    if (head === 'stories' && base.endsWith('.md') && base !== 'plan.md' && base !== 'readme.md') return true;
    if (isCandidateScenarioJsonPath(p.norm) && (!realWorktreeRoot || isPddScenarioJsonFile(realWorktreeRoot, p.norm))) return true;
  }
  return false;
}
function parseSafeCommand(rawCmd) {
  if (Array.isArray(rawCmd)) {
    const items = ownItems(rawCmd);
    if (items.length === 0 || items.some(x => typeof x !== 'string' || hasCtrl(x))) return { ok: false, reason: 'verify_command array must contain control-free strings' };
    if (!items[0] || /\s/.test(items[0]) || /[;|&><`()$=]/.test(items[0])) return { ok: false, reason: 'verify_command executable is invalid' };
    return { ok: true, bin: items[0], args: items.slice(1), envOverrides: {} };
  }
  if (typeof rawCmd !== 'string') return { ok: false, reason: 'verify_command must be a string or string array' };
  const s = rawCmd.trim();
  if (!s || hasCtrl(s)) return { ok: false, reason: 'verify_command is empty or contains control characters' };
  if (s.includes('`') || s.includes('$(') || s.includes('${')) return { ok: false, reason: 'shell substitution is not allowed in verify_command' };
  const tokens = [];
  let quote = null, cur = '', hasTok = false;
  for (let i = 0; i < s.length; i += 1) {
    const ch = s[i];
    if (!quote) {
      if (';|&><()'.includes(ch)) return { ok: false, reason: `shell metacharacter "${ch}" is not allowed in verify_command` };
      if (/\s/.test(ch)) { if (hasTok) { tokens.push(cur); cur = ''; hasTok = false; } }
      else if (ch === '\'' || ch === '"') { quote = ch; hasTok = true; }
      else { cur += ch; hasTok = true; }
    } else if (quote === '"' && ch === '\\' && i + 1 < s.length) cur += s[++i];
    else if (ch === quote) quote = null;
    else cur += ch;
  }
  if (quote !== null) return { ok: false, reason: 'unclosed quote in verify_command' };
  if (hasTok) tokens.push(cur);
  const envOverrides = {};
  let idx = 0;
  while (idx < tokens.length && /^[A-Za-z_][A-Za-z0-9_]*=/.test(tokens[idx])) {
    const eq = tokens[idx].indexOf('='), key = tokens[idx].slice(0, eq);
    if (!SAFE_INLINE_ENV.has(key)) return { ok: false, reason: `inline env override "${key}" is not allowed in verify_command` };
    envOverrides[key] = tokens[idx].slice(eq + 1); idx += 1;
  }
  return idx >= tokens.length || !tokens[idx] ? { ok: false, reason: 'verify_command missing executable' } : { ok: true, bin: tokens[idx], args: tokens.slice(idx + 1), envOverrides };
}
function summarizeOutput(stdout, stderr, errMsg = '', passed = true) {
  const linesOf = text => { const s = String(text ?? ''); return (s.length > MAX_TAIL ? s.slice(-MAX_TAIL) : s).split(/\0|\r?\n/).map(l => l.trim()).filter(Boolean); };
  if (passed) {
    const redacted = redactOutbound(linesOf(stderr).at(-1) || linesOf(stdout).at(-1) || String(errMsg ?? '').trim() || 'ok');
    return redacted === FAIL_CLOSED_REDACTED || redacted.length <= MAX_SUMMARY ? redacted : `${redacted.slice(0, MAX_SUMMARY - 1)}…`;
  }
  const raw = [...linesOf(stdout).slice(-MAX_FAIL_LINES * 2), ...linesOf(stderr).slice(-MAX_FAIL_LINES * 2)].slice(-MAX_FAIL_LINES * 2).join('\n') || String(errMsg ?? '').trim() || 'failed';
  const redacted = redactOutbound(raw);
  if (redacted === FAIL_CLOSED_REDACTED) return redacted;
  const lines = redacted.split('\n').map(l => l.trim()).filter(Boolean).slice(-MAX_FAIL_LINES);
  if (lines.length === 0) return 'failed';
  while (lines.length > 1 && lines.join('\n').length > MAX_FAIL_SUMMARY) lines.shift();
  const joined = lines.join('\n');
  return joined.length <= MAX_FAIL_SUMMARY ? joined : `${joined.slice(0, MAX_FAIL_SUMMARY - 1)}…`;
}
const defaultExecFn = (bin, args, { cwd, env, timeoutMs, maxBuffer }) => new Promise(res => {
  execFile(bin, args, { cwd, env, shell: false, encoding: 'utf8', timeout: timeoutMs, maxBuffer, killSignal: 'SIGTERM' }, (err, stdout = '', stderr = '') => {
    if (!err) return res({ exitCode: 0, stdout, stderr, timedOut: false, signal: null, error: null });
    return res({ exitCode: Number.isInteger(err.code) ? err.code : null, stdout, stderr, timedOut: Boolean(err.killed || err.code === 'ETIMEDOUT'), signal: err.signal ?? null, error: err.message || String(err) });
  });
});
function normalizeExecResult(raw) {
  if (!raw || typeof raw !== 'object') return { exitCode: null, stdout: '', stderr: '', timedOut: false, signal: null, error: 'invalid exec result' };
  const code = own(raw, 'exitCode') ?? own(raw, 'status') ?? own(raw, 'code'), errVal = own(raw, 'error');
  return {
    exitCode: Number.isInteger(code) ? code : null, stdout: String(own(raw, 'stdout') ?? ''), stderr: String(own(raw, 'stderr') ?? ''),
    timedOut: own(raw, 'timedOut') === true, signal: typeof own(raw, 'signal') === 'string' ? own(raw, 'signal') : null,
    error: errVal ? (typeof errVal === 'string' ? errVal : (own(errVal, 'message') || String(errVal))) : null,
  };
}
async function runStep(execImpl, name, bin, args, { cwd, env, timeoutMs }) {
  const start = Date.now(), command = redactOutbound([bin, ...args].join(' '));
  let r;
  try { r = normalizeExecResult(await execImpl(bin, args, { cwd, env, timeoutMs, maxBuffer: 8 * 1024 * 1024 })); }
  catch (err) { r = { exitCode: null, stdout: '', stderr: '', timedOut: false, signal: null, error: err?.message || String(err) }; }
  const passed = r.exitCode === 0 && !r.timedOut && !r.signal && !r.error;
  const fallback = r.timedOut ? 'command timed out' : (r.signal ? `terminated by ${r.signal}` : (r.error || (passed ? 'ok' : `exit ${r.exitCode}`)));
  return { check: { name, command, exitCode: r.exitCode, durationMs: Math.max(0, Date.now() - start), passed, summary: summarizeOutput(r.stdout, r.stderr, fallback, passed) }, stdout: r.stdout, passed };
}

export async function runVerifyGate(rawOpts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env === undefined ? process.env : opts.env;
  registerEnvSecrets(env);
  const rawNow = typeof opts.now === 'function' ? opts.now() : (opts.now ?? Date.now()), nowValid = Number.isFinite(rawNow) && Math.abs(rawNow) <= 8.64e15;
  const checkedAt = new Date(nowValid ? rawNow : Date.now()).toISOString();
  const failEarly = (name, msg) => makeReceipt({ checkedAt, passed: false, checks: [{ name, command: name, exitCode: null, durationMs: 0, passed: false, summary: redactOutbound(msg) }] });
  if (!nowValid) return failEarly('preflight-time', 'Invalid clock timestamp');
  if (opts.config !== undefined && opts.config !== null && !isPlainObj(opts.config)) return failEarly('preflight-config', 'config must be a plain object');
  if (opts.execFn !== undefined && typeof opts.execFn !== 'function') return failEarly('preflight-exec', 'execFn must be a function');
  if (opts.gitExec !== undefined && typeof opts.gitExec !== 'function') return failEarly('preflight-exec', 'gitExec must be a function');
  const config = opts.config ?? {}, worktreePath = opts.worktreePath;
  if (typeof worktreePath !== 'string' || !worktreePath.trim() || hasCtrl(worktreePath)) return failEarly('preflight-worktree', 'Invalid worktreePath');
  const wtStat = statSafe(resolve(worktreePath));
  if (wtStat instanceof Error) return failEarly('preflight-worktree', `Unable to inspect worktreePath: ${wtStat.message}`);
  if (wtStat?.isSymbolicLink()) return failEarly('preflight-worktree', 'worktreePath must not be a symlink');
  if (!opts.execFn && !wtStat?.isDirectory()) return failEarly('preflight-worktree', 'worktreePath must be an existing directory');
  const rawBase = opts.baseRef ?? own(config, 'base') ?? 'main', branch = typeof rawBase === 'string' && rawBase.startsWith('origin/') ? rawBase.slice(7) : rawBase;
  if (typeof rawBase !== 'string' || !isValidBranchRef(branch)) return failEarly('preflight-base', `Invalid baseRef "${String(rawBase)}"`);
  const trustedBaseRef = `origin/${branch}`;
  if (!isSha40(opts.expectedHeadSha)) return failEarly('preflight-sha', 'expectedHeadSha must be a 40-hex commit SHA');
  const expectedSha = opts.expectedHeadSha.toLowerCase(), pddBin = opts.pddBinPath === undefined ? DEFAULT_PDD_BIN_PATH : opts.pddBinPath;
  if (typeof pddBin !== 'string' || !pddBin.trim() || hasCtrl(pddBin) || !isAbsolute(pddBin)) return failEarly('preflight-pdd-bin', 'pddBinPath must be an absolute path');
  const cfgMin = own(config, 'timeout_minutes'), timeoutMs = Number.isFinite(opts.timeoutMs) && opts.timeoutMs > 0
    ? Math.min(240 * 60_000, Math.max(50, Math.floor(opts.timeoutMs)))
    : (Number.isFinite(cfgMin) && cfgMin > 0 ? Math.min(240, Math.max(1, cfgMin)) * 60_000 : 30 * 60_000);
  const gitDot = wtStat?.isDirectory() ? statSafe(join(resolve(worktreePath), '.git')) : null;
  if (gitDot instanceof Error || gitDot?.isSymbolicLink()) return failEarly('preflight-worktree', gitDot instanceof Error ? `Unable to inspect worktree .git: ${gitDot.message}` : 'worktree .git must not be a symlink');
  const hasRealGit = Boolean(gitDot && (gitDot.isDirectory() || gitDot.isFile()));
  const execImpl = opts.execFn ?? defaultExecFn, gitImpl = opts.gitExec ?? (hasRealGit ? defaultExecFn : execImpl), childEnv = buildChildEnv({ baseEnv: env }), gitEnv = { ...childEnv, GIT_TERMINAL_PROMPT: '0' }, checks = [];
  const step = (n, b, a, e = childEnv, o = {}) => runStep(execImpl, n, b, a, { cwd: o.cwd ?? worktreePath, env: e, timeoutMs: o.timeoutMs ?? timeoutMs });
  const gitStep = (n, a) => runStep(gitImpl, n, 'git', a, { cwd: worktreePath, env: gitEnv, timeoutMs });
  const stStep = await gitStep('git-status', ['status', '--porcelain']), dirty = stStep.stdout.split(/\r?\n/).filter(l => l.trim().length > 0);
  if (!stStep.passed || dirty.length > 0) {
    checks.push(dirty.length > 0 && stStep.passed ? { ...stStep.check, passed: false, summary: `Working tree is dirty (${dirty.length} uncommitted change(s))` } : stStep.check);
    return makeReceipt({ checkedAt, passed: false, checks });
  }
  checks.push(stStep.check);
  const hdStep = await gitStep('git-head', ['rev-parse', '--verify', 'HEAD']), rawHd = hdStep.stdout.trim(), actualHeadSha = isSha40(rawHd) ? rawHd.toLowerCase() : null;
  if (!hdStep.passed || actualHeadSha !== expectedSha) {
    checks.push(hdStep.passed ? { ...hdStep.check, passed: false, summary: `HEAD SHA mismatch: expected ${expectedSha}, got ${actualHeadSha ?? 'invalid'}` } : hdStep.check);
    return makeReceipt({ headSha: actualHeadSha, checkedAt, passed: false, checks });
  }
  checks.push(hdStep.check);
  const bsStep = await gitStep('git-base', ['rev-parse', '--verify', trustedBaseRef]), rawBs = bsStep.stdout.trim(), baseSha = isSha40(rawBs) ? rawBs.toLowerCase() : null;
  if (!bsStep.passed || !baseSha) {
    checks.push(bsStep.passed ? { ...bsStep.check, passed: false, summary: `Invalid base SHA for ${trustedBaseRef}` } : bsStep.check);
    return makeReceipt({ headSha: actualHeadSha, baseSha: null, checkedAt, passed: false, checks });
  }
  checks.push(bsStep.check);
  const dfStep = await gitStep('git-diff', ['diff', '--no-renames', '--name-only', '-z', `${trustedBaseRef}...HEAD`]);
  checks.push(dfStep.check);
  if (!dfStep.passed) return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: false, checks });
  const changedFiles = (dfStep.stdout.includes('\0') ? dfStep.stdout.split('\0') : dfStep.stdout.split(/\r?\n/)).filter(l => l.length > 0), scriptCheck = detectBuildScriptEdits(changedFiles);
  if (scriptCheck.hasUntrustedScriptEdits && opts.reviewBeforeExecApproved !== true) {
    checks.push({ name: 'review-before-exec', command: 'detectBuildScriptEdits', exitCode: 1, durationMs: 0, passed: false, summary: redactOutbound(`Untrusted build/test script edits require review-before-exec: ${scriptCheck.matchedFiles.join(', ')}`) });
    return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: false, reviewBeforeExecRequired: true, untrustedScriptEdits: scriptCheck.matchedFiles, checks });
  }
  if (scriptCheck.hasUntrustedScriptEdits) checks.push({ name: 'review-before-exec', command: 'detectBuildScriptEdits', exitCode: 0, durationMs: 0, passed: true, summary: 'review-before-exec approved for script edits' });
  if (hasRealGit) {
    const shadowBins = detectShadowBinaries(worktreePath, { touchedFiles: changedFiles, baseSha });
    if (shadowBins.length > 0) {
      const shadowSummary = shadowBins.map(hit => formatShadowBinaryError(hit, { rerun: 'pdd prove' }).formatted).join('\n');
      checks.push({ name: 'shadow-binaries', command: 'detectShadowBinaries', exitCode: 1, durationMs: 0, passed: false, summary: redactOutbound(shadowSummary) });
      return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: false, reviewBeforeExecRequired: false, untrustedScriptEdits: scriptCheck.matchedFiles, checks });
    }
  }
  checks.push((await step('pdd-lint', process.execPath, [pddBin, 'lint', '--diff', trustedBaseRef])).check);
  if (opts.runPddTest === true || (opts.runPddTest !== false && hasStoryChanges(changedFiles, hasRealGit ? worktreePath : null))) checks.push((await step('pdd-test', process.execPath, [pddBin, 'test'])).check);
  const baseVerifyCfg = hasRealGit ? loadVerifyConfig(worktreePath, { gitRef: trustedBaseRef }) : null;
  const hasTrustedVerify = Boolean(baseVerifyCfg && baseVerifyCfg.loadStatus !== 'absent');
  const shouldProve = opts.runPddProve === true || (opts.runPddProve !== false && (!hasRealGit || hasTrustedVerify));
  if (shouldProve) checks.push((await step('pdd-prove', process.execPath, [pddBin, 'prove', '--base', trustedBaseRef, ...(baseVerifyCfg?.paths?.length > 0 ? ['--focused'] : [])])).check);
  const rawVerify = own(config, 'verify_command'), hasExplicitVerify = rawVerify !== undefined && rawVerify !== null && !(typeof rawVerify === 'string' && rawVerify.trim() === '');
  const resolvedVerify = hasExplicitVerify ? rawVerify : (shouldProve && hasTrustedVerify ? null : detectRepoTestCommand(worktreePath, { env: childEnv }));
  if (resolvedVerify !== null) {
    const cmd = parseSafeCommand(resolvedVerify);
    checks.push(cmd.ok ? (await step('repo-tests', cmd.bin, cmd.args, { ...childEnv, ...cmd.envOverrides })).check : { name: 'repo-tests', command: redactOutbound(String(resolvedVerify)), exitCode: null, durationMs: 0, passed: false, summary: redactOutbound(cmd.reason) });
  }
  const pushFail = (name, cmd, summary, exitCode = null, durationMs = 0) => checks.push({ name, command: redactOutbound(cmd), exitCode, durationMs, passed: false, summary: redactOutbound(summary) });
  const hasOptVerify = opts.verifyConfig !== undefined && opts.verifyConfig !== null;
  const hookVerifyCfg = hasOptVerify ? (isPlainObj(opts.verifyConfig) ? loadVerifyConfig(opts.verifyConfig) : { loadStatus: 'invalid', errors: ['verifyConfig must be a plain object'] }) : baseVerifyCfg;
  if (hookVerifyCfg?.loadStatus === 'invalid' || hookVerifyCfg?.loadStatus === 'unreadable') pushFail('verify-config', 'pdd.json', hookVerifyCfg.errors?.join('; ') || `verify config ${hookVerifyCfg.loadStatus}`);
  else if (hookVerifyCfg?.loadStatus === 'ok') {
    const extMatches = matchExternalChecks(hookVerifyCfg, changedFiles), perfMatches = matchPerfChecks(hookVerifyCfg, changedFiles);
    const allNeeds = [...extMatches, ...perfMatches].flatMap(r => r.needs ?? []), capState = allNeeds.length ? detectHostCapabilities(allNeeds, { env, capabilities: opts.capabilities }) : { available: new Set(), checked: {} };
    const checkHook = (pfx, r) => {
      const mc = matchCapabilities(r.needs, capState), cmd = parseSafeCommand(r.run);
      if (!mc.satisfied) { pushFail(`${pfx}:${r.id}`, r.run, `missing host capability: ${mc.missing.join(', ')}`); return null; }
      if (!cmd.ok) { pushFail(`${pfx}:${r.id}`, r.run, cmd.reason); return null; }
      return cmd;
    };
    for (const r of extMatches) { const cmd = checkHook('external', r); if (cmd) checks.push((await step(`external:${r.id}`, cmd.bin, cmd.args, { ...childEnv, ...cmd.envOverrides }, { timeoutMs: Math.min(timeoutMs, r.timeoutMs ?? timeoutMs) })).check); }
    const runnablePerf = perfMatches.map(r => ({ r, cmd: checkHook('perf', r) })).filter(x => x.cmd);
    if (runnablePerf.length > 0) {
      let baseWt = null, tmpParent = null, linkedNm = null, baseErr = null;
      if (opts.baseWorktreePath !== undefined && opts.baseWorktreePath !== null) {
        const bSt = typeof opts.baseWorktreePath === 'string' && opts.baseWorktreePath.trim() && !hasCtrl(opts.baseWorktreePath) ? statSafe(resolve(opts.baseWorktreePath)) : null;
        if (bSt && !(bSt instanceof Error) && !bSt.isSymbolicLink() && bSt.isDirectory()) baseWt = resolve(opts.baseWorktreePath); else baseErr = 'invalid baseWorktreePath';
      } else if (hasRealGit) {
        try { tmpParent = mkdtempSync(join(tmpdir(), 'pdd-verify-perf-')); } catch (e) { baseErr = `unable to create temp dir: ${e?.message || e}`; }
        if (tmpParent) {
          const wtDst = join(tmpParent, 'base'), addRes = await gitStep('git-perf-base-add', ['worktree', 'add', '--detach', wtDst, baseSha]);
          if (addRes.passed) {
            baseWt = wtDst; const nmSrc = join(resolve(worktreePath), 'node_modules'), nmDst = join(wtDst, 'node_modules'), nmSt = statSafe(nmSrc);
            const nmTouched = changedFiles.some(f => /(?:^|\/)(?:package\.json|package-lock\.json|npm-shrinkwrap\.json|pnpm-lock\.yaml|yarn\.lock|bun\.lockb?)(?:$|\/)|(?:^|\/)node_modules(?:\/|$)/i.test(f));
            if (nmSt && !(nmSt instanceof Error) && !nmSt.isSymbolicLink() && nmSt.isDirectory() && !statSafe(nmDst) && !nmTouched) { try { symlinkSync(nmSrc, nmDst, 'dir'); linkedNm = nmDst; } catch {} }
          } else { try { rmSync(tmpParent, { recursive: true, force: true }); } catch {} try { await gitStep('git-perf-base-prune', ['worktree', 'prune']); } catch {} tmpParent = null; baseErr = `unable to create base worktree: ${addRes.check.summary}`; }
        }
      } else baseErr = 'base worktree unavailable for perf comparison';
      try {
        for (const { r, cmd } of runnablePerf) {
          if (baseErr || !baseWt) { pushFail(`perf:${r.id}`, r.run, baseErr || 'base worktree unavailable'); continue; }
          const pEnv = { ...childEnv, ...cmd.envOverrides }, pTimeout = Math.min(timeoutMs, r.timeoutMs ?? timeoutMs), baseVals = [], headVals = []; let totalDur = 0, sampleFail = null, sampleCode = 1;
          for (let i = 0; i < r.samples && !sampleFail; i += 1) {
            for (const [side, dir, dest] of [['base', baseWt, baseVals], ['head', worktreePath, headVals]]) {
              const sRun = await step(`perf:${r.id}:${side}`, cmd.bin, cmd.args, pEnv, { cwd: dir, timeoutMs: pTimeout }); totalDur += sRun.check.durationMs;
              const m = sRun.passed ? extractPerfMetric(r.metric, { durationMs: sRun.check.durationMs, stdout: sRun.stdout }) : null;
              if (!sRun.passed || !m?.ok) { sampleFail = `${side} sample ${i + 1}: ${sRun.passed ? m.reason : sRun.check.summary}`; sampleCode = sRun.passed ? 1 : sRun.check.exitCode; break; }
              dest.push(m.value);
            }
          }
          if (sampleFail) { pushFail(`perf:${r.id}`, r.run, sampleFail, sampleCode, totalDur); continue; }
          const ev = evaluatePerfBudget({ baseSamples: baseVals, headSamples: headVals, maxRegressionPct: r.maxRegressionPct, maxAbsoluteMs: r.maxAbsoluteMs, minDeltaMs: r.minDeltaMs, metric: r.metric });
          checks.push({ name: `perf:${r.id}`, command: redactOutbound(r.run), exitCode: ev.passed ? 0 : 1, durationMs: totalDur, passed: ev.passed, summary: redactOutbound(ev.summary) });
        }
      } finally {
        if (linkedNm) { try { if (statSafe(linkedNm)?.isSymbolicLink()) unlinkSync(linkedNm); } catch {} }
        if (tmpParent) { let rmOk = false; if (baseWt) { try { rmOk = (await gitStep('git-perf-base-rm', ['worktree', 'remove', '--force', baseWt])).passed; } catch {} } try { rmSync(tmpParent, { recursive: true, force: true }); } catch {} if (!rmOk) { try { await gitStep('git-perf-base-prune', ['worktree', 'prune']); } catch {} } }
      }
    }
  }
  const postHd = await gitStep('git-head-post', ['rev-parse', '--verify', 'HEAD']), postSha = isSha40(postHd.stdout.trim()) ? postHd.stdout.trim().toLowerCase() : null;
  checks.push(!postHd.passed || postSha !== actualHeadSha ? { ...postHd.check, passed: false, summary: `HEAD SHA drifted during verification: expected ${actualHeadSha}, got ${postSha ?? 'invalid'}` } : postHd.check);
  return makeReceipt({ headSha: actualHeadSha, baseSha, checkedAt, passed: checks.every(c => c.passed), reviewBeforeExecRequired: false, untrustedScriptEdits: scriptCheck.matchedFiles, checks });
}

export function verifyReceiptMatchesHead(receipt, headSha) {
  if (!isSha40(headSha)) return { valid: false, reason: 'invalid-head-sha' };
  if (!isPlainObj(receipt)) return { valid: false, reason: 'invalid-receipt' };
  const receiptSha = own(receipt, 'headSha'), rbe = own(receipt, 'reviewBeforeExecRequired');
  if (!isSha40(receiptSha)) return { valid: false, reason: 'invalid-receipt-head-sha' };
  if (rbe === true) return { valid: false, reason: 'review-before-exec-required' };
  if (rbe !== undefined && rbe !== false) return { valid: false, reason: 'invalid-review-before-exec-flag' };
  if (own(receipt, 'passed') !== true) return { valid: false, reason: 'receipt-not-passed' };
  if (receiptSha.toLowerCase() !== headSha.toLowerCase()) return { valid: false, reason: 'head-sha-mismatch' };
  const checks = own(receipt, 'checks');
  if (checks !== undefined) {
    if (!Array.isArray(checks)) return { valid: false, reason: 'invalid-or-failed-checks' };
    for (const c of ownItems(checks)) {
      const name = isPlainObj(c) ? own(c, 'name') : null, passed = isPlainObj(c) ? own(c, 'passed') : null, code = isPlainObj(c) ? own(c, 'exitCode') : undefined;
      if (typeof name !== 'string' || !name.trim() || passed === false || (passed !== undefined && typeof passed !== 'boolean') || (code !== undefined && code !== 0) || (passed !== true && code !== 0)) return { valid: false, reason: 'invalid-or-failed-checks' };
    }
  }
  const baseSha = own(receipt, 'baseSha'), checkedAt = own(receipt, 'checkedAt'), edits = own(receipt, 'untrustedScriptEdits');
  if (baseSha !== undefined && baseSha !== null && !isSha40(baseSha)) return { valid: false, reason: 'invalid-receipt-base-sha' };
  if (checkedAt !== undefined && (typeof checkedAt !== 'string' || !Number.isFinite(Date.parse(checkedAt)))) return { valid: false, reason: 'invalid-checked-at' };
  if (edits !== undefined && (!Array.isArray(edits) || ownItems(edits).some(x => typeof x !== 'string'))) return { valid: false, reason: 'invalid-untrusted-script-edits' };
  return { valid: true, reason: 'ok' };
}
