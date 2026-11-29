// Prompt: prompts/autopilot-v2/workspace-runner.prompt.md

import { execFileSync, spawn as defaultSpawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { lstatSync, mkdirSync, realpathSync, rmSync } from 'node:fs';
import { basename, dirname, join, resolve, sep } from 'node:path';
import { autopilotStateRoot, shortHash } from '../../shared/state-dir.mjs';
import { acquireProviderAccount, releaseProviderAccount } from './account-pool-adapter.mjs';
import { buildProviderInvocation, parseProviderOutput } from './providers.mjs';
import { redactJsonLine, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';

const BASE_ALLOW_KEYS = new Set(['HOME', 'PATH', 'USER', 'LOGNAME', 'SHELL', 'TMPDIR', 'LANG', 'TERM', 'COLORTERM', 'TZ', 'HTTP_PROXY', 'HTTPS_PROXY', 'NO_PROXY', 'ALL_PROXY', 'http_proxy', 'https_proxy', 'no_proxy', 'all_proxy', 'SSL_CERT_FILE', 'SSL_CERT_DIR', 'NODE_EXTRA_CA_CERTS']);
const BASE_PREFIX_RE = /^(?:LC|XDG)_[A-Z0-9_]+$/, PROTO_KEYS = new Set(['__proto__', 'constructor', 'prototype']);
const PROVIDER_SCOPED_ALL = new Set(['CODEX_HOME', 'CLAUDE_CONFIG_DIR', 'GEMINI_CLI_HOME', 'ANTIGRAVITY_APP_DATA_DIR', 'AGY_HOME', 'PDD_CLOUD_STEP_ISOLATED', 'ANTHROPIC_BASE_URL', 'OPENAI_BASE_URL', 'GOOGLE_GENAI_USE_VERTEXAI', 'GOOGLE_GENAI_USE_GCA']);
const EMPTY_SET = new Set();
const PROVIDER_SCOPED_MAP = {
  codex: new Set(['CODEX_HOME', 'PDD_CODEX_GATEWAY_GRANT', 'OPENAI_BASE_URL', 'PDD_CLOUD_STEP_ISOLATED']),
  claude: new Set(['CLAUDE_CONFIG_DIR', 'ANTHROPIC_BASE_URL', 'PDD_CLOUD_STEP_ISOLATED']),
  gemini: new Set(['GEMINI_CLI_HOME', 'GOOGLE_GENAI_USE_VERTEXAI', 'GOOGLE_GENAI_USE_GCA', 'PDD_CLOUD_STEP_ISOLATED']),
  agy: new Set(['ANTIGRAVITY_APP_DATA_DIR', 'AGY_HOME', 'PDD_CLOUD_STEP_ISOLATED']),
};
const FORBIDDEN_ENV_RE = /^(?:GH_TOKEN|GITHUB_TOKEN|GITHUB_PAT|GH_.*|GITHUB_.*|PDD_.*TOKEN.*|NPM_TOKEN|NODE_AUTH_TOKEN|HF_TOKEN|DATABASE_PASSWORD|AWS_.*|SLACK_.*|DISCORD_.*|SSH_AUTH_SOCK|SSH_AGENT_PID|BASH_ENV|ENV|LD_PRELOAD|DYLD_.*|NODE_OPTIONS|GIT_ASKPASS|SSH_ASKPASS|PDD_TEST_ENV_.*|PDD_AUTOPILOT_CONTEXT|PDD_AGENT_SESSION|CLAUDECODE|CLAUDE_CODE_.*|CLAUDE_PID|CODEX_THREAD_ID|CODEX_SANDBOX.*|GEMINI_CLI_SESSION.*|AGY_SESSION.*|OPENAI_API_KEY|AZURE_OPENAI_API_KEY|CODEX_API_KEY|CODEX_ACCESS_TOKEN|CODEX_CONNECTORS_TOKEN|ANTHROPIC_API_KEY|ANTHROPIC_AUTH_TOKEN|GEMINI_API_KEY|GOOGLE_API_KEY|GOOGLE_APPLICATION_CREDENTIALS)$|(?:^|_)(?:TOKEN|SECRET|PASSWORD|PASSWD|CREDENTIAL|API_KEY|PRIVATE_KEY|ACCESS_KEY|WEBHOOK)$/i;
const OUTAGE_ERR_CODES = new Set(['ECONNREFUSED', 'ECONNRESET', 'ETIMEDOUT', 'ENOTFOUND', 'EAI_AGAIN', 'EHOSTUNREACH', 'ENETUNREACH', 'EPIPE', 'ECONNABORTED', 'UND_ERR_CONNECT_TIMEOUT', 'UND_ERR_SOCKET', 'ENOENT', 'EACCES', 'all_cooling', 'account_unavailable', 'rate_limited', 'auth_failed']);
const STDERR_ERRNO_RE = /\b(ECONNREFUSED|ECONNRESET|ETIMEDOUT|ENOTFOUND|EAI_AGAIN|EHOSTUNREACH|ENETUNREACH|ENOENT)\b/;
const STDERR_HTTP_RE = /\b(?:HTTP(?:\/[0-9.]+)?|status(?:\s+code)?)\s*[:=]?\s*(401|403|429|500|502|503|504|529)\b|"status"\s*:\s*(401|403|429|500|502|503|504|529)\b|\b(?:(401)\s+Unauthorized|(403)\s+Forbidden|(429)\s+Too\s+Many\s+Requests|(500)\s+Internal\s+Server\s+Error|(502)\s+Bad\s+Gateway|(503)\s+Service\s+Unavailable|(504)\s+Gateway\s+Timeout)\b/i;
const STDERR_CODE_RE = /\b(rate_limit_exceeded|insufficient_quota|overloaded_error|service_unavailable|authentication_error|authentication[\s_]+(?:failed|required)|invalid_api_key|token_expired|reauth_required|all_cooling|resource_exhausted)\b/i;
const SHA_RE = /^[0-9a-f]{40}(?:[0-9a-f]{24})?$/i, NONCE_RE = /^[a-z0-9][a-z0-9-]{0,31}$/;

const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const fail = (msg, code) => { throw Object.assign(new Error(msg), { code }); };
const num = v => (typeof v === 'number' && Number.isFinite(v) ? v : null);
const clamp = (v, lo, hi, fb) => (num(v) !== null ? Math.min(hi, Math.max(lo, v)) : fb);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const resolveNowMs = now => { const v = typeof now === 'function' ? now() : (now ?? Date.now()); return num(v) ?? Date.now(); };
const isGroupAlive = pid => { if (!Number.isInteger(pid) || pid <= 0) return false; try { process.kill(-pid, 0); return true; } catch (e) { return e?.code === 'EPERM'; } };

function isValidBranchRef(ref) {
  if (typeof ref !== 'string' || !ref || ref.length > 200 || ref !== ref.trim() || hasCtrl(ref) || /\s/.test(ref)) return false;
  if (ref === '@' || ref === 'HEAD' || ref.startsWith('refs/')) return false;
  if (/^[-/]|\/$|\.$|\/\/|\.\.|@\{|[:~^?*[\]\\;&|$`<>(){}'"]/.test(ref)) return false;
  return ref.split('/').every(s => s.length > 0 && !s.startsWith('.') && !s.endsWith('.lock'));
}

function makeGitRunner(repoRoot, env, gitExec) {
  const gitEnv = { ...buildChildEnv({ baseEnv: env }), GIT_TERMINAL_PROMPT: '0' };
  return args => (gitExec ? gitExec(args, { cwd: repoRoot, env: gitEnv }) : execFileSync('git', args, { cwd: repoRoot, env: gitEnv, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024 }));
}

function statSafe(p) { try { return lstatSync(p); } catch (e) { if (e?.code === 'ENOENT') return null; throw e; } }

function assertRealRepoDir(repoRoot) {
  if (typeof repoRoot !== 'string' || !repoRoot || hasCtrl(repoRoot)) fail('repoRoot must be a valid directory path', 'invalid_repo_root');
  let real; try { real = realpathSync(repoRoot); } catch { fail('repoRoot does not exist', 'invalid_repo_root'); }
  if (!lstatSync(real).isDirectory()) fail('repoRoot must be a directory', 'invalid_repo_root');
  return real;
}

function runBoundedProcess(bin, args, opts) {
  const { cwd, env, stdinText = '', timeoutMs, stallTimeoutMs, graceMs = 500, maxOutputBytes = 8 * 1024 * 1024, onStdoutLine, signal, spawnFn, killFn } = opts;
  const spawnImpl = spawnFn ?? defaultSpawn, nativePosix = !spawnFn && process.platform !== 'win32', start = Date.now();
  return new Promise(res => {
    let stdout = '', stderr = '', lineBuf = '', outB = 0, errB = 0, childExited = false, stopped = false, done = false;
    let timedOut = false, stalled = false, aborted = false, outputLimitExceeded = false, capExceeded = null, error = null;
    let exitCode = null, exitSignal = null, killTimer = null, stallTimer = null, reapTimer = null, postExitTimer = null;
    const child = spawnImpl(bin, args, { cwd, env, shell: false, stdio: ['pipe', 'pipe', 'pipe'], detached: process.platform !== 'win32' });
    const pgAlive = () => nativePosix && isGroupAlive(child.pid);
    const sendSig = sig => {
      if (killFn) { if (!childExited) { try { killFn(child.pid, sig); } catch {} } return; }
      if (nativePosix && child.pid > 0) { if (!childExited || isGroupAlive(child.pid)) { try { process.kill(-child.pid, sig); } catch {} } return; }
      if (!childExited) { try { child.kill?.(sig); } catch {} }
    };
    const clearAll = () => {
      clearTimeout(totalTimer); clearTimeout(stallTimer); clearTimeout(killTimer); clearTimeout(reapTimer); clearTimeout(postExitTimer);
      stallTimer = killTimer = reapTimer = postExitTimer = null;
      signal?.removeEventListener('abort', onAbort);
    };
    const finish = (code, sig) => {
      clearAll();
      if (!done) { done = true; res({ exitCode: code, exitSignal: sig ?? null, stdout, stderr, timedOut, stalled, aborted, outputLimitExceeded, capExceeded, error, durationMs: Date.now() - start }); }
    };
    const reapAndFinish = () => {
      child.stdout?.destroy?.(); child.stderr?.destroy?.(); child.stdin?.destroy?.();
      if (!pgAlive()) { finish(exitCode, exitSignal); return; }
      const deadline = Date.now() + 250;
      const poll = () => { if (!pgAlive() || Date.now() >= deadline) finish(exitCode, exitSignal); else reapTimer = setTimeout(poll, 10); };
      reapTimer = setTimeout(poll, 10);
    };
    const stop = () => {
      if (done || killTimer || reapTimer) return;
      stopped = true; clearTimeout(stallTimer); stallTimer = null;
      if (!childExited || pgAlive()) {
        sendSig('SIGTERM');
        killTimer = setTimeout(() => { killTimer = null; if (!childExited || pgAlive()) { sendSig('SIGKILL'); if (exitCode === null && !exitSignal) exitSignal = 'SIGKILL'; } reapAndFinish(); }, graceMs);
      } else reapAndFinish();
    };
    const armStall = () => { clearTimeout(stallTimer); if (!stopped && !done && stallTimeoutMs > 0) stallTimer = setTimeout(() => { stalled = true; stop(); }, stallTimeoutMs); };
    const totalTimer = setTimeout(() => { timedOut = true; stop(); }, timeoutMs);
    const onAbort = () => { aborted = true; capExceeded = capExceeded || 'aborted'; stop(); };
    if (signal) { if (signal.aborted) onAbort(); else signal.addEventListener('abort', onAbort, { once: true }); }
    armStall();
    child.stdout?.on('data', chunk => {
      armStall(); const s = String(chunk);
      if ((outB += Buffer.byteLength(s)) <= maxOutputBytes) stdout += s; else { outputLimitExceeded = true; capExceeded = capExceeded || 'output_limit_exceeded'; stop(); return; }
      if (onStdoutLine) {
        lineBuf += s;
        for (let nl = lineBuf.indexOf('\n'); nl >= 0; nl = lineBuf.indexOf('\n')) {
          const line = lineBuf.slice(0, nl).trim(); lineBuf = lineBuf.slice(nl + 1);
          const cap = line ? onStdoutLine(line) : null;
          if (cap) { capExceeded = capExceeded || cap; stop(); break; }
        }
      }
    });
    child.stderr?.on('data', chunk => { armStall(); const s = String(chunk); if ((errB += Buffer.byteLength(s)) <= maxOutputBytes) stderr += s; });
    child.on('error', err => { error = err; finish(null, null); });
    child.on('exit', (code, sig) => {
      exitCode = code; exitSignal = sig ?? exitSignal; childExited = true;
      if (!pgAlive()) { clearTimeout(killTimer); killTimer = null; if (stopped && !reapTimer && !postExitTimer) postExitTimer = setTimeout(reapAndFinish, graceMs); }
    });
    child.on('close', (code, sig) => {
      if (code !== undefined) exitCode = code;
      if (sig !== undefined && sig !== null) exitSignal = sig;
      if (stopped && pgAlive()) { if (!killTimer && !reapTimer) stop(); return; }
      finish(exitCode, exitSignal);
    });
    child.stdin?.on('error', () => {});
    if (stdinText) child.stdin?.end(stdinText, 'utf8'); else child.stdin?.end();
  });
}

export function buildChildEnv(rawOpts = {}) {
  const opts = ownOpts(rawOpts), baseEnv = opts.baseEnv === undefined ? process.env : opts.baseEnv;
  const providerEnv = opts.providerEnv ?? {}, prov = String(opts.providerName ?? '').trim().toLowerCase();
  const scopedAllow = prov ? (own(PROVIDER_SCOPED_MAP, prov) ?? EMPTY_SET) : PROVIDER_SCOPED_ALL;
  const out = {};
  const copySafe = (src, allowFn) => {
    if (!src || typeof src !== 'object') return;
    for (const k of Object.keys(src)) {
      if (PROTO_KEYS.has(k) || FORBIDDEN_ENV_RE.test(k) || !allowFn(k)) continue;
      const v = own(src, k);
      if (typeof v === 'string' && !v.includes('\0')) out[k] = v;
    }
  };
  copySafe(baseEnv, k => BASE_ALLOW_KEYS.has(k) || BASE_PREFIX_RE.test(k));
  copySafe(providerEnv, k => scopedAllow.has(k));
  return out;
}

export async function createIssueWorktree(rawOpts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env ?? process.env, realRepoRoot = assertRealRepoDir(opts.repoRoot);
  const issueNumber = opts.issueNumber;
  if (!Number.isSafeInteger(issueNumber) || issueNumber <= 0) fail('issueNumber must be a positive integer', 'invalid_issue_number');
  const rawBase = opts.baseRef ?? 'main';
  if (typeof rawBase !== 'string') fail('baseRef must be a string', 'invalid_base_ref');
  const branch = rawBase.startsWith('origin/') ? rawBase.slice(7) : rawBase;
  if (!isValidBranchRef(branch)) fail(`Invalid baseRef "${rawBase}"`, 'invalid_base_ref');
  const afterCreate = typeof own(opts.hooks, 'after_create') === 'string' ? own(opts.hooks, 'after_create').trim() : '';
  if (afterCreate.includes('\0')) fail('hooks.after_create must not contain NUL bytes', 'invalid_hook');
  const runGit = makeGitRunner(realRepoRoot, env, opts.gitExec);
  const baseSha = String(runGit(['rev-parse', '--verify', `origin/${branch}^{commit}`]) ?? '').trim();
  if (!SHA_RE.test(baseSha)) fail(`Unable to resolve origin/${branch} commit SHA`, 'invalid_base_ref');
  const rawRoot = opts.worktreeRoot ?? join(autopilotStateRoot({ env }), 'worktrees', shortHash(realRepoRoot));
  if (typeof rawRoot !== 'string' || !rawRoot || hasCtrl(rawRoot)) fail('Invalid worktreeRoot', 'unsafe_worktree_path');
  const resolvedRoot = resolve(rawRoot);
  if (resolvedRoot === '/' || resolvedRoot === realRepoRoot) fail('worktreeRoot cannot be / or repoRoot', 'unsafe_worktree_path');
  const rootStat = statSafe(resolvedRoot);
  if (rootStat && (rootStat.isSymbolicLink() || !rootStat.isDirectory())) fail('worktreeRoot must be a non-symlink directory', 'unsafe_worktree_path');
  mkdirSync(resolvedRoot, { recursive: true, mode: 0o700 });
  const realRoot = realpathSync(resolvedRoot);
  if (realRoot === '/' || realRoot === realRepoRoot) fail('worktreeRoot resolves to unsafe path', 'unsafe_worktree_path');
  const refExists = b => {
    for (const ref of [`refs/heads/${b}`, `refs/remotes/origin/${b}`]) { try { runGit(['show-ref', '--verify', '--quiet', ref]); return true; } catch {} }
    return false;
  };
  let branchName = `pdd/v2/issue-${issueNumber}`, worktreePath = join(realRoot, `issue-${issueNumber}`);
  if (opts.priorPrClosedOrMerged === true || refExists(branchName) || statSafe(worktreePath) !== null) {
    let picked = false;
    for (let i = 0; i < 5; i += 1) {
      const nonce = opts.nonceFn ? String(opts.nonceFn(i)) : `${resolveNowMs(opts.now).toString(36)}-${randomBytes(3).toString('hex')}`;
      if (!NONCE_RE.test(nonce)) fail('Invalid worktree nonce', 'invalid_nonce');
      const candBranch = `pdd/v2/issue-${issueNumber}-${nonce}`, candPath = join(realRoot, `issue-${issueNumber}-${nonce}`);
      if (!refExists(candBranch) && statSafe(candPath) === null) { branchName = candBranch; worktreePath = candPath; picked = true; break; }
    }
    if (!picked) fail('Unable to allocate unique worktree branch/path', 'worktree_collision');
  }
  if (dirname(worktreePath) !== realRoot) fail('Worktree path escaped worktreeRoot', 'unsafe_worktree_path');
  runGit(['worktree', 'add', '-b', branchName, worktreePath, baseSha]);
  let finalWt; try { finalWt = realpathSync(worktreePath); } catch { finalWt = worktreePath; }
  let hookResult = null;
  if (afterCreate) {
    const hookMs = clamp(opts.hookTimeoutMs, 1, 300_000, 60_000);
    const hr = await runBoundedProcess('/bin/sh', ['-c', afterCreate], { cwd: finalWt, env: buildChildEnv({ baseEnv: env }), timeoutMs: hookMs, stallTimeoutMs: hookMs, graceMs: 500, spawnFn: opts.spawnFn, killFn: opts.killFn });
    hookResult = { exitCode: hr.exitCode, exitSignal: hr.exitSignal, timedOut: hr.timedOut, stalled: hr.stalled, stderr: redactOutbound(hr.stderr) };
    if (hr.exitCode !== 0 || hr.exitSignal || hr.timedOut || hr.stalled || hr.aborted || hr.outputLimitExceeded || hr.capExceeded || hr.error) {
      try { runGit(['worktree', 'remove', '--force', finalWt]); } catch {}
      try { runGit(['worktree', 'prune']); } catch {}
      try { runGit(['branch', '-D', branchName]); } catch {}
      fail(redactOutbound(`hooks.after_create failed: ${hr.error?.message || hr.stderr || (hr.timedOut ? 'timeout' : hr.exitSignal ? `signal ${hr.exitSignal}` : `exit ${hr.exitCode}`)}`), 'hook_after_create_failed');
    }
  }
  return { worktreePath: finalWt, branchName, baseSha, hookResult };
}

export async function removeIssueWorktree(rawOpts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env ?? process.env, realRepoRoot = assertRealRepoDir(opts.repoRoot);
  const rawTarget = opts.worktreePath;
  if (typeof rawTarget !== 'string' || !rawTarget || hasCtrl(rawTarget)) fail('worktreePath must be a valid path', 'unsafe_worktree_path');
  const resolvedTarget = resolve(rawTarget);
  const isUnsafe = p => p === '/' || p === realRepoRoot || realRepoRoot.startsWith(p + sep);
  if (isUnsafe(resolvedTarget)) fail('Refusing to remove unsafe worktree path', 'unsafe_worktree_path');
  const st = statSafe(resolvedTarget);
  let exists = false, realTarget = resolvedTarget;
  if (st) {
    if (st.isSymbolicLink() || !st.isDirectory()) fail('Refusing to remove symlink or non-directory worktree', 'unsafe_worktree_path');
    realTarget = realpathSync(resolvedTarget);
    if (isUnsafe(realTarget)) fail('Resolved worktree target is unsafe', 'unsafe_worktree_path');
    exists = true;
  } else {
    try { realTarget = join(realpathSync(dirname(resolvedTarget)), basename(resolvedTarget)); } catch {}
    if (isUnsafe(realTarget)) fail('Resolved worktree target is unsafe', 'unsafe_worktree_path');
  }
  if (opts.worktreeRoot !== undefined && opts.worktreeRoot !== null) {
    let realRoot; try { realRoot = realpathSync(opts.worktreeRoot); } catch { fail('worktreeRoot does not exist', 'unsafe_worktree_path'); }
    if (!realTarget.startsWith(realRoot + sep)) fail('Worktree target lies outside worktreeRoot', 'unsafe_worktree_path');
  }
  const runGit = makeGitRunner(realRepoRoot, env, opts.gitExec);
  const porcelain = String(runGit(['worktree', 'list', '--porcelain']) ?? '');
  const linked = new Set();
  for (const line of porcelain.split(/\r?\n/)) {
    if (!line.startsWith('worktree ')) continue;
    const raw = line.slice(9).trim();
    let canon; try { canon = realpathSync(raw); } catch { canon = resolve(raw); }
    if (canon !== realRepoRoot) { linked.add(canon); linked.add(resolve(raw)); }
  }
  if (!linked.has(realTarget) && !linked.has(resolvedTarget) && !(exists === false && opts.worktreeRoot)) {
    fail('Target path is not a registered linked worktree', 'unsafe_worktree_path');
  }
  const beforeRemove = typeof own(opts.hooks, 'before_remove') === 'string' ? own(opts.hooks, 'before_remove').trim() : '';
  if (beforeRemove.includes('\0')) fail('hooks.before_remove must not contain NUL bytes', 'invalid_hook');
  let hookResult = null;
  if (beforeRemove && exists) {
    const hookMs = clamp(opts.hookTimeoutMs, 1, 300_000, 30_000);
    const hr = await runBoundedProcess('/bin/sh', ['-c', beforeRemove], { cwd: realTarget, env: buildChildEnv({ baseEnv: env }), timeoutMs: hookMs, stallTimeoutMs: hookMs, graceMs: 500, spawnFn: opts.spawnFn, killFn: opts.killFn });
    hookResult = { exitCode: hr.exitCode, exitSignal: hr.exitSignal, timedOut: hr.timedOut, stalled: hr.stalled, stderr: redactOutbound(hr.stderr) };
  }
  try { runGit(['worktree', 'remove', '--force', realTarget]); } catch (e) { if (exists && statSafe(realTarget)) throw e; }
  runGit(['worktree', 'prune']);
  return { removed: true, pruned: true, worktreePath: realTarget, hookResult };
}

export function classifyRunnerFailure(rawOpts = {}) {
  const opts = ownOpts(rawOpts), exitCode = opts.exitCode ?? null, stderr = typeof opts.stderr === 'string' ? opts.stderr : '', err = opts.error;
  if (typeof opts.capExceeded === 'string' && opts.capExceeded.trim()) return { bucket: 'cap', retryable: false, reason: opts.capExceeded.trim() };
  if (opts.outputLimitExceeded === true) return { bucket: 'cap', retryable: false, reason: 'output_limit_exceeded' };
  if (opts.aborted === true) return { bucket: 'cap', retryable: false, reason: 'aborted' };
  if (opts.stalled === true) return { bucket: 'cap', retryable: false, reason: 'stalled' };
  if (opts.timedOut === true) return { bucket: 'cap', retryable: false, reason: 'timeout' };
  const errCode = own(err, 'code') ?? own(own(err, 'cause'), 'code');
  if (typeof errCode === 'string' && OUTAGE_ERR_CODES.has(errCode)) return { bucket: 'outage', retryable: true, reason: errCode };
  const httpStatus = num(own(err, 'status') ?? own(err, 'statusCode'));
  if (httpStatus === 401 || httpStatus === 403 || httpStatus === 429 || (httpStatus !== null && httpStatus >= 500 && httpStatus <= 599)) {
    return { bucket: 'outage', retryable: true, reason: `http_${httpStatus}` };
  }
  if (exitCode === 126 || exitCode === 127) return { bucket: 'outage', retryable: true, reason: `exit_${exitCode}` };
  const em = STDERR_ERRNO_RE.exec(stderr); if (em) return { bucket: 'outage', retryable: true, reason: em[1] };
  const hm = STDERR_HTTP_RE.exec(stderr); if (hm) return { bucket: 'outage', retryable: true, reason: `http_${hm.slice(1).find(Boolean)}` };
  const cm = STDERR_CODE_RE.exec(stderr); if (cm) return { bucket: 'outage', retryable: true, reason: cm[1].toLowerCase().replace(/[\s_]+/g, '_') };
  const exitSignal = typeof opts.exitSignal === 'string' && opts.exitSignal.trim() ? opts.exitSignal.trim() : (typeof opts.signal === 'string' && opts.signal.trim() ? opts.signal.trim() : null);
  const fallbackReason = exitSignal ? `signal_${exitSignal}` : (Number.isInteger(exitCode) && exitCode !== 0 ? `exit_${exitCode}` : (typeof errCode === 'string' && errCode ? errCode : (exitCode === 0 ? 'ok' : 'runner_error')));
  return { bucket: 'code', retryable: false, reason: fallbackReason };
}

export async function runStageInWorktree(rawOpts = {}) {
  const opts = ownOpts(rawOpts), stage = opts.stage, wt = opts.worktreePath, provName = opts.providerName, provCfg = opts.providerConfig;
  if (typeof stage !== 'string' || !stage.trim()) fail('stage must be a non-empty string', 'invalid_stage');
  if (typeof wt !== 'string' || !wt || hasCtrl(wt)) fail('worktreePath is invalid', 'unsafe_worktree_path');
  const wtStat = statSafe(wt);
  if (!wtStat || wtStat.isSymbolicLink() || !wtStat.isDirectory()) fail('worktreePath must be an existing non-symlink directory', 'unsafe_worktree_path');
  const env = opts.env ?? process.env, readOnly = opts.readOnly === true, lim = ownOpts(opts.limits), adapter = ownOpts(opts.accountAdapter);
  const maxTurns = clamp(lim.maxTurns ?? lim.max_turns, 1, 1000, 20);
  const timeoutMs = clamp(lim.timeoutMs ?? (num(lim.timeout_minutes) ? lim.timeout_minutes * 60_000 : null), 10, 240 * 60_000, 30 * 60_000);
  const stallTimeoutMs = clamp(lim.stallTimeoutMs ?? lim.stall_timeout_ms, 10, timeoutMs, Math.min(timeoutMs, 10 * 60_000));
  const maxCostUsd = clamp(lim.maxCostUsd ?? lim.max_cost_usd, 0.0001, 500, 15);
  const graceMs = clamp(lim.graceMs, 10, 10_000, 500), maxOutputBytes = clamp(lim.maxOutputBytes, 1024, 32 * 1024 * 1024, 8 * 1024 * 1024);
  const stateRoot = opts.stateRoot ?? autopilotStateRoot({ env });
  registerEnvSecrets(env);
  const acquireFn = adapter.acquireProviderAccount ?? acquireProviderAccount, releaseFn = adapter.releaseProviderAccount ?? releaseProviderAccount;
  const account = await acquireFn({ providerConfig: provCfg, env, stateRoot, now: opts.now, cwd: wt });
  if (account.status !== 'ok' && account.status !== 'none') {
    const failure = classifyRunnerFailure({ error: { code: account.status || 'all_cooling' } });
    return { ok: false, stage, provider: provName, readOnly, exitCode: null, exitSignal: null, timedOut: false, stalled: false, aborted: false, outputLimitExceeded: false, capExceeded: null, durationMs: 0, parsed: null, text: '', json: null, stdout: '', stderr: '', error: redactOutbound(failure.reason), failure, skippedCreditCount: account.skippedCreditCount ?? 0 };
  }
  let inv = null, outcome = 'error', rateLimited = false, releaseReason = '';
  try {
    const poolKey = typeof own(provCfg, 'account_pool') === 'string' ? own(provCfg, 'account_pool').trim().toLowerCase() : '';
    const envScope = own(PROVIDER_SCOPED_MAP, String(provName ?? '').trim().toLowerCase()) ? provName : (account.status === 'ok' && own(PROVIDER_SCOPED_MAP, poolKey) ? poolKey : provName);
    const childEnv = buildChildEnv({ baseEnv: env, providerEnv: account.status === 'ok' ? (account.env ?? {}) : {}, readOnly, providerName: envScope });
    inv = buildProviderInvocation({ providerName: provName, providerConfig: provCfg, readOnly, prompt: opts.prompt, modelOverride: opts.modelOverride, logFilePath: opts.logFilePath, extraArgs: account.extraArgs ?? account.lease?.extraArgs ?? [] });
    let streamTurns = 0;
    const onStdoutLine = line => {
      if (!line.startsWith('{')) return null;
      let obj; try { obj = JSON.parse(line); } catch { return null; }
      if (!obj || typeof obj !== 'object') return null;
      if (obj.type === 'turn.completed') streamTurns += 1;
      const turns = num(obj.result?.num_turns ?? obj.num_turns) ?? streamTurns;
      if (turns > maxTurns) return 'max_turns';
      const cost = num(obj.total_cost_usd ?? obj.cost_usd ?? obj.result?.usage?.cost_usd ?? obj.usage?.cost_usd);
      return cost !== null && cost > maxCostUsd ? 'max_cost_usd' : null;
    };
    const proc = await runBoundedProcess(inv.bin, inv.args, { cwd: wt, env: childEnv, stdinText: inv.stdinText, timeoutMs, stallTimeoutMs, graceMs, maxOutputBytes, onStdoutLine, signal: opts.signal, spawnFn: opts.spawnFn, killFn: opts.killFn });
    const parsed = parseProviderOutput({ providerName: provName, providerArgv: [inv.bin, ...inv.args], stdout: proc.stdout, stderr: proc.stderr, exitCode: proc.exitCode });
    let capExceeded = proc.capExceeded;
    if (!capExceeded && num(parsed.numTurns) !== null && parsed.numTurns > maxTurns) capExceeded = 'max_turns';
    if (!capExceeded && num(parsed.usage?.cost_usd) !== null && parsed.usage.cost_usd > maxCostUsd) capExceeded = 'max_cost_usd';
    const ok = parsed.ok && proc.exitCode === 0 && !proc.exitSignal && !proc.aborted && !proc.outputLimitExceeded && !proc.timedOut && !proc.stalled && !capExceeded && !proc.error;
    const diagText = [proc.stderr, !parsed.ok ? parsed.error : ''].filter(Boolean).join('\n');
    const failure = ok ? null : classifyRunnerFailure({ exitCode: proc.exitCode, exitSignal: proc.exitSignal, stderr: diagText, error: proc.error ?? (!parsed.ok ? { code: parsed.status } : null), timedOut: proc.timedOut, stalled: proc.stalled, aborted: proc.aborted, outputLimitExceeded: proc.outputLimitExceeded, capExceeded });
    rateLimited = Boolean(failure && failure.bucket === 'outage' && /429|rate_limit|quota|all_cooling|resource_exhausted/i.test(`${failure.reason} ${diagText}`));
    releaseReason = rateLimited ? redactOutbound(diagText || failure?.reason || '').slice(0, 500) : '';
    outcome = ok ? 'ok' : (rateLimited ? 'rate_limited' : failure.bucket);
    const redactedText = redactOutbound(parsed.text), safeJson = parsed.json ? JSON.parse(redactJsonLine(parsed.json)) : null;
    const rawErr = proc.error?.message || (proc.timedOut ? `stage timed out after ${timeoutMs}ms` : proc.stalled ? `stage stalled after ${stallTimeoutMs}ms` : capExceeded ? `cap exceeded: ${capExceeded}` : proc.exitSignal ? `terminated by signal ${proc.exitSignal}` : parsed.error) || failure?.reason;
    return {
      ok, stage, provider: provName, readOnly, exitCode: proc.exitCode, exitSignal: proc.exitSignal, timedOut: proc.timedOut, stalled: proc.stalled, aborted: proc.aborted, outputLimitExceeded: proc.outputLimitExceeded, capExceeded, durationMs: proc.durationMs,
      parsed: { ...parsed, text: redactedText, json: safeJson }, text: redactedText, json: safeJson, stdout: redactOutbound(proc.stdout), stderr: redactOutbound(proc.stderr),
      error: ok ? null : redactOutbound(rawErr), failure, skippedCreditCount: account.skippedCreditCount ?? 0,
    };
  } finally {
    if (inv?.promptFileToCleanup) { try { rmSync(inv.promptFileToCleanup, { force: true }); } catch {} }
    if (account.lease) await releaseFn(account.lease, { outcome, rateLimited, ...(releaseReason ? { reason: releaseReason } : {}), now: opts.now });
  }
}
