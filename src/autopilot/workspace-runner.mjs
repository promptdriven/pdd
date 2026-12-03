// Prompt: prompts/autopilot/workspace-runner.prompt.md

import { execFileSync, spawn as defaultSpawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { appendFileSync, lstatSync, mkdirSync, readFileSync, realpathSync, rmSync, symlinkSync, unlinkSync } from 'node:fs';
import { dirname, join, resolve, sep } from 'node:path';
import { autopilotStateRoot, shortHash } from '../shared/state-dir.mjs';
import { acquireProviderAccount, releaseProviderAccount } from './account-pool-adapter.mjs';
import { buildProviderInvocation, parseProviderOutput } from './providers.mjs';
import { redactJsonLine, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';

const BASE_ALLOW_KEYS = new Set(['HOME', 'PATH', 'USER', 'LOGNAME', 'SHELL', 'TMPDIR', 'LANG', 'TERM', 'COLORTERM', 'TZ', 'HTTP_PROXY', 'HTTPS_PROXY', 'NO_PROXY', 'ALL_PROXY', 'http_proxy', 'https_proxy', 'no_proxy', 'all_proxy', 'SSL_CERT_FILE', 'SSL_CERT_DIR', 'NODE_EXTRA_CA_CERTS']);
const BASE_PREFIX_RE = /^(?:LC|XDG)_[A-Z0-9_]+$/, PROTO_KEYS = new Set(['__proto__', 'constructor', 'prototype']);
const PROVIDER_SCOPED_ALL = new Set(['CODEX_HOME', 'CLAUDE_CONFIG_DIR', 'GEMINI_CLI_HOME', 'ANTIGRAVITY_APP_DATA_DIR', 'AGY_HOME', 'PDD_CLOUD_STEP_ISOLATED', 'ANTHROPIC_BASE_URL', 'OPENAI_BASE_URL', 'GOOGLE_GENAI_USE_VERTEXAI', 'GOOGLE_GENAI_USE_GCA']);
const PROVIDER_SCOPED_MAP = {
  codex: new Set(['CODEX_HOME', 'PDD_CODEX_GATEWAY_GRANT', 'OPENAI_BASE_URL', 'PDD_CLOUD_STEP_ISOLATED']),
  claude: new Set(['CLAUDE_CONFIG_DIR', 'ANTHROPIC_BASE_URL', 'PDD_CLOUD_STEP_ISOLATED']),
  gemini: new Set(['GEMINI_CLI_HOME', 'GOOGLE_GENAI_USE_VERTEXAI', 'GOOGLE_GENAI_USE_GCA', 'PDD_CLOUD_STEP_ISOLATED']),
  agy: new Set(['ANTIGRAVITY_APP_DATA_DIR', 'AGY_HOME', 'PDD_CLOUD_STEP_ISOLATED']),
};
const FORBIDDEN_ENV_RE = /^(?:GH_TOKEN|GITHUB_TOKEN|GITHUB_PAT|GH_.*|GITHUB_.*|PDD_.*TOKEN.*|NPM_TOKEN|NODE_AUTH_TOKEN|HF_TOKEN|DATABASE_PASSWORD|AWS_.*|SLACK_.*|DISCORD_.*|SSH_AUTH_SOCK|SSH_AGENT_PID|BASH_ENV|ENV|LD_PRELOAD|DYLD_.*|NODE_OPTIONS|GIT_ASKPASS|SSH_ASKPASS|PDD_TEST_ENV_.*|PDD_AUTOPILOT_CONTEXT|PDD_AGENT_SESSION|CLAUDECODE|CLAUDE_CODE_.*|CLAUDE_PID|CODEX_THREAD_ID|CODEX_SANDBOX.*|GEMINI_CLI_SESSION.*|AGY_SESSION.*|OPENAI_API_KEY|AZURE_OPENAI_API_KEY|CODEX_API_KEY|CODEX_ACCESS_TOKEN|CODEX_CONNECTORS_TOKEN|ANTHROPIC_API_KEY|ANTHROPIC_AUTH_TOKEN|GEMINI_API_KEY|GOOGLE_API_KEY|GOOGLE_APPLICATION_CREDENTIALS)$|(?:^|_)(?:TOKEN|SECRET|PASSWORD|PASSWD|CREDENTIAL|API_KEY|PRIVATE_KEY|ACCESS_KEY|WEBHOOK)$/i;
const OUTAGE_ERR_CODES = new Set(['ECONNREFUSED', 'ECONNRESET', 'ETIMEDOUT', 'ENOTFOUND', 'EAI_AGAIN', 'EHOSTUNREACH', 'ENETUNREACH', 'EPIPE', 'ECONNABORTED', 'ENOENT', 'EACCES', 'all_cooling', 'account_unavailable', 'rate_limited', 'auth_failed']);
const STDERR_HTTP_RE = /\b(?:HTTP(?:\/[0-9.]+)?|status(?:\s+code)?)\s*[:=]?\s*(401|403|429|500|502|503|504|529)\b|\b(401|403|429|500|502|503|504)\s+(?:Unauthorized|Forbidden|Too\s+Many\s+Requests|Internal\s+Server\s+Error|Bad\s+Gateway|Service\s+Unavailable|Gateway\s+Timeout)\b/i;
const STDERR_CODE_RE = /\b(rate_limit_exceeded|insufficient_quota|overloaded_error|service_unavailable|authentication_error|authentication[\s_]+(?:failed|required)|invalid_api_key|token_expired|reauth_required|all_cooling|resource_exhausted)\b/i;
const SHA_RE = /^[0-9a-f]{40}(?:[0-9a-f]{24})?$/i, NONCE_RE = /^[a-z0-9][a-z0-9-]{0,31}$/;
const EFFORT_UNSUPPORTED_RE = /--effort is not supported|invalid model selection[^\r\n]*--effort/i;
const LOCAL_DEP_DIRS = Object.freeze(['node_modules', '.venv', 'venv']);

const own = (o, k) => (o != null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const fail = (msg, code) => { throw Object.assign(new Error(msg), { code }); };
const num = v => (typeof v === 'number' && Number.isFinite(v) ? v : null);
const clamp = (v, lo, hi, fb) => (num(v) !== null ? Math.min(hi, Math.max(lo, v)) : fb);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const resolveNowMs = now => { const v = typeof now === 'function' ? now() : (now ?? Date.now()); return num(v) ?? Date.now(); };
const isGroupAlive = pid => { if (!Number.isInteger(pid) || pid <= 0) return false; try { process.kill(-pid, 0); return true; } catch (e) { return e?.code === 'EPERM'; } };
const isValidBranchRef = ref => typeof ref === 'string' && ref.length > 0 && ref.length <= 200 && ref === ref.trim() && !hasCtrl(ref) && !/\s/.test(ref) && ref !== '@' && ref !== 'HEAD' && !ref.startsWith('refs/') && !/^[-/]|\/$|\.$|\/\/|\.\.|@\{|[:~^?*[\]\\;&|$`<>(){}'"]/.test(ref) && ref.split('/').every(s => s.length > 0 && !s.startsWith('.') && !s.endsWith('.lock'));
const statSafe = p => { try { return lstatSync(p); } catch (e) { if (e?.code === 'ENOENT') return null; throw e; } };

function makeGitRunner(repoRoot, env, gitExec) {
  const gitEnv = { ...buildChildEnv({ baseEnv: env }), GIT_TERMINAL_PROMPT: '0' };
  return args => (gitExec ? gitExec(args, { cwd: repoRoot, env: gitEnv }) : execFileSync('git', args, { cwd: repoRoot, env: gitEnv, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024 }));
}

function assertRealRepoDir(repoRoot) {
  if (typeof repoRoot !== 'string' || !repoRoot || hasCtrl(repoRoot)) fail('repoRoot must be a valid directory path', 'invalid_repo_root');
  let real; try { real = realpathSync(repoRoot); } catch { fail('repoRoot does not exist', 'invalid_repo_root'); }
  if (!lstatSync(real).isDirectory()) fail('repoRoot must be a directory', 'invalid_repo_root');
  return real;
}

export function runBoundedProcess(bin, args, opts) {
  const { cwd, env, stdinText = '', timeoutMs, stallTimeoutMs, graceMs = 500, maxOutputBytes = 8 * 1024 * 1024, onStdoutLine, signal, osLowPriority = false, spawnFn, killFn } = opts;
  const spawnImpl = spawnFn ?? defaultSpawn, nativePosix = !spawnFn && process.platform !== 'win32', start = Date.now();
  const useNice = nativePosix && osLowPriority && bin !== 'nice';
  const execBin = useNice ? 'nice' : bin, execArgs = useNice ? ['-n', '10', bin, ...args] : args;
  return new Promise(res => {
    let stdout = '', stderr = '', lineBuf = '', outB = 0, errB = 0, childExited = false, stopped = false, done = false;
    let timedOut = false, stalled = false, aborted = false, outputLimitExceeded = false, capExceeded = null, error = null;
    let exitCode = null, exitSignal = null, killTimer = null, stallTimer = null, reapTimer = null;
    const child = spawnImpl(execBin, execArgs, { cwd, env, shell: false, stdio: ['pipe', 'pipe', 'pipe'], detached: process.platform !== 'win32' });
    const pgAlive = () => nativePosix && isGroupAlive(child.pid);
    const sendSig = sig => {
      if (killFn) { if (!childExited) { try { killFn(child.pid, sig); } catch {} } return; }
      if (nativePosix && child.pid > 0) { if (!childExited || isGroupAlive(child.pid)) { try { process.kill(-child.pid, sig); } catch {} } return; }
      if (!childExited) { try { child.kill?.(sig); } catch {} }
    };
    const finish = (code, sig) => {
      clearTimeout(totalTimer); clearTimeout(stallTimer); clearTimeout(killTimer); clearTimeout(reapTimer);
      signal?.removeEventListener('abort', onAbort);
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
    child.on('exit', (code, sig) => { exitCode = code; exitSignal = sig ?? exitSignal; childExited = true; });
    child.on('close', (code, sig) => {
      if (code !== undefined) exitCode = code;
      if (sig != null) exitSignal = sig;
      if (pgAlive()) { stop(); return; }
      finish(exitCode, exitSignal);
    });
    child.stdin?.on('error', () => {});
    if (stdinText) child.stdin?.end(stdinText, 'utf8'); else child.stdin?.end();
  });
}

export function buildChildEnv(rawOpts = {}) {
  const opts = ownOpts(rawOpts), baseEnv = opts.baseEnv === undefined ? process.env : opts.baseEnv;
  const providerEnv = opts.providerEnv ?? {}, prov = String(opts.providerName ?? '').trim().toLowerCase();
  const scopedAllow = prov ? (own(PROVIDER_SCOPED_MAP, prov) ?? new Set()) : PROVIDER_SCOPED_ALL;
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
  if (typeof out.HOME === 'string' && out.HOME.trim()) {
    const pathSep = process.platform === 'win32' ? ';' : ':';
    const curParts = String(out.PATH ?? '').split(pathSep).filter(Boolean);
    for (const relBin of ['.cargo/bin', '.local/bin']) {
      const candidate = join(out.HOME, relBin);
      const st = statSafe(candidate);
      if (st && !st.isSymbolicLink() && st.isDirectory() && !curParts.includes(candidate)) curParts.push(candidate);
    }
    if (curParts.length > 0) out.PATH = curParts.join(pathSep);
  }
  // Block child agent processes from inheriting operator ~/.config/gh/hosts.yml
  if (opts.isolateGh !== false) out.GH_CONFIG_DIR = '/nonexistent';
  if (opts.noPr === true) {
    out.PDD_AUTOPILOT_NO_PR = '1';
    out.GIT_CONFIG_COUNT = '1';
    out.GIT_CONFIG_KEY_0 = 'remote.origin.pushurl';
    out.GIT_CONFIG_VALUE_0 = 'DISABLED';
  }
  return out;
}

export async function createIssueWorktree(rawOpts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env ?? process.env, realRepoRoot = assertRealRepoDir(opts.repoRoot);
  const issueNumber = opts.issueNumber;
  if (!Number.isSafeInteger(issueNumber) || issueNumber <= 0) fail('issueNumber must be a positive integer', 'invalid_issue_number');
  const rawBase = opts.baseRef ?? 'main', stackOnCommit = typeof opts.stackOnRef === 'string' && opts.stackOnRef.trim() ? opts.stackOnRef.trim() : null;
  if (typeof rawBase !== 'string') fail('baseRef must be a string', 'invalid_base_ref');
  const branch = rawBase.startsWith('origin/') ? rawBase.slice(7) : rawBase;
  if (!isValidBranchRef(branch)) fail(`Invalid baseRef "${rawBase}"`, 'invalid_base_ref');
  const runGit = makeGitRunner(realRepoRoot, env, opts.gitExec);
  const targetRev = stackOnCommit ? `${stackOnCommit}^{commit}` : `origin/${branch}^{commit}`;
  const baseSha = String(runGit(['rev-parse', '--verify', targetRev]) ?? '').trim();
  if (!SHA_RE.test(baseSha)) fail(`Unable to resolve ${targetRev} commit SHA`, 'invalid_base_ref');
  const rawRoot = opts.worktreeRoot ?? join(autopilotStateRoot({ env }), 'worktrees', shortHash(realRepoRoot));
  if (typeof rawRoot !== 'string' || !rawRoot || hasCtrl(rawRoot)) fail('Invalid worktreeRoot', 'unsafe_worktree_path');
  const resolvedRoot = resolve(rawRoot);
  if (resolvedRoot === '/' || resolvedRoot === realRepoRoot) fail('worktreeRoot cannot be / or repoRoot', 'unsafe_worktree_path');
  const rootStat = statSafe(resolvedRoot);
  if (rootStat && (rootStat.isSymbolicLink() || !rootStat.isDirectory())) fail('worktreeRoot must be a non-symlink directory', 'unsafe_worktree_path');
  mkdirSync(resolvedRoot, { recursive: true, mode: 0o700 });
  const realRoot = realpathSync(resolvedRoot);
  const refExists = b => [`refs/heads/${b}`, `refs/remotes/origin/${b}`].some(r => { try { runGit(['show-ref', '--verify', '--quiet', r]); return true; } catch { return false; } });
  const prefix = typeof opts.branchPrefix === 'string' && /^[a-z0-9/_-]+$/i.test(opts.branchPrefix) ? opts.branchPrefix : 'pdd/issue';
  const dirPrefix = typeof opts.dirPrefix === 'string' && /^[a-z0-9_-]+$/i.test(opts.dirPrefix) ? opts.dirPrefix : 'issue';
  let branchName = `${prefix}-${issueNumber}`, worktreePath = join(realRoot, `${dirPrefix}-${issueNumber}`);
  if (opts.priorPrClosedOrMerged === true || refExists(branchName) || statSafe(worktreePath) !== null) {
    let picked = false;
    for (let i = 0; i < 5; i += 1) {
      const nonce = opts.nonceFn ? String(opts.nonceFn(i)) : `${resolveNowMs(opts.now).toString(36)}-${randomBytes(3).toString('hex')}`;
      if (!NONCE_RE.test(nonce)) fail('Invalid worktree nonce', 'invalid_nonce');
      const candBranch = `${prefix}-${issueNumber}-${nonce}`, candPath = join(realRoot, `${dirPrefix}-${issueNumber}-${nonce}`);
      if (!refExists(candBranch) && statSafe(candPath) === null) { branchName = candBranch; worktreePath = candPath; picked = true; break; }
    }
    if (!picked) fail('Unable to allocate unique worktree branch/path', 'worktree_collision');
  }
  if (dirname(worktreePath) !== realRoot) fail('Worktree path escaped worktreeRoot', 'unsafe_worktree_path');
  runGit(['worktree', 'add', '-b', branchName, worktreePath, baseSha]);
  let finalWt; try { finalWt = realpathSync(worktreePath); } catch { finalWt = worktreePath; }
  // Share existing untracked local dependency dirs (node_modules, .venv, venv) without dirtying git status
  for (const depDir of LOCAL_DEP_DIRS) {
    const srcDep = join(realRepoRoot, depDir), dstDep = join(finalWt, depDir);
    const srcSt = statSafe(srcDep);
    if (!srcSt || srcSt.isSymbolicLink() || !srcSt.isDirectory() || statSafe(dstDep) !== null) continue;
    let tracked = false;
    try { runGit(['ls-files', '--error-unmatch', '--', depDir]); tracked = true; } catch {}
    if (tracked) continue;
    try {
      symlinkSync(srcDep, dstDep, 'dir');
      // .gitignore entries with trailing slash (e.g. "node_modules/") ignore dirs but not symlinks; add /<depDir> to private info/exclude if needed
      const dirty = makeGitRunner(finalWt, env, opts.gitExec)(['status', '--porcelain', '--', depDir]).trim();
      if (dirty) {
        const relEx = runGit(['rev-parse', '--git-path', 'info/exclude']).trim();
        if (relEx) {
          const exPath = resolve(realRepoRoot, relEx);
          const exSt = statSafe(exPath);
          if (!exSt || (!exSt.isSymbolicLink() && exSt.isFile())) {
            mkdirSync(dirname(exPath), { recursive: true });
            const cur = exSt ? readFileSync(exPath, 'utf8') : '';
            const lines = cur.split(/\r?\n/).map(l => l.trim());
            if (!lines.includes(`/${depDir}`) && !lines.includes(depDir)) {
              appendFileSync(exPath, `${cur && !cur.endsWith('\n') ? '\n' : ''}/${depDir}\n`, 'utf8');
            }
          }
        }
      }
    } catch {}
  }
  const afterCreate = typeof own(opts.hooks, 'after_create') === 'string' ? own(opts.hooks, 'after_create').trim() : '';
  let hookResult = null;
  if (afterCreate) {
    if (afterCreate.includes('\0')) fail('hooks.after_create invalid', 'invalid_hook');
    const hookMs = clamp(opts.hookTimeoutMs, 1, 300_000, 60_000);
    const hr = await runBoundedProcess('/bin/sh', ['-c', afterCreate], { cwd: finalWt, env: buildChildEnv({ baseEnv: env }), timeoutMs: hookMs, stallTimeoutMs: hookMs, spawnFn: opts.spawnFn, killFn: opts.killFn });
    hookResult = { exitCode: hr.exitCode, exitSignal: hr.exitSignal, timedOut: hr.timedOut, stalled: hr.stalled, stderr: redactOutbound(hr.stderr) };
    if (hr.exitCode !== 0 || hr.exitSignal || hr.timedOut || hr.stalled || hr.error) {
      try { runGit(['worktree', 'remove', '--force', finalWt]); runGit(['worktree', 'prune']); runGit(['branch', '-D', branchName]); } catch {}
      fail(redactOutbound(`hooks.after_create failed: ${hr.error?.message || hr.stderr || `exit ${hr.exitCode}`}`), 'hook_after_create_failed');
    }
  }
  return { worktreePath: finalWt, branchName, baseSha, hookResult };
}

export async function removeIssueWorktree(rawOpts = {}) {
  const opts = ownOpts(rawOpts), env = opts.env ?? process.env, realRepoRoot = assertRealRepoDir(opts.repoRoot);
  const rawTarget = opts.worktreePath;
  if (typeof rawTarget !== 'string' || !rawTarget || hasCtrl(rawTarget)) fail('worktreePath must be a valid path', 'unsafe_worktree_path');
  const resolvedTarget = resolve(rawTarget), isUnsafe = p => p === '/' || p === realRepoRoot || realRepoRoot.startsWith(p + sep);
  if (isUnsafe(resolvedTarget)) fail('Refusing to remove unsafe worktree path', 'unsafe_worktree_path');
  const st = statSafe(resolvedTarget);
  let exists = false, realTarget = resolvedTarget;
  if (st) { if (st.isSymbolicLink() || !st.isDirectory()) fail('Refusing symlink/non-dir worktree', 'unsafe_worktree_path'); realTarget = realpathSync(resolvedTarget); exists = true; }
  if (isUnsafe(realTarget)) fail('Resolved worktree target is unsafe', 'unsafe_worktree_path');
  if (opts.worktreeRoot != null) {
    let realRoot; try { realRoot = realpathSync(opts.worktreeRoot); } catch { fail('worktreeRoot does not exist', 'unsafe_worktree_path'); }
    if (!realTarget.startsWith(realRoot + sep)) fail('Worktree target lies outside worktreeRoot', 'unsafe_worktree_path');
  }
  const runGit = makeGitRunner(realRepoRoot, env, opts.gitExec);
  const beforeRemove = typeof own(opts.hooks, 'before_remove') === 'string' ? own(opts.hooks, 'before_remove').trim() : '';
  let hookResult = null;
  if (beforeRemove && exists) {
    const hookMs = clamp(opts.hookTimeoutMs, 1, 300_000, 30_000);
    const hr = await runBoundedProcess('/bin/sh', ['-c', beforeRemove], { cwd: realTarget, env: buildChildEnv({ baseEnv: env }), timeoutMs: hookMs, stallTimeoutMs: hookMs, spawnFn: opts.spawnFn, killFn: opts.killFn });
    hookResult = { exitCode: hr.exitCode, exitSignal: hr.exitSignal, timedOut: hr.timedOut, stalled: hr.stalled, stderr: redactOutbound(hr.stderr) };
  }
  for (const depDir of LOCAL_DEP_DIRS) {
    try { const ds = statSafe(join(realTarget, depDir)); if (ds?.isSymbolicLink()) unlinkSync(join(realTarget, depDir)); } catch {}
  }
  try { runGit(['worktree', 'remove', '--force', realTarget]); } catch (e) { if (exists && statSafe(realTarget)) throw e; }
  try { runGit(['worktree', 'prune']); } catch {}
  return { removed: true, pruned: true, worktreePath: realTarget, hookResult };
}

export function classifyRunnerFailure(rawOpts = {}) {
  const opts = ownOpts(rawOpts), exitCode = opts.exitCode ?? null, stderr = typeof opts.stderr === 'string' ? opts.stderr : '', err = opts.error;
  if (typeof opts.capExceeded === 'string' && opts.capExceeded.trim()) return { bucket: 'cap', retryable: false, reason: opts.capExceeded.trim() };
  if (opts.outputLimitExceeded) return { bucket: 'cap', retryable: false, reason: 'output_limit_exceeded' };
  if (opts.aborted) return { bucket: 'cap', retryable: false, reason: 'aborted' };
  if (opts.stalled) return { bucket: 'cap', retryable: false, reason: 'stalled' };
  if (opts.timedOut) return { bucket: 'cap', retryable: false, reason: 'timeout' };
  const errCode = own(err, 'code') ?? own(own(err, 'cause'), 'code');
  if (typeof errCode === 'string' && OUTAGE_ERR_CODES.has(errCode)) return { bucket: 'outage', retryable: true, reason: errCode };
  const httpStatus = num(own(err, 'status') ?? own(err, 'statusCode'));
  if (httpStatus === 401 || httpStatus === 403 || httpStatus === 429 || (httpStatus !== null && httpStatus >= 500 && httpStatus <= 599)) return { bucket: 'outage', retryable: true, reason: `http_${httpStatus}` };
  if (exitCode === 126 || exitCode === 127) return { bucket: 'outage', retryable: true, reason: `exit_${exitCode}` };
  const hm = STDERR_HTTP_RE.exec(stderr); if (hm) return { bucket: 'outage', retryable: true, reason: `http_${hm[1] || hm[2]}` };
  const cm = STDERR_CODE_RE.exec(stderr); if (cm) return { bucket: 'outage', retryable: true, reason: cm[1].toLowerCase().replace(/[\s_]+/g, '_') };
  const sig = typeof opts.exitSignal === 'string' && opts.exitSignal.trim() ? opts.exitSignal.trim() : null;
  return { bucket: 'code', retryable: false, reason: sig ? `signal_${sig}` : (Number.isInteger(exitCode) && exitCode !== 0 ? `exit_${exitCode}` : (exitCode === 0 ? 'ok' : 'runner_error')) };
}

export async function runStageInWorktree(rawOpts = {}) {
  const opts = ownOpts(rawOpts), stage = opts.stage, wt = opts.worktreePath, provName = opts.providerName, provCfg = opts.providerConfig;
  if (typeof stage !== 'string' || !stage.trim()) fail('stage must be a non-empty string', 'invalid_stage');
  if (typeof wt !== 'string' || !wt || hasCtrl(wt)) fail('worktreePath is invalid', 'unsafe_worktree_path');
  const wtStat = statSafe(wt);
  if (!wtStat || wtStat.isSymbolicLink() || !wtStat.isDirectory()) fail('worktreePath must be an existing non-symlink directory', 'unsafe_worktree_path');
  const env = opts.env ?? process.env, readOnly = opts.readOnly === true, lim = ownOpts(opts.limits), adapter = ownOpts(opts.accountAdapter);
  const maxTurns = clamp(lim.maxTurns ?? lim.max_turns, 1, 1000, 25);
  const timeoutMs = clamp(lim.timeoutMs ?? (num(lim.timeout_minutes) ? lim.timeout_minutes * 60_000 : null), 10, 240 * 60_000, 30 * 60_000);
  const stallTimeoutMs = clamp(lim.stallTimeoutMs ?? lim.stall_timeout_ms, 10, timeoutMs, Math.min(timeoutMs, 10 * 60_000));
  const maxCostUsd = clamp(lim.maxCostUsd ?? lim.max_cost_usd, 0.0001, 500, 15);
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
    const childEnv = buildChildEnv({ baseEnv: env, providerEnv: account.status === 'ok' ? (account.env ?? {}) : {}, readOnly, providerName: envScope, isolateGh: true, noPr: opts.noPr === true });
    const execAttempt = async effortVal => {
      if (inv?.promptFileToCleanup) { try { rmSync(inv.promptFileToCleanup, { force: true }); } catch {} }
      inv = buildProviderInvocation({ providerName: provName, providerConfig: provCfg, readOnly, ephemeral: opts.ephemeral === true || readOnly, prompt: opts.prompt, modelOverride: opts.modelOverride, effort: effortVal, runDir: opts.runDir, logFilePath: opts.logFilePath, extraArgs: account.extraArgs ?? account.lease?.extraArgs ?? [] });
      let streamTurns = 0;
      const onStdoutLine = line => {
        if (!line.startsWith('{')) return null;
        let obj; try { obj = JSON.parse(line); } catch { return null; }
        if (obj?.type === 'turn.completed') streamTurns += 1;
        const turns = num(obj?.result?.num_turns ?? obj?.num_turns) ?? streamTurns;
        if (turns > maxTurns) return 'max_turns';
        const cost = num(obj?.total_cost_usd ?? obj?.cost_usd ?? obj?.usage?.cost_usd);
        return cost !== null && cost > maxCostUsd ? 'max_cost_usd' : null;
      };
      const p = await runBoundedProcess(inv.bin, inv.args, { cwd: wt, env: childEnv, stdinText: inv.stdinText, timeoutMs, stallTimeoutMs, graceMs: clamp(lim.graceMs, 10, 10_000, 500), maxOutputBytes: clamp(lim.maxOutputBytes, 1024, 32 * 1024 * 1024, 8 * 1024 * 1024), onStdoutLine, signal: opts.signal, osLowPriority: Boolean(opts.osLowPriority), spawnFn: opts.spawnFn, killFn: opts.killFn });
      const pr = parseProviderOutput({ providerName: provName, providerArgv: [inv.bin, ...inv.args], stdout: p.stdout, stderr: p.stderr, exitCode: p.exitCode, outJsonPath: opts.outJsonPath });
      return { proc: p, parsed: pr };
    };
    let { proc, parsed } = await execAttempt(opts.effort);
    if (opts.effort && (!parsed.ok || proc.exitCode !== 0) && EFFORT_UNSUPPORTED_RE.test(`${proc.stderr}\n${proc.stdout}\n${parsed.error ?? ''}`)) {
      ({ proc, parsed } = await execAttempt(''));
    }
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
    return {
      ok, stage, provider: provName, readOnly, exitCode: proc.exitCode, exitSignal: proc.exitSignal, timedOut: proc.timedOut, stalled: proc.stalled, aborted: proc.aborted, outputLimitExceeded: proc.outputLimitExceeded, capExceeded, durationMs: proc.durationMs,
      parsed: { ...parsed, text: redactedText, json: safeJson }, text: redactedText, json: safeJson, stdout: redactOutbound(proc.stdout), stderr: redactOutbound(proc.stderr),
      error: ok ? null : redactOutbound(proc.error?.message || parsed.error || failure?.reason || 'stage failed'), failure, skippedCreditCount: account.skippedCreditCount ?? 0,
    };
  } finally {
    if (inv?.promptFileToCleanup) { try { rmSync(inv.promptFileToCleanup, { force: true }); } catch {} }
    if (account.lease) await releaseFn(account.lease, { outcome, rateLimited, ...(releaseReason ? { reason: releaseReason } : {}), now: opts.now });
  }
}
