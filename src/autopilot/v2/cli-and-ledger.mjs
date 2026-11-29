// Prompt: prompts/autopilot-v2/cli-and-ledger.prompt.md

import { execFileSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import * as nativeFs from 'node:fs';
import { hostname } from 'node:os';
import { join, resolve } from 'node:path';
import { assertSafePrivateDir, isPathAtOrInside, readJsonObjectQuiet, writeAtomicPrivate } from '../../shared/atomic-fs.mjs';
import { autopilotStateRoot, shortHash } from '../../shared/state-dir.mjs';
import { acquireLocalTickLock, claimIssue, createGhApi, detectDependencyCycles, fetchBlockedBy, filterTrustedComments, heartbeatClaim, linkBlockedBy, releaseClaim, releaseLocalTickLock, resolveBundleClaim, resolvePinnedRepo, unwrapEnvelope } from './claims-and-trust.mjs';
import { executeMergeGate } from './merge-and-protected-gate.mjs';
import { checkPostMergeHealth, clearBreakerState, readBreakerState, tripCircuitBreaker } from './post-merge-breaker.mjs';
import { selectReviewerProvider } from './providers.mjs';
import { FAIL_CLOSED_REDACTED, redactJsonLine, redactOutbound, registerEnvSecrets } from './secret-redaction.mjs';
import { runVerifyGate } from './verify-gate.mjs';
import { WorkflowValidationError, ejectPlaybook, loadPlaybook, loadWorkflow, unwrapEnvArgv } from './workflow-loader.mjs';
import { createIssueWorktree, removeIssueWorktree, runStageInWorktree } from './workspace-runner.mjs';

const WORKPAD_HEADER = '## PDD Autopilot Workpad', VNEXT_LABEL = 'pdd:autopilot-v2', SHA40_RE = /^[0-9a-f]{40}$/i, MODES = new Set(['observe', 'auto']), INVESTIGATE_LAYERS = new Set(['architecture', 'lint', 'test', 'playbook']);
const CLASSIFIER_CLASSES = new Set(['ready', 'needs-beef', 'needs-person', 'duplicate', 'already-fixed', 'cross-repo']), CLASSIFIER_MODES = new Set(['bug', 'feature', 'small-change']), LAND_FAIL_CONC = new Set(['failure', 'timed_out', 'error', 'startup_failure']), PLANNER_KEYS = ['independent', 'bundles', 'dependencies', 'needs_person', 'duplicates'], INVESTIGATE_KEYS = ['root_cause', 'evidence', 'recommended_layer', 'recommended_fix', 'report_markdown'];
const SKIP_WP_STATUS = new Set(['needs-person', 'duplicate', 'already-fixed', 'cross-repo', 'held-observe', 'held-protected', 'held-breaker', 'review-before-exec-hold', 'blocked', 'enqueue-mq', 'merge-squash', 'merge-commit', 'repair-exhausted', 'failed', 'land-failed']);
const PR_THREADS_QUERY = 'query($owner: String!, $repo: String!, $number: Int!) { repository(owner: $owner, name: $repo) { pullRequest(number: $number) { reviewThreads(first: 100) { nodes { id isResolved comments(first: 100) { nodes { id body author { login } } pageInfo { hasNextPage } } } pageInfo { hasNextPage } } } } }';
const fail = (msg, code, cause) => { throw Object.assign(new Error(msg, cause !== undefined ? { cause } : undefined), { code }); };
const own = (o, k) => (o && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined), ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null)), ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null), posInt = v => Number.isSafeInteger(v) && v > 0;
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; }, nonEmpty = v => typeof v === 'string' && v.trim().length > 0 && !hasCtrl(v);
const resolveNowMs = (now = Date.now) => { const t = typeof now === 'function' ? now() : now; return Number.isFinite(t) && Math.abs(t) <= 8.64e15 ? t : fail('Invalid timestamp', 'invalid_time'); };
const flagOf = (flags, ...keys) => { const f = ownOpts(flags); for (const k of keys) { if (own(f, k) !== undefined) return own(f, k); if (own(f, `--${k}`) !== undefined) return own(f, `--${k}`); } return undefined; };
const parseIntFlag = (raw, min, max, name) => { const s = typeof raw === 'number' ? String(raw) : String(raw ?? '').trim().replace(/^#/, ''), n = /^[1-9]\d{0,9}$/.test(s) ? Number(s) : Number.NaN; return Number.isSafeInteger(n) && n >= min && n <= max ? n : fail(`Invalid ${name}: ${raw}`, 'invalid_flag'); };
const defaultGitExec = env => (args, opts = {}) => execFileSync('git', args, { encoding: 'utf8', shell: false, stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 4 * 1024 * 1024, env: { ...env, GIT_TERMINAL_PROMPT: '0' }, ...opts });
const readGit = (wt, args, env, deps, trim = true) => { const s = String((deps.gitExec ?? defaultGitExec(env))(args, { cwd: wt }) ?? ''); return trim ? s.trim() : s; }, tryResolveRepo = (cwd, gitExec) => { try { return resolvePinnedRepo({ cwd, gitExec }); } catch { return null; } }, defaultMachine = () => `m-${shortHash(hostname()).slice(0, 12)}`;
const listRepoFiles = (cwd, env, deps) => { try { const all = readGit(cwd, ['ls-files'], env, deps).split(/\r?\n/).filter(Boolean); return { files: all.slice(0, 2000), truncated: all.length > 2000 }; } catch { return { files: [], truncated: false }; } };
const listRecentCommits = (cwd, base, env, deps) => { for (const ref of [`origin/${base}`, 'HEAD']) { try { const s = readGit(cwd, ['log', '--no-merges', '-n', '30', '--pretty=format:%h %s', ref], env, deps); if (s) return s.split(/\r?\n/).filter(Boolean).slice(0, 30).map(l => redactOutbound(l)); } catch {} } return []; };
const probeAvailableProviders = (provs, env, f = nativeFs) => { const dirs = String(own(env, 'PATH') ?? '').split(process.platform === 'win32' ? ';' : ':').filter(Boolean), xOk = (f.constants ?? nativeFs.constants).X_OK, isExec = p => { try { f.accessSync(p, xOk); return f.statSync(p).isFile(); } catch { return false; } }, can = b => Boolean(b) && (b.includes('/') || b.includes('\\') ? isExec(b) : dirs.some(d => isExec(join(d, b)))); return Object.keys(provs).filter(k => k !== 'default' && k !== 'reviewer' && isPlainObj(own(provs, k)) && can((() => { try { return unwrapEnvArgv(own(own(provs, k), 'read_only_cmd') ?? []).effectiveArgv[0] || ''; } catch { return ''; } })())); };
const validateProvider = (cfg, req) => { const n = req || own(cfg.providers, 'default'); if (!nonEmpty(n) || !isPlainObj(own(cfg.providers, n))) fail(`Unknown provider "${String(req ?? n)}"`, 'invalid_provider'); return n; };
const stageDiag = (label, res, why = '') => { const p = []; if (res?.timedOut) p.push('timedOut'); if (res?.stalled) p.push('stalled'); if (res?.capExceeded) p.push(`capExceeded=${res.capExceeded}`); if (res?.outputLimitExceeded) p.push('outputLimitExceeded'); if (res?.aborted) p.push('aborted'); if (res?.exitSignal) p.push(`signal=${res.exitSignal}`); else if (typeof res?.exitCode === 'number' && res.exitCode !== 0) p.push(`exit=${res.exitCode}`); if (typeof res?.error === 'string' && res.error.trim()) p.push(res.error.trim().slice(0, 220)); else if (res?.failure?.reason) p.push(String(res.failure.reason)); if ((res?.ok !== false || !p.length) && why) p.push(why); const st = typeof res?.stderr === 'string' ? res.stderr.trim().replace(/\s+/g, ' ').slice(0, 200) : ''; if (res?.ok === false && st && !p.some(x => x.includes(st.slice(0, 60)))) p.push(`stderr=${st}`); return p.length ? `${label} (${p.join('; ')})` : label; };
const loadWf = (cwd, baseRef, gitExec, fb = false) => { try { return loadWorkflow({ cwd, baseRef, gitExec }); } catch (e) { if (fb && e instanceof WorkflowValidationError && e.code === 'untrusted_load_error') return loadWorkflow({ cwd, baseRef, gitExec: () => null }); throw e; } };
function makeGhClient({ ghApi, ghGraphql, repository, env, stateRoot } = {}) {
  const api = ghApi ?? createGhApi({ purpose: 'v2-cli', env, stateRoot, timeout: 45_000, repository }), rest = async (method, path, body) => { const c = String(path ?? '').replace(/^\/+/, ''); return unwrapEnvelope(await api({ method, path: c, endpoint: c, ...(body !== undefined ? { body } : {}), ...(repository ? { repository } : {}) })); };
  return { ghApi: api, ghGraphql: ghGraphql ?? (async ({ query, variables }) => rest('POST', 'graphql', { query, variables })), rest };
}
function resolveStore(subDir, ext, { stateRoot, repoKey, env }) {
  if (!nonEmpty(repoKey)) fail('repoKey must be a non-empty control-free string', 'invalid_repo_key');
  if (stateRoot !== undefined && !nonEmpty(stateRoot)) fail('stateRoot must be a non-empty control-free path', 'invalid_state_root');
  const normRepo = repoKey.trim().toLowerCase(), dir = join(stateRoot !== undefined ? resolve(stateRoot) : autopilotStateRoot({ env }), subDir);
  return { normRepo, dir, file: join(dir, `${shortHash(normRepo)}${ext}`) };
}
function assertWritableStore(f, dir, file, label) {
  assertSafePrivateDir(f, dir, { label }); if (!isPathAtOrInside(file, dir, f)) fail(`${label} path escaped state directory`, 'unsafe_runtime_dir');
  try { const st = f.lstatSync(file); if (st.isSymbolicLink() || !st.isFile()) fail(`Refusing non-regular ${label} file`, 'symlink_rejected'); } catch (e) { if (own(e, 'code') !== 'ENOENT') throw e; }
}
export function shouldRouteToVnext(raw = {}) {
  const opts = ownOpts(raw), cli = typeof opts.cliEngine === 'string' ? opts.cliEngine.trim().toLowerCase() : '';
  if (cli) return { vnext: cli === 'vnext', reason: cli === 'vnext' ? 'cli-flag' : (cli === 'core' ? 'cli-flag-core' : 'cli-flag-other') };
  const ap = isPlainObj(opts.pddConfig) ? own(opts.pddConfig, 'autopilot') : null, cfg = isPlainObj(ap) && typeof own(ap, 'engine') === 'string' ? own(ap, 'engine').trim().toLowerCase() : '';
  if (cfg === 'vnext' || cfg === 'core') return { vnext: cfg === 'vnext', reason: cfg === 'vnext' ? 'pdd-config' : 'pdd-config-core' };
  const target = (typeof opts.vnextLabel === 'string' && opts.vnextLabel.trim() ? opts.vnextLabel.trim() : VNEXT_LABEL).toLowerCase();
  if (Array.isArray(opts.issueLabels) && ownItems(opts.issueLabels).some(item => (typeof item === 'string' ? item : (isPlainObj(item) && typeof own(item, 'name') === 'string' ? own(item, 'name') : '')).trim().toLowerCase() === target)) return { vnext: true, reason: 'issue-label' };
  return { vnext: false, reason: 'legacy-default' };
}
export function formatWorkpadComment(state = {}, extraSecrets = [], options = {}) {
  const s = ownOpts(state), nums = v => (Array.isArray(v) && v.length ? ownItems(v).map(n => `#${n}`).join(', ') : (typeof v === 'string' && v.trim() ? v.trim() : 'none'));
  const bundle = typeof s.bundle === 'string' && s.bundle.trim() ? s.bundle.trim() : (Array.isArray(s.bundledChildren) && s.bundledChildren.length ? `#${s.parentIssue ?? s.issue ?? '?'} + ${nums(s.bundledChildren)}` : 'none');
  const hold = Array.isArray(s.protectedHold) && s.protectedHold.length ? ownItems(s.protectedHold).join(', ') : (typeof s.protectedHold === 'string' && s.protectedHold.trim() ? s.protectedHold.trim() : 'none');
  const pr = typeof s.prUrl === 'string' && s.prUrl.trim() ? s.prUrl.trim() : (typeof s.pr === 'string' && s.pr.trim() ? s.pr.trim() : (posInt(s.prNumber) ? `#${s.prNumber}` : 'none')), head = typeof s.headSha === 'string' && s.headSha.trim() ? s.headSha.trim().slice(0, 12) : 'none';
  const lines = [WORKPAD_HEADER, '', `- **Issue:** ${posInt(s.issue) ? `#${s.issue}` : 'none'}`, `- **Stage:** \`${s.stage || 'idle'}\``, `- **Mode:** \`${s.mode || 'observe'}\``, `- **Status:** \`${s.status || 'active'}\``, `- **Bundle:** ${bundle}`, `- **Blocked-By:** ${nums(s.blockedBy)}`, `- **Protected-Hold:** ${hold}`, `- **PR:** ${pr}`, `- **HEAD:** \`${head}\``, `- **Checks:** ${s.checks || 'pending'}`, `- **Next:** ${s.next || 'none'}`, `- **Updated:** ${s.updatedAt || new Date().toISOString()}`];
  const q = s.question, rawSpec = typeof s.specMarkdown === 'string' ? s.specMarkdown : (typeof s.spec_markdown === 'string' ? s.spec_markdown : '');
  if (isPlainObj(q) && typeof own(q, 'prompt') === 'string' && own(q, 'prompt').trim()) {
    lines.push('', '### Question', '', own(q, 'prompt').trim());
    if (Array.isArray(own(q, 'options'))) for (const o of ownItems(own(q, 'options'))) if (typeof o === 'string' && o.trim()) lines.push(`- ${o.trim()}`);
    if (typeof own(q, 'recommended') === 'string' && own(q, 'recommended').trim()) lines.push('', `Recommended: ${own(q, 'recommended').trim()}`);
  } else if (typeof q === 'string' && q.trim()) lines.push('', '### Question', '', q.trim());
  if (rawSpec.trim()) { const rs = redactOutbound(rawSpec, extraSecrets, options).trim(); if (rs === FAIL_CLOSED_REDACTED) return `${WORKPAD_HEADER}\n\n${FAIL_CLOSED_REDACTED}`; if (rs) lines.push('', '### Refined Spec', '', rs.slice(0, 12_000)); }
  const redacted = redactOutbound(lines.join('\n'), extraSecrets, options), nl = redacted.indexOf('\n');
  if (redacted === FAIL_CLOSED_REDACTED || !redacted.startsWith(WORKPAD_HEADER)) return `${WORKPAD_HEADER}\n\n${FAIL_CLOSED_REDACTED}`;
  return nl < 0 ? redacted : `${redacted.slice(0, nl)}\n${redacted.slice(nl + 1).replace(/^[ \t]*##[ \t]+PDD[ \t]+Autopilot[ \t]+Workpad\b/gmi, '### PDD Autopilot Workpad')}`;
}
export function appendLedgerEntry(rawOpts = {}) {
  const opts = ownOpts(rawOpts), f = opts.fs ?? nativeFs; if (!isPlainObj(opts.entry)) fail('Ledger entry must be a plain object', 'invalid_entry');
  const { normRepo, dir, file } = resolveStore('v2-ledger', '.jsonl', opts); assertWritableStore(f, dir, file, 'Autopilot v2 ledger');
  const at = new Date(resolveNowMs(opts.now)).toISOString(), line = redactJsonLine({ v: 1, at, repo: normRepo, ...opts.entry }, opts.extraSecrets, opts.redactionOpts);
  const c = f.constants ?? nativeFs.constants, fd = f.openSync(file, c.O_WRONLY | c.O_CREAT | c.O_APPEND | (c.O_NOFOLLOW || 0), 0o600);
  try { if (!f.fstatSync(fd).isFile()) fail('Refusing non-regular ledger file', 'symlink_rejected'); f.writeSync(fd, `${line}\n`, undefined, 'utf8'); } finally { f.closeSync(fd); }
  try { f.chmodSync?.(file, 0o600); } catch {} return { ledgerPath: file, line, entry: JSON.parse(line) };
}
export function readLedger(rawOpts = {}) {
  const opts = ownOpts(rawOpts), f = opts.fs ?? nativeFs, limit = opts.limit === undefined ? 50 : opts.limit; if (!Number.isSafeInteger(limit) || limit < 0) fail('limit must be a non-negative safe integer', 'invalid_limit');
  const { dir, file } = resolveStore('v2-ledger', '.jsonl', opts);
  try { const ds = f.lstatSync(dir); if (ds.isSymbolicLink() || !ds.isDirectory()) fail('Refusing non-directory ledger dir', 'symlink_rejected'); } catch (e) { if (own(e, 'code') === 'ENOENT') return []; throw e; }
  if (!isPathAtOrInside(file, dir, f)) fail('Ledger path escaped state directory', 'unsafe_runtime_dir');
  try { const fsSt = f.lstatSync(file); if (fsSt.isSymbolicLink() || !fsSt.isFile()) fail('Refusing non-regular ledger file', 'symlink_rejected'); } catch (e) { if (own(e, 'code') === 'ENOENT') return []; throw e; }
  let raw = '';
  if (typeof f.openSync === 'function' && typeof f.fstatSync === 'function' && typeof f.closeSync === 'function') { const c = f.constants ?? nativeFs.constants, fd = f.openSync(file, c.O_RDONLY | (c.O_NOFOLLOW || 0)); try { if (!f.fstatSync(fd).isFile()) fail('Refusing non-regular ledger file', 'symlink_rejected'); raw = f.readFileSync(fd, 'utf8'); } finally { f.closeSync(fd); } } else raw = f.readFileSync(file, 'utf8');
  if (limit === 0) return [];
  const rows = []; for (const l of raw.split(/\r?\n/)) { const t = l.trim(); if (!t) continue; try { const o = JSON.parse(t); if (isPlainObj(o)) rows.push(o); } catch {} } return rows.slice(-limit);
}
const makeReply = (exitCode, text, jsonObj, asJson) => {
  const safeJson = jsonObj == null ? null : JSON.parse(redactJsonLine(jsonObj)), safeText = redactOutbound(String(text ?? '')), body = asJson ? JSON.stringify(safeJson ?? { ok: exitCode === 0, message: safeText }, null, 2) : safeText;
  return { exitCode, stdout: exitCode === 0 ? body : '', stderr: exitCode === 0 ? '' : body, json: safeJson };
};
const saveRunner = (stateRoot, repoKey, data, f = nativeFs) => { const { dir, file } = resolveStore('v2-runner', '.json', { stateRoot, repoKey }); assertWritableStore(f, dir, file, 'Autopilot v2 runner'); writeAtomicPrivate(f, file, `${JSON.stringify(JSON.parse(redactJsonLine(data)), null, 2)}\n`); return file; };
const readRunner = (stateRoot, repoKey, f = nativeFs) => { const { dir, file } = resolveStore('v2-runner', '.json', { stateRoot, repoKey }); try { if (f.lstatSync(dir).isSymbolicLink() || f.lstatSync(file).isSymbolicLink()) return null; } catch { return null; } return readJsonObjectQuiet(f, file); };
const isOpenIssue = it => isPlainObj(it) && posInt(own(it, 'number')) && !own(it, 'pull_request') && (own(it, 'state') === undefined || String(own(it, 'state')).toLowerCase() === 'open'), fmtComments = list => list.map(c => ({ author: own(own(c, 'user'), 'login') ?? own(own(c, 'author'), 'login') ?? own(c, 'author'), body: own(c, 'body') ?? '', ...(own(c, 'path') ? { path: own(c, 'path'), line: own(c, 'line') ?? null } : {}) }));
const listOpenIssues = async (gh, o, r) => { const raw = await gh.rest('GET', `repos/${o}/${r}/issues?state=open&per_page=100`); return Array.isArray(raw) ? ownItems(raw).filter(isOpenIssue) : []; }, fetchTrustedIssueComments = async (gh, o, r, num, trustedUsers) => { const raw = await gh.rest('GET', `repos/${o}/${r}/issues/${num}/comments?per_page=100`); return filterTrustedComments({ owner: o, repo: r, comments: Array.isArray(raw) ? raw : [], trustedUsers, ghApi: gh.ghApi }); };
function resolveModeAndBreaker({ reqMode, wf, repoKey, stateRoot, deps, refuseBreakerAuto = false, dryRun = false }) {
  let breaker = readBreakerState({ stateRoot, repoKey, fs: deps.fs }); if (reqMode === 'observe' && !dryRun) breaker = clearBreakerState({ stateRoot, repoKey, now: deps.now, fs: deps.fs });
  if (reqMode === 'auto' && wf.config.mode !== 'auto') return { err: { code: 2, msg: `Refusing --mode auto: trusted ${wf.sourceRef} sets mode: ${wf.config.mode}.`, key: 'auto_not_enabled_in_workflow' } };
  if (refuseBreakerAuto && reqMode === 'auto' && breaker.active) return { err: { code: 2, msg: 'Refusing --mode auto while circuit breaker is active.', key: 'breaker_active' } };
  return { breaker, effectiveMode: reqMode === 'observe' || breaker.active || wf.config.mode !== 'auto' ? 'observe' : 'auto' };
}
async function runStage({ stage, playbook, cwd, worktreePath, baseRef, config, providerName, readOnly, payload, stateRoot, env, deps }) {
  const pb = loadPlaybook(playbook, { cwd, baseRef: baseRef ?? config.base, gitExec: deps.gitExec }), prompt = `${pb.content}\n\n---\n\n## Runtime Input (JSON)\n${redactJsonLine(payload)}`;
  return (deps.runStage ?? runStageInWorktree)({ stage, playbook, worktreePath: worktreePath ?? (nativeFs.existsSync(cwd) ? nativeFs.realpathSync(cwd) : cwd), providerName, providerConfig: own(config.providers, providerName), readOnly, prompt, payload, limits: config, stateRoot, env, spawnFn: deps.spawnFn, killFn: deps.killFn, now: deps.now, accountAdapter: deps.accountAdapter });
}
async function upsertWorkpad(gh, owner, repo, issueNumber, state, trustedComments = []) {
  const body = formatWorkpadComment({ issue: issueNumber, ...state }), existing = ownItems(trustedComments).find(c => isPlainObj(c) && typeof own(c, 'body') === 'string' && own(c, 'body').trimStart().startsWith(WORKPAD_HEADER) && posInt(own(c, 'id')));
  if (existing) { await gh.rest('PATCH', `repos/${owner}/${repo}/issues/comments/${own(existing, 'id')}`, { body }); return { updated: true, commentId: own(existing, 'id'), body }; }
  const created = await gh.rest('POST', `repos/${owner}/${repo}/issues/${issueNumber}/comments`, { body }), cid = isPlainObj(created) ? own(created, 'id') ?? null : null;
  if (posInt(cid) && Array.isArray(trustedComments) && !Object.isFrozen(trustedComments)) trustedComments.push({ id: cid, body }); return { updated: false, commentId: cid, body };
}
function shouldSkipHandledIssue(trustedComments) {
  const list = ownItems(trustedComments), wp = list.find(c => isPlainObj(c) && typeof own(c, 'body') === 'string' && own(c, 'body').trimStart().startsWith(WORKPAD_HEADER)), st = wp ? /^- \*\*Status:\*\* `([a-z-]+)`$/m.exec(own(wp, 'body'))?.[1] : null;
  if (!st || !SKIP_WP_STATUS.has(st)) return false; if (st !== 'needs-person') return true;
  const wpId = own(wp, 'id'), wpTs = Date.parse(String(own(wp, 'updated_at') ?? own(wp, 'created_at') ?? ''));
  return !list.some(c => { if (!isPlainObj(c) || c === wp) return false; const b = String(own(c, 'body') ?? ''); if (b.trimStart().startsWith(WORKPAD_HEADER) || b.includes('<!-- pdd:claim ')) return false; const cId = own(c, 'id'), cTs = Date.parse(String(own(c, 'created_at') ?? own(c, 'updated_at') ?? '')); return Number.isFinite(wpTs) && Number.isFinite(cTs) ? (cTs > wpTs || (cTs === wpTs && posInt(cId) && posInt(wpId) && cId > wpId)) : (posInt(cId) && posInt(wpId) && cId > wpId); });
}
function validateClusterPlan(plan) {
  if (!isPlainObj(plan) || Object.keys(plan).length !== PLANNER_KEYS.length || !PLANNER_KEYS.every(k => Array.isArray(own(plan, k)))) fail('BACKLOG-PLANNER output must contain exact 5 array buckets', 'invalid_plan');
  const edges = [], bundleEdges = [], slots = [], collect = (items, k1, k2, flip, out, label) => { for (const it of ownItems(items)) { const a = isPlainObj(it) ? own(it, k1) : null, bs = isPlainObj(it) ? own(it, k2) : null; if (!posInt(a) || !Array.isArray(bs) || (flip && bs.length === 0) || ownItems(bs).some(b => !posInt(b))) fail(`Invalid ${label} entry in BACKLOG-PLANNER output`, 'invalid_plan'); slots.push(a); for (const b of ownItems(bs)) { if (flip) slots.push(b); out.push(flip ? [b, a] : [a, b]); } } };
  collect(own(plan, 'dependencies'), 'issue', 'blocked_by', false, edges, 'dependency'); collect(own(plan, 'bundles'), 'parent', 'children', true, bundleEdges, 'bundle');
  for (const k of ['independent', 'needs_person']) for (const it of ownItems(own(plan, k))) { const n = isPlainObj(it) ? own(it, 'issue') : null; if (!posInt(n)) fail(`Invalid ${k} entry in BACKLOG-PLANNER output`, 'invalid_plan'); slots.push(n); }
  for (const it of ownItems(own(plan, 'duplicates'))) { const n = isPlainObj(it) ? own(it, 'issue') : null, d = isPlainObj(it) ? own(it, 'duplicate_of') : null; if (!posInt(n) || !posInt(d) || n === d) fail('Invalid duplicate entry in BACKLOG-PLANNER output', 'invalid_plan'); slots.push(n); }
  const cyc = detectDependencyCycles([...edges, ...bundleEdges]); if (cyc.hasCycle) fail(`Dependency cycle detected: ${JSON.stringify(cyc.cycles)}`, 'dependency_cycle');
  if (new Set(slots).size !== slots.length) fail('Overlapping issue placement in BACKLOG-PLANNER output', 'invalid_plan'); return { edges, bundleEdges };
}
async function cmdCluster({ flags, cwd, env, stateRoot, deps, asJson }) {
  const limitRaw = flagOf(flags, 'limit'), limit = limitRaw !== undefined ? parseIntFlag(limitRaw, 1, 200, '--limit') : 50, apply = flagOf(flags, 'apply') === true;
  const wf = loadWorkflow({ cwd, baseRef: deps.baseRef, gitExec: deps.gitExec }), repo = resolvePinnedRepo({ cwd, gitExec: deps.gitExec }), providerName = validateProvider(wf.config, flagOf(flags, 'provider', 'agent'));
  const gh = makeGhClient({ ghApi: deps.ghApi, ghGraphql: deps.ghGraphql, repository: repo.fullName, env, stateRoot }), openIssues = (await listOpenIssues(gh, repo.owner, repo.repo)).slice(0, limit), sanitized = [], nodeIdByNum = new Map();
  let strippedUntrustedComments = 0;
  for (const iss of openIssues) {
    const num = own(iss, 'number'), filt = own(iss, 'comments') === 0 ? { trustedComments: [], strippedCount: 0 } : await fetchTrustedIssueComments(gh, repo.owner, repo.repo, num, wf.config.trusted_users);
    if (typeof own(iss, 'node_id') === 'string') nodeIdByNum.set(num, own(iss, 'node_id'));
    strippedUntrustedComments += filt.strippedCount; sanitized.push({ number: num, title: own(iss, 'title') ?? '', body: own(iss, 'body') ?? '', labels: own(iss, 'labels') ?? [], comments: fmtComments(filt.trustedComments) });
  }
  const rf = listRepoFiles(cwd, env, deps), res = await runStage({ stage: 'cluster', playbook: 'BACKLOG-PLANNER.md', cwd, baseRef: wf.config.base, config: wf.config, providerName, readOnly: true, payload: { repo: repo.fullName, base_branch: wf.config.base, protected_paths: wf.config.protected_paths, open_issues: sanitized, repo_files: rf.files, repo_files_truncated: rf.truncated, recent_commits: listRecentCommits(cwd, wf.config.base, env, deps) }, stateRoot, env, deps });
  if (!res.ok || !res.json) return makeReply(1, stageDiag('BACKLOG-PLANNER failed', res, 'missing JSON plan'), { ok: false, subcommand: 'cluster', error: stageDiag('cluster_failed', res, 'missing JSON plan'), failure: res.failure ?? null }, asJson);
  const { edges, bundleEdges } = validateClusterPlan(res.json), linked = [], planned = apply ? edges.filter(([a, b]) => nodeIdByNum.has(a) && nodeIdByNum.has(b)) : [];
  if (apply && (planned.length > 0 || bundleEdges.length > 0)) {
    const acc = [], existingByIss = new Map();
    for (const issNum of nodeIdByNum.keys()) {
      const blk = await fetchBlockedBy({ owner: repo.owner, repo: repo.repo, issueNumber: issNum, ghGraphql: gh.ghGraphql }), s = existingByIss.get(issNum) ?? new Set();
      if (blk.reason === 'clear' || blk.reason === 'open-blockers' || blk.reason === 'truncated') for (const b of blk.openBlockers) { s.add(b.number); acc.push([issNum, b.number]); const iid = nodeIdByNum.get(issNum); if (iid && b.id) acc.push([iid, b.id]); }
      existingByIss.set(issNum, s);
    }
    if (detectDependencyCycles([...acc, ...planned, ...bundleEdges]).hasCycle) return makeReply(1, 'Failed linking blocked-by: cycle-detected', { ok: false, subcommand: 'cluster', error: 'cycle-detected', linked }, asJson);
    for (const [issNum, blkNum] of planned) {
      const issueId = nodeIdByNum.get(issNum), blockingIssueId = nodeIdByNum.get(blkNum), seen = existingByIss.get(issNum) ?? new Set();
      if (seen.has(blkNum)) { linked.push({ issue: issNum, blockedBy: blkNum, alreadyLinked: true }); continue; }
      const lr = await linkBlockedBy({ owner: repo.owner, repo: repo.repo, issueId, blockingIssueId, issueNumber: issNum, blockingIssueNumber: blkNum, existingEdges: acc, ghGraphql: gh.ghGraphql });
      if (!lr.linked) return makeReply(1, `Failed linking #${issNum} blocked-by #${blkNum}: ${lr.reason}`, { ok: false, subcommand: 'cluster', error: lr.reason, linked }, asJson);
      acc.push([issNum, blkNum], [issueId, blockingIssueId]); seen.add(blkNum); existingByIss.set(issNum, seen); linked.push({ issue: issNum, blockedBy: blkNum });
    }
  }
  appendLedgerEntry({ stateRoot, repoKey: repo.fullName, entry: { event: 'cluster', applied: apply, bundles: res.json.bundles, dependencies: res.json.dependencies, linkedCount: linked.length, strippedUntrustedComments }, now: deps.now, fs: deps.fs, env });
  return makeReply(0, `Clustered ${openIssues.length} issue(s) for ${repo.fullName}${apply ? ` (linked ${linked.length} blocked-by)` : ' (read-only)'}.`, { ok: true, subcommand: 'cluster', repo: repo.fullName, applied: apply, plan: res.json, linked, strippedUntrustedComments }, asJson);
}
async function openOrUpdatePr({ gh, repo, branchName, baseBranch, issue, mode = 'bug', bundledChildren, changedFiles = [], summary, solveMeta = null, verifyReceipt = null, breakIt = null, reviewMeta = null, worktreePath, env, deps }) {
  const isDocs = changedFiles.length > 0 && changedFiles.every(f => /^(?:docs\/|README|CHANGELOG)/i.test(f) || /\.mdx?$/i.test(f)), prefix = mode === 'feature' ? 'Feat' : (mode === 'small-change' ? (isDocs ? 'Docs' : 'Chore') : 'Fix');
  let add = 0, del = 0, statFiles = 0; try { for (const l of readGit(worktreePath, ['diff', '--numstat', `origin/${baseBranch}...HEAD`], env, deps).split(/\r?\n/)) { const [a, d] = l.split('\t'); if (a && d) { statFiles += 1; if (/^\d+$/.test(a)) add += Number(a); if (/^\d+$/.test(d)) del += Number(d); } } } catch {}
  const diffLine = statFiles > 0 ? `+${add}/-${del} across ${statFiles} file(s)` : `${changedFiles.length} changed file(s)`, vChecks = Array.isArray(own(verifyReceipt, 'checks')) ? ownItems(own(verifyReceipt, 'checks')) : [], focused = vChecks.some(c => own(c, 'name') === 'pdd-prove' && String(own(c, 'command') ?? '').includes('--focused'));
  const verifyLine = vChecks.length ? `${vChecks.map(c => `${own(c, 'name')}:${own(c, 'passed') ? 'PASS' : 'FAIL'}`).join(', ')}${focused ? ' (focused; full suite runs in CI)' : ''}` : 'passed', brkMat = Array.isArray(own(breakIt, 'matrix')) ? own(breakIt, 'matrix').length : 0;
  const revLine = reviewMeta ? `${reviewMeta.verdict || 'PASS'} (${reviewMeta.reviewerName || 'reviewer'}, ${reviewMeta.crossFamily ? 'cross-family' : 'same-family observe'}${reviewMeta.advisoryCount ? `, ${reviewMeta.advisoryCount} advisory` : ''})` : 'PASS', choices = Array.isArray(own(solveMeta, 'choices')) ? ownItems(own(solveMeta, 'choices')).filter(Boolean) : [];
  const notProved = [...(Array.isArray(own(solveMeta, 'not_proved')) ? ownItems(own(solveMeta, 'not_proved')) : []), ...(Array.isArray(own(breakIt, 'not_proved')) ? ownItems(own(breakIt, 'not_proved')) : [])].filter(Boolean);
  const title = redactOutbound(`${prefix} #${issue.number}: ${own(issue, 'title') || `issue ${issue.number}`}`).slice(0, 120), body = redactOutbound([summary || 'Autopilot vNext automated change.', '', `- **Diff:** ${diffLine}`, `- **Verification:** ${verifyLine}`, `- **Break-It:** ${own(breakIt, 'verdict') || 'PASS'}${brkMat ? ` (${brkMat} probe(s))` : ''}`, `- **Blind Review:** ${revLine}`, ...(choices.length ? [`- **Design choices:** ${choices.join('; ')}`] : []), ...(notProved.length ? [`- **Not proved:** ${notProved.join('; ')}`] : []), '', ...[issue.number, ...bundledChildren].map(n => `Closes #${n}`)].join('\n'));
  if (typeof deps.openOrUpdatePr === 'function') return deps.openOrUpdatePr({ owner: repo.owner, repo: repo.repo, branchName, baseBranch, title, body, issueNumber: issue.number, bundledChildren });
  readGit(worktreePath, ['push', '-u', 'origin', `HEAD:${branchName}`], env, deps);
  const existing = await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/pulls?state=open&head=${encodeURIComponent(`${repo.owner}:${branchName}`)}`);
  if (Array.isArray(existing) && isPlainObj(existing[0]) && posInt(own(existing[0], 'number'))) { const pr = await gh.rest('PATCH', `repos/${repo.owner}/${repo.repo}/pulls/${own(existing[0], 'number')}`, { body }); return { number: own(existing[0], 'number'), url: own(pr, 'html_url') ?? own(existing[0], 'html_url') ?? '' }; }
  const created = await gh.rest('POST', `repos/${repo.owner}/${repo.repo}/pulls`, { title, head: branchName, base: baseBranch, body }); return { number: own(created, 'number'), url: own(created, 'html_url') ?? '' };
}
async function shepherdOpenPr({ gh, repo, cfg, builderName, effectiveMode, dryRun, cwd, env, stateRoot, deps, log, hasLbl, asJson }) {
  const rawPulls = await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/pulls?state=open&per_page=50`); if (!Array.isArray(rawPulls)) return null;
  const prs = ownItems(rawPulls).filter(p => isPlainObj(p) && posInt(own(p, 'number')) && String(own(p, 'state') ?? 'open').toLowerCase() === 'open' && own(p, 'draft') !== true && own(p, 'merged') !== true && own(p, 'merged_at') == null && typeof own(own(own(p, 'head'), 'repo'), 'full_name') === 'string' && own(own(own(p, 'head'), 'repo'), 'full_name').toLowerCase() === repo.fullName.toLowerCase() && own(own(p, 'base'), 'ref') === cfg.base && nonEmpty(own(own(p, 'head'), 'ref')) && SHA40_RE.test(String(own(own(p, 'head'), 'sha') ?? '')) && !hasLbl(p, 'pdd:working')).sort((a, b) => Number(hasLbl(b, cfg.label.toLowerCase())) - Number(hasLbl(a, cfg.label.toLowerCase())));
  for (const pr of prs) {
    const prNum = own(pr, 'number'), prObj = own(pr, 'mergeable') === undefined && own(pr, 'mergeable_state') === undefined ? await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/pulls/${prNum}`).then(d => (isPlainObj(d) ? { ...pr, ...d } : pr), () => pr) : pr;
    const headRef = own(own(prObj, 'head'), 'ref') ?? own(own(pr, 'head'), 'ref'), prSha = own(own(prObj, 'head'), 'sha') ?? own(own(pr, 'head'), 'sha'), mState = String(own(prObj, 'mergeable_state') ?? '').toLowerCase();
    const gql = unwrapEnvelope(await gh.ghGraphql({ query: PR_THREADS_QUERY, variables: { owner: repo.owner, repo: repo.repo, number: prNum } })), errs = own(gql, 'errors'), rt = own(own(own(own(gql, 'data'), 'repository'), 'pullRequest'), 'reviewThreads'), tNodes = own(rt, 'nodes'), hasNext = own(own(rt, 'pageInfo'), 'hasNextPage');
    if (!isPlainObj(gql) || (errs !== undefined && (!Array.isArray(errs) || errs.length > 0)) || !isPlainObj(rt) || !Array.isArray(tNodes) || hasNext !== false || ownItems(tNodes).some(t => !isPlainObj(t))) return makeReply(1, `Failed inspecting PR #${prNum} review threads.`, { ok: false, subcommand: 'tick', stage: 'land', prNumber: prNum, error: hasNext === true ? 'review-threads-truncated' : 'invalid_pr_threads' }, asJson);
    const unresolved = ownItems(tNodes).filter(t => own(t, 'isResolved') !== true); if (unresolved.some(t => own(own(own(t, 'comments'), 'pageInfo'), 'hasNextPage') === true)) return makeReply(1, `PR #${prNum} review thread comments truncated.`, { ok: false, subcommand: 'tick', stage: 'land', prNumber: prNum, error: 'review-thread-comments-truncated' }, asJson);
    const crRaw = await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/commits/${encodeURIComponent(prSha)}/check-runs?per_page=100`), crList = isPlainObj(crRaw) && Array.isArray(own(crRaw, 'check_runs')) ? ownItems(own(crRaw, 'check_runs')) : (Array.isArray(crRaw) ? ownItems(crRaw) : []), failedChecks = crList.filter(c => isPlainObj(c) && LAND_FAIL_CONC.has(String(own(c, 'conclusion') ?? '').toLowerCase()));
    const cleanPr = own(prObj, 'mergeable') !== false && mState !== 'dirty' && mState !== 'blocked' && failedChecks.length === 0; if (cleanPr && unresolved.length === 0) continue;
    const filtIss = await fetchTrustedIssueComments(gh, repo.owner, repo.repo, prNum, cfg.trusted_users); if (shouldSkipHandledIssue(filtIss.trustedComments)) continue;
    const rawRev = await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/pulls/${prNum}/comments?per_page=100`), filtRev = await filterTrustedComments({ owner: repo.owner, repo: repo.repo, comments: Array.isArray(rawRev) ? rawRev : [], trustedUsers: cfg.trusted_users, ghApi: gh.ghApi }), trustedThreads = [];
    let stripped = filtIss.strippedCount + filtRev.strippedCount; for (const th of unresolved) { const tf = await filterTrustedComments({ owner: repo.owner, repo: repo.repo, comments: Array.isArray(own(own(th, 'comments'), 'nodes')) ? own(own(th, 'comments'), 'nodes') : [], trustedUsers: cfg.trusted_users, ghApi: gh.ghApi }); stripped += tf.strippedCount; if (tf.trustedComments.length > 0) trustedThreads.push({ id: own(th, 'id') ?? null, comments: fmtComments(tf.trustedComments) }); }
    if (cleanPr && trustedThreads.length === 0) continue; if (dryRun) return makeReply(0, `Dry-run LAND PR #${prNum} (0 GitHub mutations).`, { ok: true, subcommand: 'tick', dryRun: true, mode: effectiveMode, status: 'land-dry-run', prNumber: prNum, headSha: prSha, strippedUntrustedComments: stripped }, asJson);
    const coordinatorId = deps.coordinatorId ?? randomUUID(), machine = deps.machine ?? defaultMachine(), claim = await claimIssue({ owner: repo.owner, repo: repo.repo, issueNumber: prNum, coordinatorId, machine, trustedUsers: cfg.trusted_users, now: deps.now, ghApi: gh.ghApi });
    if (!claim.claimed) continue;
    try {
      const wt = await (deps.createWorktree ?? createIssueWorktree)({ repoRoot: cwd, baseRef: headRef, issueNumber: prNum, worktreeRoot: deps.worktreeRoot, hooks: cfg.hooks, env, gitExec: deps.gitExec, spawnFn: deps.spawnFn });
      try {
        const landRes = await runStage({ stage: 'land', playbook: 'LAND.md', cwd, worktreePath: wt.worktreePath, baseRef: cfg.base, config: cfg, providerName: builderName, readOnly: false, payload: { repo: repo.fullName, pr: { number: prNum, title: own(prObj, 'title') ?? '', base: cfg.base, head: headRef, head_sha: prSha, mergeable: own(prObj, 'mergeable') ?? null, mergeable_state: mState, trusted_comments: fmtComments(filtIss.trustedComments), trusted_review_comments: fmtComments(filtRev.trustedComments), unresolved_threads: trustedThreads, failed_checks: failedChecks.map(c => ({ name: own(c, 'name') ?? 'check', conclusion: own(c, 'conclusion') ?? '' })) } }, stateRoot, env, deps }), outage = !landRes.ok && landRes.failure?.bucket === 'outage', okJson = landRes.ok && isPlainObj(landRes.json), out = okJson ? own(landRes.json, 'outcome') : null, status = outage ? 'parked' : (!okJson ? 'land-failed' : (out === 'needs-person' ? 'needs-person' : String(out || 'landed'))), question = out === 'needs-person' ? own(landRes.json, 'question') : null;
        await upsertWorkpad(gh, repo.owner, repo.repo, prNum, { mode: effectiveMode, stage: 'land', status, prNumber: prNum, headSha: prSha, checks: outage ? `outage (${landRes.failure.reason})` : (okJson ? `LAND ${status}` : stageDiag('land failed', landRes, 'missing/non-object JSON')), next: status === 'needs-person' ? 'Awaiting human resolution.' : 'PR shepherded (merge gate runs separately).', question }, filtIss.trustedComments); log({ event: 'tick', stage: 'land', prNumber: prNum, headSha: prSha, mode: effectiveMode, status, strippedUntrustedComments: stripped });
        return makeReply(0, `Shepherded PR #${prNum}: ${status}.`, { ok: true, subcommand: 'tick', stage: 'land', prNumber: prNum, headSha: prSha, mode: effectiveMode, status, strippedUntrustedComments: stripped, question, land: okJson ? landRes.json : null, ...(outage ? { outage: landRes.failure } : {}) }, asJson);
      } finally { try { await (deps.removeWorktree ?? removeIssueWorktree)({ repoRoot: cwd, worktreePath: wt.worktreePath, worktreeRoot: deps.worktreeRoot, hooks: cfg.hooks, env, gitExec: deps.gitExec, spawnFn: deps.spawnFn }); } catch {} }
    } finally { await releaseClaim({ owner: repo.owner, repo: repo.repo, issueNumber: prNum, coordinatorId, labelEventId: claim.labelEventId, commentId: claim.commentId, trustedUsers: cfg.trusted_users, now: deps.now, ghApi: gh.ghApi }); }
  }
  return null;
}

async function cmdTick({ flags, cwd, env, stateRoot, deps, asJson }) {
  const reqMode = flagOf(flags, 'mode'), dryRun = flagOf(flags, 'dryRun', 'dry-run') === true, reqProvider = flagOf(flags, 'provider', 'agent');
  if (reqMode !== undefined && !MODES.has(reqMode)) return makeReply(2, 'Use --mode observe or --mode auto.', { ok: false, error: 'invalid_mode' }, asJson);
  const reqIssue = flagOf(flags, 'issue') !== undefined ? parseIntFlag(flagOf(flags, 'issue'), 1, 1e9, '--issue') : null;
  const wf = loadWorkflow({ cwd, baseRef: deps.baseRef, gitExec: deps.gitExec }), repo = resolvePinnedRepo({ cwd, gitExec: deps.gitExec }), cfg = wf.config, builderName = validateProvider(cfg, reqProvider);
  const mb = resolveModeAndBreaker({ reqMode, wf, repoKey: repo.fullName, stateRoot, deps, dryRun });
  if (mb.err) return makeReply(mb.err.code, mb.err.msg, { ok: false, error: mb.err.key }, asJson);
  let { breaker, effectiveMode } = mb;
  const lock = acquireLocalTickLock({ lockPath: join(stateRoot, 'v2-locks', `${shortHash(repo.fullName.toLowerCase())}.tick.lock`), ttlMs: Math.max(cfg.timeout_minutes, 30) * 60_000, now: deps.now, killFn: deps.killFn });
  if (!lock.acquired) return makeReply(0, `Tick skipped: local lock busy for ${repo.fullName}.`, { ok: true, subcommand: 'tick', status: 'skipped', reason: 'local-lock-busy', holder: lock.holder }, asJson);
  try {
    if (deps.healthInput) { const h = checkPostMergeHealth(deps.healthInput); if (h.tripped) { breaker = dryRun ? { ...breaker, active: true, forcedMode: 'observe', reason: h.trigger, evidence: h.evidence } : tripCircuitBreaker({ stateRoot, repoKey: repo.fullName, reason: h.trigger, evidence: h.evidence, now: deps.now, fs: deps.fs }); effectiveMode = 'observe'; } }
    const gh = makeGhClient({ ghApi: deps.ghApi, ghGraphql: deps.ghGraphql, repository: repo.fullName, env, stateRoot }), log = e => appendLedgerEntry({ stateRoot, repoKey: repo.fullName, entry: e, now: deps.now, fs: deps.fs, env });
    const latestCluster = [...readLedger({ stateRoot, repoKey: repo.fullName, limit: 30, fs: deps.fs, env })].reverse().find(e => own(e, 'event') === 'cluster' && Array.isArray(own(e, 'bundles')));
    const bundles = Array.isArray(deps.bundles) ? deps.bundles : (latestCluster ? own(latestCluster, 'bundles') : []), hasLbl = (it, n) => Array.isArray(own(it, 'labels')) && ownItems(own(it, 'labels')).some(l => (typeof l === 'string' ? l : own(l, 'name') ?? '').toLowerCase() === n);
    let openIssues = [], candidates = [];
    if (reqIssue !== null) { const iss = await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/issues/${reqIssue}`); candidates = isOpenIssue(iss) ? [iss] : []; openIssues = candidates.length ? await listOpenIssues(gh, repo.owner, repo.repo).then(xs => (xs.length ? xs : candidates), () => candidates) : candidates; }
    else { openIssues = await listOpenIssues(gh, repo.owner, repo.repo); candidates = openIssues.filter(it => !hasLbl(it, 'pdd:working')).sort((a, b) => Number(hasLbl(b, cfg.label.toLowerCase())) - Number(hasLbl(a, cfg.label.toLowerCase()))); }
    let chosen = null, bundledChildren = [], chosenFilt = null;
    for (const cand of candidates) {
      const num = own(cand, 'number'), bInfo = resolveBundleClaim({ issueNumber: num, bundles, openIssues });
      if (bInfo.skipAsBundledChild) { if (reqIssue !== null) return makeReply(0, `Skipped #${num}: bundled under parent #${bInfo.parentIssue}.`, { ok: true, subcommand: 'tick', status: 'skipped', reason: 'bundled-child', issue: num, parentIssue: bInfo.parentIssue }, asJson); continue; }
      const blk = await fetchBlockedBy({ owner: repo.owner, repo: repo.repo, issueNumber: num, ghGraphql: gh.ghGraphql });
      if (blk.blocked) { if (reqIssue !== null) return makeReply(0, `Skipped #${num}: blocked (${blk.reason}).`, { ok: true, subcommand: 'tick', status: 'skipped', reason: 'blocked-by', issue: num, openBlockers: blk.openBlockers, blockedReason: blk.reason }, asJson); continue; }
      if (reqIssue === null) { const cf = await fetchTrustedIssueComments(gh, repo.owner, repo.repo, num, cfg.trusted_users); if (shouldSkipHandledIssue(cf.trustedComments)) continue; chosenFilt = cf; }
      chosen = cand; bundledChildren = bInfo.bundledChildren; break;
    }
    if (!chosen) { const prReply = reqIssue === null ? await shepherdOpenPr({ gh, repo, cfg, builderName, effectiveMode, dryRun, cwd, env, stateRoot, deps, log, hasLbl, asJson }) : null; if (prReply) return prReply; if (!dryRun) log({ event: 'tick', status: 'idle', mode: effectiveMode }); return makeReply(0, `Idle: no eligible unblocked issue for ${repo.fullName}.`, { ok: true, subcommand: 'tick', status: 'idle', mode: effectiveMode }, asJson); }
    const issueNum = own(chosen, 'number'), filt = chosenFilt ?? await fetchTrustedIssueComments(gh, repo.owner, repo.repo, issueNum, cfg.trusted_users), wpComments = [...filt.trustedComments], bundledChildIssues = [], eligibleChildren = [];
    let strippedUntrustedComments = filt.strippedCount;
    for (const cn of bundledChildren) {
      const fnd = openIssues.find(it => isPlainObj(it) && own(it, 'number') === cn), cIss = fnd && (own(fnd, 'title') !== undefined || own(fnd, 'body') !== undefined) ? fnd : await gh.rest('GET', `repos/${repo.owner}/${repo.repo}/issues/${cn}`).catch(() => fnd ?? null);
      if (!isOpenIssue(cIss) || hasLbl(cIss, 'pdd:working')) continue;
      const cBlk = await fetchBlockedBy({ owner: repo.owner, repo: repo.repo, issueNumber: cn, ghGraphql: gh.ghGraphql }); if (cBlk.blocked && (cBlk.reason !== 'open-blockers' || cBlk.openBlockers.some(b => b.number !== issueNum))) continue;
      const cFilt = await fetchTrustedIssueComments(gh, repo.owner, repo.repo, cn, cfg.trusted_users); if (reqIssue === null && shouldSkipHandledIssue(cFilt.trustedComments)) continue;
      eligibleChildren.push(cn); strippedUntrustedComments += cFilt.strippedCount; bundledChildIssues.push({ number: cn, title: own(cIss, 'title') ?? '', body: own(cIss, 'body') ?? '', trusted_comments: fmtComments(cFilt.trustedComments) });
    }
    bundledChildren = eligibleChildren;
    const issueCtx = { number: issueNum, title: own(chosen, 'title') ?? '', body: own(chosen, 'body') ?? '', bundled_children: bundledChildren, bundled_child_issues: bundledChildIssues, trusted_comments: fmtComments(filt.trustedComments) };
    const rf = listRepoFiles(cwd, env, deps), recentCommits = listRecentCommits(cwd, cfg.base, env, deps), openSummary = openIssues.filter(it => own(it, 'number') !== issueNum).slice(0, 50).map(it => ({ number: own(it, 'number'), title: own(it, 'title') ?? '' }));
    const runRO = (stage, playbook, extra = {}) => runStage({ stage, playbook, cwd, baseRef: cfg.base, config: cfg, providerName: builderName, readOnly: true, payload: { repo: repo.fullName, base_branch: cfg.base, repo_files: rf.files, repo_files_truncated: rf.truncated, recent_commits: recentCommits, open_issues_summary: openSummary, issue: issueCtx, ...extra }, stateRoot, env, deps });
    const runTriage = async beatFn => {
      const clsRes = await runRO('classify', 'ISSUE-CLASSIFIER.md');
      if (!clsRes.ok && clsRes.failure?.bucket === 'outage') return { outageStage: 'classify', failure: clsRes.failure };
      if (!clsRes.ok || !isPlainObj(clsRes.json) || !CLASSIFIER_CLASSES.has(own(clsRes.json, 'class')) || !CLASSIFIER_MODES.has(own(clsRes.json, 'mode'))) return { err: stageDiag('Invalid ISSUE-CLASSIFIER result', clsRes, !isPlainObj(clsRes.json) ? 'missing/non-object JSON' : `invalid class=${String(own(clsRes.json, 'class'))}/mode=${String(own(clsRes.json, 'mode'))}`), stage: 'classify' };
      let cls = own(clsRes.json, 'class'), specMarkdown = '', stopQuestion = own(clsRes.json, 'question') ?? null, beef = null;
      if (cls === 'needs-beef') {
        if (beatFn) await beatFn();
        const bRes = await runRO('beef', 'ISSUE-BEEFER.md', { classification: clsRes.json });
        if (!bRes.ok && bRes.failure?.bucket === 'outage') return { outageStage: 'beef', failure: bRes.failure };
        const bOut = isPlainObj(bRes.json) ? own(bRes.json, 'outcome') : null; if (!bRes.ok || (bOut !== 'ready' && bOut !== 'needs-person')) return { err: stageDiag('Invalid ISSUE-BEEFER result', bRes, !isPlainObj(bRes.json) ? 'missing/non-object JSON' : `invalid outcome=${String(bOut)}`), stage: 'beef' };
        beef = bRes.json; if (bOut === 'needs-person') { cls = 'needs-person'; stopQuestion = own(bRes.json, 'question'); } else { cls = 'ready'; specMarkdown = String(own(bRes.json, 'spec_markdown') ?? ''); }
      }
      return { cls, classification: clsRes.json, beef, specMarkdown, stopQuestion };
    };
    if (dryRun) { const t = await runTriage(null); return t.err || t.failure ? makeReply(1, t.err || t.failure.reason, { ok: false, subcommand: 'tick', dryRun: true, issue: issueNum, error: t.err || t.failure.reason }, asJson) : makeReply(0, `Dry-run #${issueNum}: class=${own(t.classification, 'class')} (0 GitHub mutations).`, { ok: true, subcommand: 'tick', dryRun: true, mode: effectiveMode, issue: issueNum, bundledChildren, strippedUntrustedComments, classification: t.classification, beef: t.beef }, asJson); }
    const coordinatorId = deps.coordinatorId ?? randomUUID(), machine = deps.machine ?? defaultMachine(), claim = await claimIssue({ owner: repo.owner, repo: repo.repo, issueNumber: issueNum, coordinatorId, machine, trustedUsers: cfg.trusted_users, now: deps.now, ghApi: gh.ghApi });
    if (!claim.claimed) return makeReply(0, `Skipped #${issueNum}: claim not acquired (${claim.reason}).`, { ok: true, subcommand: 'tick', status: 'skipped', reason: 'claim-not-acquired', claimReason: claim.reason, issue: issueNum }, asJson);
    try {
      let claimRecord = claim.claimRecord, specMd = '', beefOut = null;
      const beat = async () => { if (!claim.commentId || !claimRecord) return; const hb = await heartbeatClaim({ owner: repo.owner, repo: repo.repo, commentId: claim.commentId, claimRecord, trustedUsers: cfg.trusted_users, now: deps.now, ghApi: gh.ghApi }); if (!hb?.updated) fail(hb?.reason || 'claim-lost', 'claim_lost'); claimRecord = hb.claimRecord ?? claimRecord; };
      const stopWith = async (msg, wp, lg, j) => { await upsertWorkpad(gh, repo.owner, repo.repo, issueNum, { mode: effectiveMode, bundledChildren, ...(specMd ? { specMarkdown: specMd } : {}), ...wp }, wpComments); log({ event: 'tick', issue: issueNum, mode: effectiveMode, ...lg }); return makeReply(0, msg, { ok: true, subcommand: 'tick', issue: issueNum, mode: effectiveMode, ...(beefOut ? { beef: beefOut } : {}), ...j }, asJson); };
      const park = (stage, failure, repairRoundsUsed = 0) => stopWith(`Parked #${issueNum} at ${stage} due to external outage (${failure.reason}).`, { stage, status: 'parked', checks: `outage (${failure.reason})`, next: 'Retry on next tick after external outage clears.' }, { status: 'parked', stage, outage: failure, repairRoundsUsed }, { status: 'parked', stage, outage: failure, repairRoundsUsed });
      const t = await runTriage(beat);
      if (t.failure) return park(t.outageStage, t.failure);
      if (t.err) return makeReply(1, t.err, { ok: false, subcommand: 'tick', stage: t.stage, issue: issueNum, error: t.err }, asJson);
      specMd = t.specMarkdown; beefOut = t.beef;
      if (t.cls !== 'ready') return stopWith(`Issue #${issueNum} triaged as ${t.cls}.`, { stage: 'triage', status: t.cls, checks: 'n/a', next: t.cls === 'needs-person' ? 'Awaiting human answer.' : `Stopped (${t.cls}).`, question: t.stopQuestion }, { status: t.cls, strippedUntrustedComments }, { status: t.cls, strippedUntrustedComments, classification: t.classification, question: t.stopQuestion });
      if (specMd) await upsertWorkpad(gh, repo.owner, repo.repo, issueNum, { mode: effectiveMode, bundledChildren, stage: 'beef', status: 'ready', checks: 'triage + beefer PASS', next: 'Starting SOLVE.', specMarkdown: specMd }, wpComments);
      await beat(); const wt = await (deps.createWorktree ?? createIssueWorktree)({ repoRoot: cwd, baseRef: cfg.base, issueNumber: issueNum, worktreeRoot: deps.worktreeRoot, hooks: cfg.hooks, env, gitExec: deps.gitExec, spawnFn: deps.spawnFn });
      try {
        const readHead = () => (typeof deps.getHeadSha === 'function' ? deps.getHeadSha(wt.worktreePath) : readGit(wt.worktreePath, ['rev-parse', '--verify', 'HEAD'], env, deps)), readDirty = () => (typeof deps.getDirty === 'function' ? deps.getDirty(wt.worktreePath) : (typeof deps.getHeadSha === 'function' ? '' : readGit(wt.worktreePath, ['status', '--porcelain'], env, deps)));
        const readChanged = () => { if (typeof deps.getChangedFiles === 'function') return deps.getChangedFiles(wt.worktreePath, cfg.base); const out = readGit(wt.worktreePath, ['diff', '--no-renames', '--name-only', '-z', `origin/${cfg.base}...HEAD`], env, deps, false); return (out.includes('\0') ? out.split('\0') : out.split(/\r?\n/)).filter(Boolean); }, runVerify = sha => (deps.runVerifyGate ?? runVerifyGate)({ worktreePath: wt.worktreePath, baseRef: cfg.base, expectedHeadSha: sha, config: cfg, pddBinPath: deps.pddBinPath, reviewBeforeExecApproved: flagOf(flags, 'reviewBeforeExecApproved') === true, execFn: deps.execFn, env, now: deps.now });
        const runWt = (stage, playbook, providerName, readOnly, payload) => runStage({ stage, playbook, cwd, worktreePath: wt.worktreePath, baseRef: cfg.base, config: cfg, providerName, readOnly, payload, stateRoot, env, deps });
        const holdVerify = (v, sha, why = 'for script edits') => stopWith(`Held #${issueNum}: review-before-exec required ${why}.`, { stage: 'verify-hold', status: 'review-before-exec-hold', protectedHold: v.untrustedScriptEdits, headSha: sha, checks: 'review-before-exec required', next: 'Human must review build/test script edits before execution.' }, { status: 'review-before-exec-hold', headSha: sha, untrustedScriptEdits: v.untrustedScriptEdits }, { status: 'review-before-exec-hold', headSha: sha, verifyReceipt: v });
        const verifyAndReview = async sha => {
          const files = await readChanged(); await beat(); const verify = await runVerify(sha);
          if (verify.reviewBeforeExecRequired) return { ok: false, hold: verify, changedFiles: files };
          if (!verify.passed) return { ok: false, changedFiles: files, verify, feedback: { stage: 'verify', checks: verify.checks } };
          await beat(); const brkRes = await runWt('break-it', 'BREAK-IT.md', builderName, false, { repo: repo.fullName, base_branch: cfg.base, protected_paths: cfg.protected_paths, recent_commits: recentCommits, issue: issueCtx, head_sha: sha, changed_files: files, verify_receipt: verify });
          if (!brkRes.ok && brkRes.failure?.bucket === 'outage') return { ok: false, outage: { stage: 'break-it', failure: brkRes.failure }, changedFiles: files };
          const brkHead = String(await readHead()), brkDirty = String(await readDirty()).length > 0;
          if (!brkRes.ok || own(brkRes.json, 'verdict') !== 'PASS' || brkHead.toLowerCase() !== sha.toLowerCase() || brkDirty) return { ok: false, changedFiles: files, verify, breakIt: brkRes.json, feedback: { stage: 'break-it', findings: own(brkRes.json, 'findings') ?? [], ...(brkDirty ? { error: 'dirty_worktree' } : brkHead.toLowerCase() !== sha.toLowerCase() ? { error: 'head_sha_changed' } : (!brkRes.ok || !isPlainObj(brkRes.json) ? { error: stageDiag('break_it_failed', brkRes, 'missing/non-object JSON') } : {})) } };
          const probed = !deps.availableProviders && !deps.runStage && !deps.spawnFn ? probeAvailableProviders(cfg.providers, env, deps.fs ?? nativeFs) : [];
          const famOf = n => String(own(own(cfg.providers, n), 'family') ?? '').trim().toLowerCase(), availProvs = deps.availableProviders ?? (probed.length ? (effectiveMode === 'observe' && !String(own(cfg.providers, 'reviewer') ?? '').trim() && probed.includes(builderName) && !probed.some(n => famOf(n) && famOf(n) !== famOf(builderName)) ? [builderName] : probed) : undefined);
          const revSel = selectReviewerProvider({ providersConfig: cfg, builderName, mode: effectiveMode, availableProviders: availProvs });
          let diff = ''; try { const rawDiff = readGit(wt.worktreePath, ['diff', '--no-renames', `origin/${cfg.base}...HEAD`], env, deps, false); diff = rawDiff.length > 120_000 ? `${rawDiff.slice(0, 120_000)}\n...[truncated]` : rawDiff; } catch {}
          await beat(); const revRes = await runWt('review', 'REVIEW.md', revSel.reviewerName, true, { repo: repo.fullName, base_branch: cfg.base, protected_paths: cfg.protected_paths, recent_commits: recentCommits, issue: issueCtx, head_sha: sha, changed_files: files, diff, verify_receipt: verify, break_it_receipt: brkRes.json });
          if (!revRes.ok && revRes.failure?.bucket === 'outage') return { ok: false, outage: { stage: 'review', failure: revRes.failure }, changedFiles: files };
          const mustFix = Array.isArray(own(revRes.json, 'must_fix')) ? own(revRes.json, 'must_fix') : null, adv = own(revRes.json, 'advisory'), advOk = adv === undefined || (Array.isArray(adv) && mustFix !== null && mustFix.length + adv.length <= 7);
          return !revRes.ok || own(revRes.json, 'verdict') !== 'PASS' || !mustFix || mustFix.length > 0 || !advOk ? { ok: false, changedFiles: files, verify, breakIt: brkRes.json, review: revRes.json, feedback: { stage: 'review', must_fix: mustFix ?? [], ...(!revRes.ok || !mustFix || !advOk ? { error: stageDiag('review_failed', revRes, !isPlainObj(revRes.json) ? 'missing/non-object JSON' : (!mustFix ? 'missing must_fix array' : 'findings exceed 7-item cap')) } : {}) } } : { ok: true, changedFiles: files, verify, breakIt: brkRes.json, review: revRes.json, reviewMeta: { verdict: 'PASS', reviewerName: revSel.reviewerName, crossFamily: revSel.crossFamily, advisoryCount: Array.isArray(adv) ? adv.length : 0 }, receipts: { verify, breakIt: { headSha: sha, passed: true }, review: { headSha: sha, passed: true, verdict: 'PASS', must_fix: [], ...(adv !== undefined ? { advisory: adv } : {}), crossFamily: revSel.crossFamily } } };
        };
        let round = 0, priorFindings = null, headSha = null, changedFiles = [], receipts = null, solveSummary = '', solveMeta = null, breakItOut = null, reviewMeta = null, closedChildren = bundledChildren;
        while (round <= cfg.max_repair_rounds) {
          await beat(); const sRes = await runWt('solve', 'SOLVE.md', builderName, false, { repo: repo.fullName, base_branch: cfg.base, protected_paths: cfg.protected_paths, recent_commits: recentCommits, issue: issueCtx, spec_markdown: t.specMarkdown, bundled_children: bundledChildren, repair_round: round, prior_findings: priorFindings });
          if (!sRes.ok && sRes.failure?.bucket === 'outage') return park('solve', sRes.failure, round);
          if (!sRes.ok || !isPlainObj(sRes.json)) { priorFindings = { stage: 'solve', error: stageDiag('solve_failed', sRes, 'missing/non-object JSON') }; round += 1; continue; }
          if (own(sRes.json, 'outcome') === 'needs-person') return stopWith(`Issue #${issueNum} needs human input during SOLVE.`, { stage: 'solve', status: 'needs-person', next: 'Awaiting human answer.', question: own(sRes.json, 'question') }, { status: 'needs-person', stage: 'solve' }, { status: 'needs-person', stage: 'solve', question: own(sRes.json, 'question') });
          const sClosed = own(sRes.json, 'closed_issues'), cNums = Array.isArray(sClosed) ? ownItems(sClosed).map(x => (typeof x === 'string' && /^#?[1-9]\d*$/.test(x.trim()) ? Number(x.trim().replace('#', '')) : x)) : null; closedChildren = cNums ? bundledChildren.filter(n => cNums.includes(n)) : bundledChildren;
          solveSummary = String(own(sRes.json, 'summary') ?? ''); solveMeta = sRes.json; headSha = String(await readHead());
          if (!SHA40_RE.test(headSha) || (wt.baseSha && headSha.toLowerCase() === String(wt.baseSha).toLowerCase())) { priorFindings = { stage: 'solve', error: SHA40_RE.test(headSha) ? 'no_commits_produced' : 'invalid_head_sha' }; round += 1; continue; }
          const vr = await verifyAndReview(headSha);
          if (vr.outage) return park(vr.outage.stage, vr.outage.failure, round); if (vr.hold) return holdVerify(vr.hold, headSha);
          if (!vr.ok) { priorFindings = vr.feedback; round += 1; continue; }
          changedFiles = vr.changedFiles; receipts = vr.receipts; breakItOut = vr.breakIt; reviewMeta = vr.reviewMeta; break;
        }
        if (!receipts) return stopWith(`Repair rounds exhausted for #${issueNum} (${round}).`, { stage: 'repair-exhausted', status: 'failed', headSha, checks: `failed after ${round} round(s)`, next: 'Human inspection needed.' }, { status: 'repair-exhausted', repairRoundsUsed: round, headSha }, { status: 'repair-exhausted', repairRoundsUsed: round, priorFindings });
        if (deps.needsLand === true) {
          await beat(); const landRes = await runWt('land', 'LAND.md', builderName, false, { repo: repo.fullName, issue: issueCtx, head_sha: headSha });
          if (!landRes.ok && landRes.failure?.bucket === 'outage') return park('land', landRes.failure, round);
          if (!landRes.ok || !isPlainObj(landRes.json)) { const ld = stageDiag('land_failed', landRes, 'missing/non-object JSON'); return stopWith(`LAND failed for #${issueNum}: ${ld}.`, { stage: 'land', status: 'failed', headSha, checks: ld, next: 'Human inspection needed.' }, { status: 'land-failed', stage: 'land', headSha, error: ld }, { status: 'land-failed', stage: 'land', headSha, error: ld }); }
          if (own(landRes.json, 'outcome') === 'needs-person') return stopWith(`Issue #${issueNum} needs human input during LAND.`, { stage: 'land', status: 'needs-person', headSha, question: own(landRes.json, 'question'), next: 'Awaiting human resolution.' }, { status: 'needs-person', stage: 'land', headSha }, { status: 'needs-person', stage: 'land', question: own(landRes.json, 'question') });
          const newHead = String(await readHead());
          if (!SHA40_RE.test(newHead) || String(await readDirty()).length > 0) return stopWith(`Invalid HEAD state after LAND for #${issueNum}.`, { stage: 'land', status: 'failed', headSha, checks: 'invalid post-LAND HEAD/tree', next: 'Human inspection needed.' }, { status: 'land-failed', stage: 'land', headSha, error: 'invalid_head_sha' }, { status: 'land-failed', stage: 'land', headSha, error: 'invalid_head_sha' });
          if (newHead.toLowerCase() !== headSha.toLowerCase()) {
            headSha = newHead; const vr = await verifyAndReview(headSha);
            if (vr.outage) return park(vr.outage.stage, vr.outage.failure, round); if (vr.hold) return holdVerify(vr.hold, headSha, 'after LAND');
            if (!vr.ok) return stopWith(`Post-LAND verification failed for #${issueNum} (${vr.feedback?.stage || 'verify'}).`, { stage: 'land-verify', status: 'failed', headSha, checks: `post-LAND ${vr.feedback?.stage || 'verify'} failed`, next: 'Human inspection needed.' }, { status: 'land-verify-failed', headSha, feedback: vr.feedback }, { status: 'land-verify-failed', headSha, feedback: vr.feedback });
            changedFiles = vr.changedFiles; receipts = vr.receipts; breakItOut = vr.breakIt; reviewMeta = vr.reviewMeta;
          }
        }
        await beat(); const pr = await openOrUpdatePr({ gh, repo, branchName: wt.branchName, baseBranch: cfg.base, issue: chosen, mode: own(t.classification, 'mode'), bundledChildren: closedChildren, changedFiles, summary: solveSummary, solveMeta, verifyReceipt: receipts.verify, breakIt: breakItOut, reviewMeta, worktreePath: wt.worktreePath, env, deps });
        const mergeRes = await (deps.executeMergeGate ?? executeMergeGate)({ owner: repo.owner, repo: repo.repo, prNumber: pr.number, expectedHeadSha: headSha, baseBranch: cfg.base, config: { ...cfg, mode: effectiveMode }, receipts, changedFiles, breakerActive: breaker, ghApi: gh.ghApi, ghGraphql: gh.ghGraphql });
        const mergeSha = own(own(mergeRes, 'details'), 'sha') ?? headSha, closedIssues = [issueNum, ...closedChildren];
        return stopWith(`Tick #${issueNum} complete: PR #${pr.number} -> ${mergeRes.action} (${mergeRes.reason}).`, { stage: 'merge-gate', status: mergeRes.action, bundledChildren: closedChildren, protectedHold: mergeRes.matchedProtectedPaths, prUrl: pr.url, prNumber: pr.number, headSha, checks: 'verify + break-it + review PASS', next: mergeRes.executed ? `Executed ${mergeRes.action}` : `Held (${mergeRes.reason})` }, { bundledChildren: closedChildren, prNumber: pr.number, headSha, mergeSha, mergeAction: mergeRes.action, executed: mergeRes.executed, repairRoundsUsed: round, closedIssues }, { status: mergeRes.action, bundledChildren: closedChildren, closedIssues, pr, headSha, mergeSha, mergeGate: mergeRes, repairRoundsUsed: round, strippedUntrustedComments });
      } finally { try { await (deps.removeWorktree ?? removeIssueWorktree)({ repoRoot: cwd, worktreePath: wt.worktreePath, worktreeRoot: deps.worktreeRoot, hooks: cfg.hooks, env, gitExec: deps.gitExec, spawnFn: deps.spawnFn }); } catch {} }
    } catch (err) { if (own(err, 'code') === 'claim_lost') return makeReply(0, `Skipped #${issueNum}: claim lost (${err.message}).`, { ok: true, subcommand: 'tick', status: 'skipped', reason: 'claim-lost', claimReason: err.message, issue: issueNum }, asJson); throw err; }
    finally { await releaseClaim({ owner: repo.owner, repo: repo.repo, issueNumber: issueNum, coordinatorId, labelEventId: claim.labelEventId, commentId: claim.commentId, trustedUsers: cfg.trusted_users, now: deps.now, ghApi: gh.ghApi }); }
  } finally { releaseLocalTickLock(lock); }
}
async function cmdInvestigate({ flags, cwd, env, stateRoot, deps, asJson }) {
  const repo = tryResolveRepo(cwd, deps.gitExec), wf = loadWf(cwd, deps.baseRef, deps.gitExec, !repo), repoKey = repo?.fullName ?? resolve(cwd);
  let breaker = readBreakerState({ stateRoot, repoKey, fs: deps.fs }), health = { tripped: false, trigger: null, evidence: null }, report = null;
  const recentLedger = readLedger({ stateRoot, repoKey, limit: 25, fs: deps.fs, env }), normCommits = cs => (Array.isArray(cs) ? ownItems(cs).map(c => (isPlainObj(c) && isPlainObj(own(c, 'commit')) && own(c, 'message') === undefined ? { ...c, message: own(own(c, 'commit'), 'message') } : c)) : []);
  if (deps.healthInput) health = checkPostMergeHealth(deps.healthInput);
  else if (repo && (deps.ghApi || !deps.skipLiveHealth)) {
    const watched = recentLedger.filter(e => own(e, 'event') === 'tick' && own(e, 'executed') === true && ['enqueue-mq', 'merge-squash', 'merge-commit'].includes(own(e, 'mergeAction'))).map(e => ({ sha: own(e, 'mergeSha') ?? own(e, 'headSha'), prNumber: own(e, 'prNumber'), mergedAt: own(e, 'at'), closedIssues: own(e, 'closedIssues') ?? [] }));
    if (watched.length) {
      const gh = makeGhClient({ ghApi: deps.ghApi, ghGraphql: deps.ghGraphql, repository: repo.fullName, env, stateRoot });
      const [runs, commits, issues] = await Promise.all([gh.rest('GET', `repos/${repo.owner}/${repo.repo}/actions/runs?branch=${encodeURIComponent(wf.config.base)}&per_page=20`).then(r => own(r, 'workflow_runs') ?? []).catch(() => []), gh.rest('GET', `repos/${repo.owner}/${repo.repo}/commits?sha=${encodeURIComponent(wf.config.base)}&per_page=20`).then(normCommits).catch(() => []), gh.rest('GET', `repos/${repo.owner}/${repo.repo}/issues?state=open&per_page=30`).then(is => (Array.isArray(is) ? ownItems(is).filter(it => isPlainObj(it) && !own(it, 'pull_request')) : [])).catch(() => [])]);
      health = checkPostMergeHealth({ baseCiRuns: runs, recentCommits: commits, reopenedIssues: issues, watchedMerges: watched });
    }
  }
  if (health.tripped) breaker = tripCircuitBreaker({ stateRoot, repoKey, reason: health.trigger, evidence: health.evidence, now: deps.now, fs: deps.fs });
  if (deps.runStage || deps.spawnFn || breaker.active || flagOf(flags, 'provider', 'agent')) {
    const res = await runStage({ stage: 'investigate', playbook: 'INVESTIGATE.md', cwd, baseRef: wf.config.base, config: wf.config, providerName: validateProvider(wf.config, flagOf(flags, 'provider', 'agent')), readOnly: true, payload: { repo: repoKey, breaker, health, recent_ledger: recentLedger }, stateRoot, env, deps });
    if (res.ok && isPlainObj(res.json) && INVESTIGATE_KEYS.every(k => own(res.json, k) !== undefined) && INVESTIGATE_LAYERS.has(own(res.json, 'recommended_layer'))) report = { ...res.json, report_markdown: redactOutbound(String(own(res.json, 'report_markdown'))) };
    else if (deps.runStage || deps.spawnFn) { const iv = stageDiag('Invalid INVESTIGATE output', res, !isPlainObj(res.json) ? 'missing/non-object JSON' : 'missing required keys or invalid recommended_layer'); return makeReply(1, iv, { ok: false, subcommand: 'investigate', error: iv, health, breaker }, asJson); }
  }
  appendLedgerEntry({ stateRoot, repoKey, entry: { event: 'investigate', tripped: health.tripped, trigger: health.trigger, breakerActive: breaker.active, recommendedLayer: report?.recommended_layer ?? null }, now: deps.now, fs: deps.fs, env });
  return makeReply(0, `Investigate ${repoKey}: breaker=${breaker.active ? 'active' : 'inactive'}${health.trigger ? ` (${health.trigger})` : ''}.`, { ok: true, subcommand: 'investigate', repo: repo?.fullName ?? null, health, breaker, report }, asJson);
}
export async function runAutopilotV2Command(rawOpts = {}) {
  const { subcommand, args = [], flags = {}, cwd = process.cwd(), env = process.env, deps = {} } = ownOpts(rawOpts), asJson = flagOf(flags, 'json') === true, d = ownOpts(deps), stateRoot = d.stateRoot ?? autopilotStateRoot({ env }); registerEnvSecrets(env);
  try {
    if (subcommand === 'eject') { const name = args[0] ?? flagOf(flags, 'playbook'); if (!nonEmpty(name)) return makeReply(2, 'Usage: pdd autopilot eject <PLAYBOOK> [--force] [--json]', { ok: false, error: 'missing_playbook' }, asJson); const out = ejectPlaybook(name, { cwd, force: flagOf(flags, 'force') === true }); return makeReply(0, `${out.overwritten ? 'Overwrote' : 'Wrote'} ${out.writtenPath}.`, { ok: true, subcommand: 'eject', playbook: name, ...out }, asJson); }
    if (subcommand === 'status') { const repo = tryResolveRepo(cwd, d.gitExec), wf = loadWf(cwd, d.baseRef, d.gitExec, !repo), repoKey = repo?.fullName ?? resolve(cwd), breaker = readBreakerState({ stateRoot, repoKey, fs: d.fs }), runner = readRunner(stateRoot, repoKey, d.fs), recentLedger = readLedger({ stateRoot, repoKey, limit: 10, fs: d.fs, env }), effectiveMode = breaker.active ? 'observe' : wf.config.mode; return makeReply(0, `Autopilot vNext (${repo?.fullName ?? cwd}): mode=${effectiveMode}, runner=${runner?.running ? 'running' : 'stopped'}, breaker=${breaker.active ? 'active' : 'inactive'}, ledger=${recentLedger.length}.`, { ok: true, subcommand: 'status', repo: repo?.fullName ?? null, workflowSource: wf.source, workflowRef: wf.sourceRef, mode: effectiveMode, configuredMode: wf.config.mode, effectiveMode, breaker, runner, recentLedger }, asJson); }
    if (subcommand === 'start') { const reqMode = flagOf(flags, 'mode'); if (reqMode !== undefined && !MODES.has(reqMode)) return makeReply(2, 'Use --mode observe or --mode auto.', { ok: false, error: 'invalid_mode' }, asJson); const wf = loadWorkflow({ cwd, baseRef: d.baseRef, gitExec: d.gitExec }), repo = resolvePinnedRepo({ cwd, gitExec: d.gitExec }), providerName = validateProvider(wf.config, flagOf(flags, 'provider', 'agent')), mb = resolveModeAndBreaker({ reqMode, wf, repoKey: repo.fullName, stateRoot, deps: d, refuseBreakerAuto: true }); if (mb.err) return makeReply(mb.err.code, mb.err.msg, { ok: false, error: mb.err.key }, asJson); const stateFile = saveRunner(stateRoot, repo.fullName, { v: 1, running: true, repo: repo.fullName, mode: mb.effectiveMode, provider: providerName, updatedAt: new Date(resolveNowMs(d.now)).toISOString() }, d.fs); appendLedgerEntry({ stateRoot, repoKey: repo.fullName, entry: { event: 'start', mode: mb.effectiveMode, provider: providerName, once: flagOf(flags, 'once') === true }, now: d.now, fs: d.fs, env }); if (flagOf(flags, 'once') === true) { const tr = await cmdTick({ flags, cwd, env, stateRoot, deps: d, asJson }); return makeReply(tr.exitCode, tr.stdout || tr.stderr, { ok: tr.exitCode === 0, subcommand: 'start', repo: repo.fullName, mode: mb.effectiveMode, stateFile, tick: tr.json }, asJson); } return makeReply(0, `Autopilot vNext started for ${repo.fullName} (mode=${mb.effectiveMode}, provider=${providerName}).`, { ok: true, subcommand: 'start', repo: repo.fullName, mode: mb.effectiveMode, provider: providerName, stateFile }, asJson); }
    if (subcommand === 'stop') { const repo = tryResolveRepo(cwd, d.gitExec), repoKey = repo?.fullName ?? resolve(cwd), stateFile = saveRunner(stateRoot, repoKey, { v: 1, running: false, repo: repo?.fullName ?? null, mode: 'observe', updatedAt: new Date(resolveNowMs(d.now)).toISOString() }, d.fs), breaker = flagOf(flags, 'mode') === 'observe' || flagOf(flags, 'clearBreaker', 'clear-breaker') === true ? clearBreakerState({ stateRoot, repoKey, now: d.now, fs: d.fs }) : readBreakerState({ stateRoot, repoKey, fs: d.fs }); appendLedgerEntry({ stateRoot, repoKey, entry: { event: 'stop', breakerActive: breaker.active }, now: d.now, fs: d.fs, env }); return makeReply(0, `Autopilot vNext stopped for ${repoKey}.`, { ok: true, subcommand: 'stop', repo: repo?.fullName ?? null, running: false, stateFile, breaker }, asJson); }
    const sub = own({ cluster: cmdCluster, tick: cmdTick, investigate: cmdInvestigate }, subcommand); return sub ? await sub({ flags, cwd, env, stateRoot, deps: d, asJson }) : makeReply(2, `Unknown Autopilot vNext subcommand "${String(subcommand ?? '')}".`, { ok: false, error: 'unknown_subcommand' }, asJson);
  } catch (err) {
    const code = err instanceof WorkflowValidationError || own(err, 'code') === 'invalid_flag' || own(err, 'code') === 'invalid_provider' ? 2 : 1, rawErr = own(err, 'stderr'), errTail = typeof rawErr === 'string' || Buffer.isBuffer(rawErr) ? String(rawErr).trim().replace(/\s+/g, ' ').slice(0, 300) : '';
    const baseMsg = err?.message || String(err), msg = errTail && !baseMsg.includes(errTail.slice(0, 80)) ? `${baseMsg} (stderr: ${errTail})` : baseMsg;
    return makeReply(code, msg, { ok: false, subcommand, error: own(err, 'code') ?? 'command_failed', message: msg, ...(errTail ? { stderr: errTail } : {}) }, asJson);
  }
}
