// Prompt: prompts/autopilot-v2/merge-and-protected-gate.prompt.md

import { posix } from 'node:path';
import { sameRepo } from '../../shared/github-repo.mjs';
import { createGhApi, unwrapEnvelope } from './claims-and-trust.mjs';
import { IMMUTABLE_PROTECTED_PATHS } from './workflow-loader.mjs';
import { verifyReceiptMatchesHead } from './verify-gate.mjs';
import { redactOutbound } from './secret-redaction.mjs';

const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}$/, REPO_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$/;
const SHA40_RE = /^[0-9a-f]{40}$/i, DRIVE_RE = /^[A-Za-z]:/, ACTIONS_URL_RE = /\/actions\/runs\/(\d+)(?:\/job\/(\d+))?/, DOT_ESC = String.fromCharCode(1);
const PENDING_ST = new Set(['queued', 'in_progress', 'waiting', 'requested', 'pending']), PASS_CONC = new Set(['success', 'neutral', 'skipped']);
const RETRY_CONC = new Set(['failure', 'timed_out']), NO_RETRY_CONC = new Set(['cancelled', 'action_required', 'startup_failure', 'stale', 'error']);
const VALID_STRAT = new Set(['merge-queue', 'squash', 'merge']);
const PR_META_QUERY = 'query($owner: String!, $repo: String!, $number: Int!, $branch: String!) { repository(owner: $owner, name: $repo) { squashMergeAllowed mergeCommitAllowed mergeQueue(branch: $branch) { id } pullRequest(number: $number) { id mergeQueue { id } reviewThreads(first: 100) { nodes { isResolved } pageInfo { hasNextPage } } } } }';
const ENQUEUE_MUTATION = 'mutation($pullRequestId: ID!, $expectedHeadOid: GitObjectID!) { enqueuePullRequest(input: { pullRequestId: $pullRequestId, expectedHeadOid: $expectedHeadOid }) { mergeQueueEntry { id state position } } }';

const own = (o, k) => (o !== null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const ownAt = (o, ...ks) => { let v = o; for (const k of ks) { if (!isPlainObj(v)) return undefined; v = own(v, k); } return v; };
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const isSha40 = v => typeof v === 'string' && SHA40_RE.test(v), posInt = v => Number.isSafeInteger(v) && v > 0;
const posId = v => (posInt(v) ? String(v) : (typeof v === 'string' && /^[1-9]\d{0,24}$/.test(v) ? v : null));
const nonEmpty = v => typeof v === 'string' && v.trim().length > 0 && !hasCtrl(v);
const validFullRepo = v => { if (typeof v !== 'string') return false; const p = v.split('/'); return p.length === 2 && LOGIN_RE.test(p[0]) && REPO_RE.test(p[1]); };
const isBreakerActive = ba => ba !== false && ba !== undefined && !(isPlainObj(ba) && own(ba, 'active') === false);
const countUnresolved = v => (Number.isSafeInteger(v) && v >= 0 ? v : (Array.isArray(v) ? ownItems(v).filter(n => !isPlainObj(n) || own(n, 'isResolved') !== true).length : null));
const sqFlag = o => (isPlainObj(o) ? (own(o, 'allow_squash_merge') ?? own(o, 'squashMergeAllowed')) : undefined);
const mcFlag = o => (isPlainObj(o) ? (own(o, 'allow_merge_commit') ?? own(o, 'mergeCommitAllowed')) : undefined);
const runReruns = r => {
  const rcs = [own(r, 'rerunCount'), own(r, 'rerun_count')].filter(v => v !== undefined && v !== null), atts = [own(r, 'run_attempt'), own(r, 'runAttempt')].filter(v => v !== undefined && v !== null);
  return rcs.some(v => !Number.isSafeInteger(v) || v < 0) || atts.some(v => !Number.isSafeInteger(v) || v < 1) ? Number.NaN : Math.max(0, ...rcs, ...atts.map(v => v - 1));
};
const escDot = s => s.split('/').map(seg => (seg.startsWith('.') ? `${DOT_ESC}${seg.slice(1)}` : seg)).join('/');
const mergeRerunCounts = (a, b) => { const vs = [a, b].filter(v => v !== undefined); return vs.length === 0 ? undefined : (vs.some(v => !Number.isSafeInteger(v) || v < 0) ? Number.NaN : Math.max(...vs)); };
const defaultGhApi = createGhApi({ purpose: 'merge-gate' });
const callGhRest = async (ghApi, method, path, body, repository) => { const c = String(path ?? '').replace(/^\/+/, ''); return unwrapEnvelope(await (ghApi ?? defaultGhApi)({ method, path: c, endpoint: c, ...(body !== undefined ? { body } : {}), ...(repository ? { repository } : {}) })); };
async function callGhGraphql(ghGraphql, ghApi, query, variables, repository) {
  try {
    const raw = ghGraphql ? await ghGraphql({ query, variables }) : await (ghApi ?? defaultGhApi)({ method: 'POST', path: 'graphql', endpoint: 'graphql', body: { query, variables }, ...(repository ? { repository } : {}) });
    const res = unwrapEnvelope(raw), errs = own(res, 'errors');
    if (!isPlainObj(res)) return { ok: false, reason: 'graphql-malformed-response' };
    return errs !== undefined && (!Array.isArray(errs) || errs.length > 0) ? { ok: false, reason: 'graphql-errors' } : { ok: true, data: own(res, 'data') };
  } catch (err) { return { ok: false, reason: `graphql-error: ${err?.message || String(err)}` }; }
}
async function paginateRest(ghApi, pathBase, maxPages, fullRepo, extract, label) {
  const out = [];
  for (let page = 1; page <= maxPages; page += 1) {
    const sep = pathBase.includes('?') ? '&' : '?', res = await callGhRest(ghApi, 'GET', `${pathBase}${sep}per_page=100&page=${page}`, undefined, fullRepo), list = extract(res);
    if (!Array.isArray(list)) return { ok: false, reason: `invalid-${label}-response` };
    out.push(...ownItems(list));
    if (list.length < 100) return { ok: true, items: out };
    if (page === maxPages) return { ok: false, reason: `${label}-pagination-truncated` };
  }
  return { ok: true, items: out };
}
function balancedGlob(pat) {
  let inBr = false, brStart = -1, braces = 0;
  for (let i = 0; i < pat.length; i += 1) {
    const ch = pat[i];
    if (ch === '\\') { if (i + 1 >= pat.length) return false; i += 1; continue; }
    if (inBr) { if (ch === ']' && i > brStart + 1) inBr = false; continue; }
    if (ch === '[') { inBr = true; brStart = i; } else if (ch === ']') return false;
    else if (ch === '{') { if (pat[i + 1] === '}') return false; braces += 1; } else if (ch === '}') { if (braces === 0) return false; braces -= 1; }
  }
  return !inBr && braces === 0;
}
function normalizePattern(raw) {
  if (typeof raw !== 'string' || !raw || raw.length > 512 || raw !== raw.trim() || hasCtrl(raw) || DRIVE_RE.test(raw)) return null;
  let p = raw.replaceAll('\\', '/').replace(/\/{2,}/g, '/');
  while (p.startsWith('./')) p = p.slice(2);
  p = p.replace(/^\/+/, '');
  if (p.endsWith('/')) p = `${p.replace(/\/+$/, '')}/**`;
  const segs = p.split('/');
  return segs.length === 0 || segs.some(s => !s || s === '.' || s === '..') || !balancedGlob(p) ? null : p;
}
function globMatches(normPath, normPat) {
  const fl = normPath.toLowerCase(), pl = normPat.toLowerCase();
  try { return posix.matchesGlob(fl, pl) || posix.matchesGlob(escDot(fl), escDot(pl)) || (pl.endsWith('/**') && fl === pl.slice(0, -3)); }
  catch { return true; }
}

export function matchProtectedPaths(changedFiles, customProtectedPaths = []) {
  if (!Array.isArray(changedFiles)) return { protected: true, matched: ['<invalid-changed-files>'] };
  if (customProtectedPaths !== undefined && !Array.isArray(customProtectedPaths)) return { protected: true, matched: ['<invalid-protected-paths>'] };
  const patterns = [];
  for (const raw of [...IMMUTABLE_PROTECTED_PATHS, ...ownItems(customProtectedPaths ?? [])]) {
    const norm = normalizePattern(raw);
    if (!norm) return { protected: true, matched: ['<invalid-protected-pattern>'] };
    patterns.push(norm);
  }
  const seen = new Set();
  for (const entry of ownItems(changedFiles)) {
    if (typeof entry !== 'string' || !entry.trim() || entry.length > 2048 || hasCtrl(entry) || entry.includes('"') || DRIVE_RE.test(entry)) { seen.add('<invalid-path>'); continue; }
    let p = entry.replaceAll('\\', '/').replace(/\/{2,}/g, '/');
    while (p.startsWith('./')) p = p.slice(2);
    const rawSegs = p.replace(/^\/+/, '').replace(/\/+$/, '').split('/');
    if (rawSegs.includes('..')) { seen.add(redactOutbound(entry).trim() || '<traversal-path>'); continue; }
    const segs = rawSegs.filter(s => s.length > 0 && s !== '.');
    if (segs.length === 0) { seen.add('<invalid-path>'); continue; }
    const normPath = segs.join('/'), rawPosix = entry.includes('\\') ? entry.replace(/\/{2,}/g, '/').replace(/^(?:\.\/)+/, '').replace(/^\/+|\/+$/g, '').split('/').filter(s => s.length > 0 && s !== '.').join('/') : null;
    if (patterns.some(pat => globMatches(normPath, pat))) seen.add(normPath);
    else if (rawPosix && patterns.some(pat => globMatches(rawPosix, pat))) seen.add(rawPosix);
  }
  const matched = [...seen];
  return { protected: matched.length > 0, matched };
}

function inspectChecks(rawChecks, explicitReruns) {
  let list = rawChecks, reruns = explicitReruns;
  if (isPlainObj(rawChecks)) {
    list = own(rawChecks, 'checks') ?? own(rawChecks, 'items') ?? own(rawChecks, 'check_runs');
    reruns = mergeRerunCounts(reruns, mergeRerunCounts(own(rawChecks, 'flakeRerunsUsed'), own(rawChecks, 'rerunCount')));
  }
  let rerunsUsed = reruns === undefined ? 0 : reruns;
  if (!Number.isSafeInteger(rerunsUsed) || rerunsUsed < 0) return { state: 'blocked', reason: 'invalid-flake-rerun-count', targets: [] };
  if (!Array.isArray(list)) return { state: 'blocked', reason: 'missing-ci-checks', targets: [] };
  if (list.length === 0) return { state: 'blocked', reason: 'no-ci-checks', targets: [] };
  let pending = false, failedCount = 0, allRetryable = true;
  const targets = [], seen = new Set();
  for (const c of ownItems(list)) {
    if (!isPlainObj(c)) return { state: 'blocked', reason: 'invalid-check-entry', targets: [] };
    const cr = runReruns(c);
    if (Number.isNaN(cr)) return { state: 'blocked', reason: 'invalid-flake-rerun-count', targets: [] }; if (cr > rerunsUsed) rerunsUsed = cr;
    const st = own(c, 'status'), conc = own(c, 'conclusion'), state = own(c, 'state'), passed = own(c, 'passed');
    let outcome = null, retryable = own(c, 'retryable') !== false;
    if (st !== undefined || conc !== undefined) {
      const stl = typeof st === 'string' ? st.toLowerCase() : (st === undefined || st === null ? null : 'invalid'), cl = typeof conc === 'string' ? conc.toLowerCase() : null;
      if (stl && PENDING_ST.has(stl)) outcome = 'pending';
      else if ((stl === 'completed' || stl === null) && cl) {
        if (PASS_CONC.has(cl)) outcome = 'pass';
        else if (RETRY_CONC.has(cl)) outcome = 'fail';
        else if (NO_RETRY_CONC.has(cl)) { outcome = 'fail'; retryable = false; }
      }
    } else if (state !== undefined) {
      const sl = typeof state === 'string' ? state.toLowerCase() : null;
      if (sl === 'pending') outcome = 'pending'; else if (sl === 'success') outcome = 'pass';
      else if (sl === 'failure') outcome = 'fail'; else if (sl === 'error') { outcome = 'fail'; retryable = false; }
    } else if (nonEmpty(own(c, 'name')) && typeof passed === 'boolean') outcome = passed ? 'pass' : 'fail';
    if (!outcome) return { state: 'blocked', reason: 'invalid-check-entry', targets: [] };
    if (outcome === 'pending') pending = true;
    else if (outcome === 'fail') {
      failedCount += 1; if (!retryable) allRetryable = false;
      const m = ACTIONS_URL_RE.exec(String(own(c, 'details_url') ?? own(c, 'detailsUrl') ?? own(c, 'html_url') ?? ''));
      const explicitJob = posId(own(c, 'jobId') ?? own(c, 'job_id')) ?? (m?.[2] || null), bareId = posId(own(c, 'id')), jobId = explicitJob ?? bareId;
      const runId = posId(own(c, 'runId') ?? own(c, 'run_id')) ?? (m?.[1] || null);
      const key = jobId ? `job:${jobId}` : (runId ? `run:${runId}` : null);
      if (key && !seen.has(key)) { seen.add(key); targets.push({ jobId, runId, fromBareId: !explicitJob && Boolean(bareId) }); }
    }
  }
  if (pending) return { state: 'blocked', reason: 'ci-checks-pending', targets: [] };
  if (failedCount === 0) return { state: 'pass', reason: 'ci-checks-passed', targets: [] };
  if (rerunsUsed > 0) return { state: 'blocked', reason: 'flake-rerun-exhausted', targets: [] };
  return allRetryable && targets.length > 0 ? { state: 'rerun', reason: 'retry-failed-ci-shard', targets, retryable: true } : { state: 'blocked', reason: 'ci-checks-failed', targets: [], retryable: allRetryable };
}
function validatePull(pull, baseBranch, expectedRepo, normSha) {
  if (!isPlainObj(pull)) return { ok: false, reason: 'invalid-pull', headSha: null };
  const st = own(pull, 'state'), merged = own(pull, 'merged'), mergedAt = own(pull, 'merged_at'), draft = own(pull, 'draft');
  if (typeof st !== 'string' || st.toLowerCase() !== 'open' || merged === true || (mergedAt !== undefined && mergedAt !== null)) return { ok: false, reason: 'pr-not-open', headSha: null };
  if (draft === true || (draft !== undefined && typeof draft !== 'boolean')) return { ok: false, reason: 'pr-is-draft', headSha: null };
  if (!nonEmpty(baseBranch) || /\s/.test(baseBranch) || ownAt(pull, 'base', 'ref') !== baseBranch) return { ok: false, reason: 'base-branch-mismatch', headSha: null };
  const pullRepo = ownAt(pull, 'base', 'repo', 'full_name');
  if (!validFullRepo(expectedRepo) || typeof pullRepo !== 'string' || !sameRepo(pullRepo, expectedRepo)) return { ok: false, reason: 'base-repo-mismatch', headSha: null };
  const pullSha = ownAt(pull, 'head', 'sha');
  if (!isSha40(pullSha) || pullSha.toLowerCase() !== normSha) return { ok: false, reason: 'head-sha-mismatch', headSha: isSha40(pullSha) ? pullSha.toLowerCase() : null };
  const mState = own(pull, 'mergeable_state');
  return own(pull, 'mergeable') === false || (typeof mState === 'string' && mState.toLowerCase() === 'dirty') ? { ok: false, reason: 'pr-merge-conflict', headSha: normSha } : { ok: true, headSha: normSha };
}
function validateReceipts(receipts, normSha, isAuto) {
  if (!isPlainObj(receipts)) return 'missing-receipts';
  const verify = own(receipts, 'verify'), vRes = verifyReceiptMatchesHead(verify, normSha);
  if (!vRes.valid) return vRes.reason;
  if (own(verify, 'passed') !== true || own(verify, 'reviewBeforeExecRequired') === true) return 'verify-receipt-invalid';
  const breakIt = own(receipts, 'breakIt'), bSha = isPlainObj(breakIt) ? own(breakIt, 'headSha') : null;
  if (!isPlainObj(breakIt) || own(breakIt, 'passed') !== true) return 'break-it-not-passed';
  if (!isSha40(bSha) || bSha.toLowerCase() !== normSha) return 'break-it-sha-mismatch';
  const review = own(receipts, 'review'), rSha = isPlainObj(review) ? own(review, 'headSha') : null;
  if (!isPlainObj(review) || own(review, 'passed') !== true || (own(review, 'verdict') !== undefined && own(review, 'verdict') !== 'PASS')) return 'review-not-passed';
  if (!isSha40(rSha) || rSha.toLowerCase() !== normSha) return 'review-sha-mismatch';
  for (const mf of [own(review, 'must_fix'), own(review, 'mustFix')]) {
    if (mf !== undefined && (!Array.isArray(mf) || mf.length > 0)) return 'review-has-must-fix';
  }
  const adv = own(review, 'advisory');
  if (adv !== undefined && (!Array.isArray(adv) || adv.length > 7)) return 'review-exceeds-findings-cap';
  const cfC = own(review, 'crossFamily'), cfS = own(review, 'cross_family');
  if (cfC !== undefined && cfS !== undefined && cfC !== cfS) return 'conflicting-cross-family-flag';
  return isAuto && (cfC !== undefined ? cfC : cfS) !== true ? 'cross-family-review-required' : null;
}

export function evaluateMergeGate(rawOpts = {}) {
  const opts = ownOpts(rawOpts), ret = (action, reason, headSha = null, matchedProtectedPaths = []) => ({ action, reason: redactOutbound(reason), matchedProtectedPaths, headSha });
  if (!isSha40(opts.verifiedHeadSha)) return ret('blocked', 'invalid-verified-head-sha');
  const normSha = opts.verifiedHeadSha.toLowerCase(), pv = validatePull(opts.pull, opts.baseBranch, opts.expectedRepo, normSha);
  if (!pv.ok) return ret('blocked', pv.reason, pv.headSha);
  if (opts.config !== undefined && opts.config !== null && !isPlainObj(opts.config)) return ret('blocked', 'invalid-config', normSha);
  const config = opts.config ?? {}, rawMode = own(config, 'mode'), isAuto = rawMode === 'auto';
  const recErr = validateReceipts(opts.receipts, normSha, isAuto);
  if (recErr) return ret('blocked', recErr, normSha);
  const ut = countUnresolved(opts.unresolvedThreads);
  if (ut === null) return ret('blocked', 'unknown-unresolved-threads', normSha);
  if (ut > 0) return ret('blocked', 'unresolved-review-threads', normSha);
  if (isBreakerActive(opts.breakerActive)) return ret('held-breaker', 'circuit-breaker-active', normSha);
  const customProt = own(config, 'protected_paths'), prot = matchProtectedPaths(opts.changedFiles, customProt === undefined ? [] : customProt);
  if (prot.protected) return ret('held-protected', 'protected-path-human-hold', normSha, prot.matched);
  if (rawMode === undefined || rawMode === 'observe') return ret('held-observe', 'observe-mode-hold', normSha);
  if (!isAuto) return ret('blocked', 'invalid-workflow-mode', normSha);
  const ci = inspectChecks(opts.checks, mergeRerunCounts(opts.flakeRerunsUsed, opts.rerunCount));
  if (ci.state === 'rerun') return ret('rerun-flake', ci.reason, normSha);
  if (ci.state !== 'pass') return ret('blocked', ci.reason, normSha);
  const strategy = own(config, 'merge_strategy') ?? 'merge-queue';
  if (!VALID_STRAT.has(strategy)) return ret('blocked', 'invalid-merge-strategy', normSha);
  const rs = isPlainObj(opts.repoSettings) ? opts.repoSettings : {}, baseRepo = isPlainObj(ownAt(opts.pull, 'base', 'repo')) ? ownAt(opts.pull, 'base', 'repo') : {};
  const mq = opts.mergeQueueEnabled !== undefined ? opts.mergeQueueEnabled === true : (own(rs, 'mergeQueueEnabled') !== undefined ? own(rs, 'mergeQueueEnabled') === true : (own(rs, 'merge_queue_enabled') !== undefined ? own(rs, 'merge_queue_enabled') === true : Boolean(own(rs, 'mergeQueue'))));
  const squashOk = (sqFlag(rs) ?? sqFlag(baseRepo)) !== false, mergeOk = (mcFlag(rs) ?? mcFlag(baseRepo)) !== false;
  if (strategy === 'merge-queue') return mq ? ret('enqueue-mq', 'ready-for-merge-queue', normSha) : (squashOk ? ret('merge-squash', 'merge-queue-disabled-using-squash', normSha) : (mergeOk ? ret('merge-commit', 'merge-queue-disabled-using-merge-commit', normSha) : ret('blocked', 'no-allowed-merge-method', normSha)));
  if (strategy === 'squash') return squashOk ? ret('merge-squash', 'ready-for-squash-merge', normSha) : ret('blocked', 'squash-merge-disallowed', normSha);
  return mergeOk ? ret('merge-commit', 'ready-for-merge-commit', normSha) : (squashOk ? ret('merge-squash', 'merge-commit-disallowed-using-squash', normSha) : ret('blocked', 'no-allowed-merge-method', normSha));
}

export async function executeMergeGate(rawOpts = {}) {
  const opts = ownOpts(rawOpts), { owner, repo, prNumber, expectedHeadSha, baseBranch, ghApi, ghGraphql } = opts;
  const failExec = (reason, headSha = null, matched = []) => ({ action: 'blocked', executed: false, reason: redactOutbound(reason), matchedProtectedPaths: matched, headSha, details: null });
  if (!LOGIN_RE.test(String(owner ?? '')) || !REPO_RE.test(String(repo ?? '')) || !posInt(prNumber) || !isSha40(expectedHeadSha) || !nonEmpty(baseBranch) || /\s/.test(baseBranch)) return failExec('invalid-input');
  const fullRepo = `${owner}/${repo}`, normSha = expectedHeadSha.toLowerCase();
  let pull;
  try { pull = await callGhRest(ghApi, 'GET', `repos/${owner}/${repo}/pulls/${prNumber}`, undefined, fullRepo); } catch (err) { return failExec(`pull-fetch-failed: ${err?.message || String(err)}`); }
  const pv = validatePull(pull, baseBranch, fullRepo, normSha);
  if (!pv.ok) return failExec(pv.reason, pv.headSha);
  let changedFiles = opts.changedFiles, unresolvedThreads = opts.unresolvedThreads, repoSettings = opts.repoSettings, mergeQueueEnabled = opts.mergeQueueEnabled, metaPullId = null;
  if (changedFiles === undefined) {
    try {
      const fRes = await paginateRest(ghApi, `repos/${owner}/${repo}/pulls/${prNumber}/files`, 30, fullRepo, r => r, 'pr-files');
      if (!fRes.ok) return failExec(fRes.reason, normSha);
      changedFiles = fRes.items.flatMap(it => {
        if (!isPlainObj(it)) return [null];
        const prev = own(it, 'previous_filename');
        return prev !== undefined && prev !== null ? [own(it, 'filename'), prev] : [own(it, 'filename')];
      });
    } catch (err) { return failExec(`files-fetch-failed: ${err?.message || String(err)}`, normSha); }
  }
  const fetchPrMeta = async () => {
    const gql = await callGhGraphql(ghGraphql, ghApi, PR_META_QUERY, { owner, repo, number: prNumber, branch: baseBranch }, fullRepo);
    if (!gql.ok) return { ok: false, reason: gql.reason };
    const rNode = ownAt(gql.data, 'repository'), prNode = own(rNode, 'pullRequest'), threads = own(prNode, 'reviewThreads'), nodes = own(threads, 'nodes'), hasNext = ownAt(threads, 'pageInfo', 'hasNextPage');
    if (!isPlainObj(prNode) || !Array.isArray(nodes) || typeof hasNext !== 'boolean' || hasNext) return { ok: false, reason: hasNext === true ? 'review-threads-truncated' : 'invalid-pr-meta' };
    metaPullId = own(prNode, 'id') ?? null;
    const rMq = own(rNode, 'mergeQueue'), prMq = own(prNode, 'mergeQueue'), gSq = own(rNode, 'squashMergeAllowed'), gMc = own(rNode, 'mergeCommitAllowed');
    if (mergeQueueEnabled === undefined && (rMq !== undefined || prMq !== undefined)) mergeQueueEnabled = Boolean(rMq) || Boolean(prMq);
    if (repoSettings === undefined && (gSq !== undefined || gMc !== undefined)) repoSettings = { squashMergeAllowed: gSq, mergeCommitAllowed: gMc };
    return { ok: true, unresolved: countUnresolved(nodes) };
  };
  if (unresolvedThreads === undefined) { const meta = await fetchPrMeta(); if (!meta.ok) return failExec(meta.reason, normSha); unresolvedThreads = meta.unresolved; }
  const config = isPlainObj(opts.config) ? opts.config : {}, customProt = own(config, 'protected_paths');
  const autoReady = own(config, 'mode') === 'auto' && !validateReceipts(opts.receipts, normSha, true) && countUnresolved(unresolvedThreads) === 0 && !isBreakerActive(opts.breakerActive) && !matchProtectedPaths(changedFiles, customProt === undefined ? [] : customProt).protected;
  let checks = opts.checks, flakeRerunsUsed = mergeRerunCounts(opts.flakeRerunsUsed, opts.rerunCount);
  if (checks === undefined && autoReady) {
    try {
      const cRes = await paginateRest(ghApi, `repos/${owner}/${repo}/commits/${normSha}/check-runs`, 10, fullRepo, r => (isPlainObj(r) ? own(r, 'check_runs') : (Array.isArray(r) ? r : null)), 'check-runs');
      if (!cRes.ok) return failExec(cRes.reason, normSha);
      checks = cRes.items;
    } catch (err) { return failExec(`check-runs-fetch-failed: ${err?.message || String(err)}`, normSha); }
    const ci0 = inspectChecks(checks, flakeRerunsUsed);
    if (ci0.reason === 'no-ci-checks' || (ci0.reason === 'ci-checks-failed' && ci0.retryable === true) || ci0.state === 'rerun') {
      try {
        const rRes = await paginateRest(ghApi, `repos/${owner}/${repo}/actions/runs?head_sha=${encodeURIComponent(normSha)}`, 10, fullRepo, r => (isPlainObj(r) ? own(r, 'workflow_runs') : (Array.isArray(r) ? r : null)), 'actions-runs');
        if (!rRes.ok) return failExec(rRes.reason, normSha);
        if (rRes.items.some(r => !isPlainObj(r))) return failExec('invalid-actions-runs-response', normSha);
        const runs = rRes.items.filter(r => isSha40(own(r, 'head_sha') ?? own(r, 'headSha')) && String(own(r, 'head_sha') ?? own(r, 'headSha')).toLowerCase() === normSha);
        const runCls = r => {
          const st = own(r, 'status'), stl = typeof st === 'string' ? st.toLowerCase() : (st === undefined || st === null ? null : 'invalid');
          const c = own(r, 'conclusion'), cl = typeof c === 'string' ? c.toLowerCase() : null, done = stl === 'completed' || stl === null;
          return { pass: done && Boolean(cl) && PASS_CONC.has(cl), retryFail: done && Boolean(cl) && RETRY_CONC.has(cl) && own(r, 'retryable') !== false };
        };
        const mapRun = r => ({ name: own(r, 'name') ?? 'workflow', status: own(r, 'status'), conclusion: own(r, 'conclusion'), ...(own(r, 'retryable') !== undefined ? { retryable: own(r, 'retryable') } : {}), runId: own(r, 'id') });
        if (runs.length > 0 && (flakeRerunsUsed === undefined || (Number.isSafeInteger(flakeRerunsUsed) && flakeRerunsUsed >= 0))) flakeRerunsUsed = Math.max(flakeRerunsUsed ?? 0, ...runs.map(runReruns));
        if (checks.length === 0) checks = runs.map(mapRun);
        else if (ci0.reason === 'ci-checks-failed' && ci0.retryable === true) checks = [...checks, ...runs.filter(r => !runCls(r).pass).map(mapRun)];
        else if (ci0.state === 'rerun' && ci0.targets.some(t => t.fromBareId) && runs.some(r => runCls(r).retryFail)) {
          const stripBare = c => (!isPlainObj(c) || posId(own(c, 'jobId') ?? own(c, 'job_id')) || ACTIONS_URL_RE.exec(String(own(c, 'details_url') ?? own(c, 'detailsUrl') ?? own(c, 'html_url') ?? ''))?.[2] ? c : (({ id: _id, ...rest }) => rest)(c));
          checks = [...checks.map(stripBare), ...runs.filter(r => !runCls(r).pass).map(mapRun)];
        } else checks = [...checks, ...runs.filter(r => { const rc = runCls(r); return !rc.pass && !rc.retryFail; }).map(mapRun)];
      } catch (err) { return failExec(`actions-runs-fetch-failed: ${err?.message || String(err)}`, normSha); }
    }
  }
  const curSq = sqFlag(repoSettings) ?? sqFlag(ownAt(pull, 'base', 'repo')), curMc = mcFlag(repoSettings) ?? mcFlag(ownAt(pull, 'base', 'repo'));
  if (autoReady && inspectChecks(checks, flakeRerunsUsed).state === 'pass' && (curSq === undefined || curMc === undefined)) {
    try {
      const ro = await callGhRest(ghApi, 'GET', `repos/${owner}/${repo}`, undefined, fullRepo);
      if (!isPlainObj(ro)) return failExec('invalid-repo-settings', normSha);
      const nextSq = curSq ?? sqFlag(ro), nextMc = curMc ?? mcFlag(ro);
      if (typeof nextSq !== 'boolean' || typeof nextMc !== 'boolean') return failExec('invalid-repo-settings', normSha);
      repoSettings = { ...(isPlainObj(repoSettings) ? repoSettings : {}), squashMergeAllowed: nextSq, mergeCommitAllowed: nextMc };
      if (mergeQueueEnabled === undefined && own(repoSettings, 'mergeQueueEnabled') === undefined && own(repoSettings, 'merge_queue_enabled') === undefined && own(repoSettings, 'mergeQueue') === undefined && own(ro, 'merge_queue_enabled') !== undefined) mergeQueueEnabled = own(ro, 'merge_queue_enabled') === true;
    } catch (err) { return failExec(`repo-settings-fetch-failed: ${err?.message || String(err)}`, normSha); }
  }
  const decision = evaluateMergeGate({ pull, baseBranch, expectedRepo: fullRepo, verifiedHeadSha: normSha, changedFiles, config: opts.config, receipts: opts.receipts, checks, unresolvedThreads, breakerActive: opts.breakerActive, flakeRerunsUsed, mergeQueueEnabled, repoSettings });
  if (decision.action === 'held-observe' || decision.action === 'held-protected' || decision.action === 'held-breaker' || decision.action === 'blocked') return { ...decision, executed: false, details: null };
  if (decision.action === 'rerun-flake') {
    const { targets } = inspectChecks(checks, flakeRerunsUsed), runWide = new Set(targets.filter(t => !t.jobId && t.runId).map(t => t.runId)), invoked = [];
    try {
      for (const t of targets) {
        if (t.jobId && t.runId && runWide.has(t.runId)) continue;
        const endpoint = t.jobId ? `repos/${owner}/${repo}/actions/jobs/${t.jobId}/rerun` : `repos/${owner}/${repo}/actions/runs/${t.runId}/rerun-failed-jobs`;
        await callGhRest(ghApi, 'POST', endpoint, undefined, fullRepo); invoked.push({ jobId: t.jobId, runId: t.runId, endpoint });
      }
      return { ...decision, executed: true, details: { targets: invoked } };
    } catch (err) { return failExec(`flake-rerun-failed: ${err?.message || String(err)}`, decision.headSha, decision.matchedProtectedPaths); }
  }
  if (decision.action === 'enqueue-mq') {
    let pullRequestId = nonEmpty(own(pull, 'node_id')) ? own(pull, 'node_id') : metaPullId;
    if (!nonEmpty(pullRequestId)) { const meta = await fetchPrMeta(); if (meta.ok) pullRequestId = metaPullId; }
    if (!nonEmpty(pullRequestId)) return failExec('missing-pull-request-id', decision.headSha, decision.matchedProtectedPaths);
    const gql = await callGhGraphql(ghGraphql, ghApi, ENQUEUE_MUTATION, { pullRequestId, expectedHeadOid: normSha }, fullRepo), entry = gql.ok ? ownAt(gql.data, 'enqueuePullRequest', 'mergeQueueEntry') : null;
    if (!gql.ok || !isPlainObj(entry) || !nonEmpty(own(entry, 'id'))) return failExec(gql.ok ? 'enqueue-mq-invalid-response' : gql.reason, decision.headSha, decision.matchedProtectedPaths);
    return { ...decision, executed: true, details: { mergeQueueEntry: entry } };
  }
  const mergeMethod = decision.action === 'merge-squash' ? 'squash' : 'merge';
  try {
    const res = await callGhRest(ghApi, 'PUT', `repos/${owner}/${repo}/pulls/${prNumber}/merge`, { sha: normSha, merge_method: mergeMethod }, fullRepo);
    if (!isPlainObj(res) || own(res, 'merged') !== true) return failExec(`merge-rejected: ${own(res, 'message') ?? 'not merged'}`, decision.headSha, decision.matchedProtectedPaths);
    return { ...decision, executed: true, details: { merged: true, sha: own(res, 'sha') ?? normSha, mergeMethod } };
  } catch (err) { return failExec(`merge-failed: ${err?.message || String(err)}`, decision.headSha, decision.matchedProtectedPaths); }
}
