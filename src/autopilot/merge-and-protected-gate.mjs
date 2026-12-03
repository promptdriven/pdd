// Prompt: prompts/autopilot/merge-and-protected-gate.prompt.md

import { posix } from 'node:path';
import { sameRepo } from '../shared/github-repo.mjs';
import { createGhApi, unwrapEnvelope } from './claims-and-trust.mjs';
import { redactOutbound } from './secret-redaction.mjs';
import { verifyReceiptMatchesHead } from './verify-gate.mjs';
import { IMMUTABLE_PROTECTED_PATHS } from './workflow-loader.mjs';

const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}$/, REPO_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$/;
const SHA40_RE = /^[0-9a-f]{40}$/i, DRIVE_RE = /^[A-Za-z]:/, DOT_ESC = String.fromCharCode(1);
const PENDING_ST = new Set(['queued', 'in_progress', 'waiting', 'requested', 'pending']), PASS_CONC = new Set(['success', 'neutral', 'skipped']);
const RETRY_CONC = new Set(['failure', 'timed_out']), VALID_STRAT = new Set(['merge-queue', 'squash', 'merge']);
const UI_FILE_RE = /\.(?:ui\.svg|svg|css|scss|less|html|jsx|tsx|vue|svelte)$/i;
const PR_META_QUERY = 'query($owner: String!, $repo: String!, $number: Int!, $branch: String!) { repository(owner: $owner, name: $repo) { squashMergeAllowed mergeCommitAllowed mergeQueue(branch: $branch) { id } pullRequest(number: $number) { id mergeQueue { id } reviewThreads(first: 100) { nodes { isResolved } pageInfo { hasNextPage } } } } }';
const ENQUEUE_MUTATION = 'mutation($pullRequestId: ID!, $expectedHeadOid: GitObjectID!) { enqueuePullRequest(input: { pullRequestId: $pullRequestId, expectedHeadOid: $expectedHeadOid }) { mergeQueueEntry { id state position } } }';

const own = (o, k) => (o !== null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const ownAt = (o, ...ks) => { let v = o; for (const k of ks) { if (!isPlainObj(v)) return undefined; v = own(v, k); } return v; };
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const isSha40 = v => typeof v === 'string' && SHA40_RE.test(v), posInt = v => Number.isSafeInteger(v) && v > 0;
const nonEmpty = v => typeof v === 'string' && v.trim().length > 0 && !hasCtrl(v);
const escDot = s => s.split('/').map(seg => (seg.startsWith('.') ? `${DOT_ESC}${seg.slice(1)}` : seg)).join('/');
const defaultGhApi = createGhApi({ purpose: 'merge-gate' });
const callGhRest = async (ghApi, method, path, body, repository) => unwrapEnvelope(await (ghApi ?? defaultGhApi)({ method, path: String(path).replace(/^\/+/, ''), endpoint: String(path).replace(/^\/+/, ''), ...(body !== undefined ? { body } : {}), ...(repository ? { repository } : {}) }));

async function callGhGraphql(ghGraphql, ghApi, query, variables, repository) {
  try {
    const res = unwrapEnvelope(await (ghGraphql ? ghGraphql({ query, variables }) : (ghApi ?? defaultGhApi)({ method: 'POST', path: 'graphql', body: { query, variables }, ...(repository ? { repository } : {}) })));
    const errs = own(res, 'errors');
    if (!isPlainObj(res)) return { ok: false, reason: 'graphql-malformed-response' };
    return errs !== undefined && (!Array.isArray(errs) || errs.length > 0) ? { ok: false, reason: 'graphql-errors' } : { ok: true, data: own(res, 'data') };
  } catch (err) { return { ok: false, reason: `graphql-error: ${err?.message || String(err)}` }; }
}

function normPat(raw) {
  if (typeof raw !== 'string' || !raw || raw.length > 512 || raw !== raw.trim() || hasCtrl(raw) || DRIVE_RE.test(raw)) return null;
  let p = raw.replaceAll('\\', '/').replace(/\/{2,}/g, '/').replace(/^(?:\.\/)+/, '').replace(/^\/+/, '');
  if (p.endsWith('/')) p = `${p.replace(/\/+$/, '')}/**`;
  const segs = p.split('/');
  return segs.length === 0 || segs.some(s => !s || s === '.' || s === '..') ? null : p;
}

function globMatches(normPath, normPatStr) {
  const fl = normPath.toLowerCase(), pl = normPatStr.toLowerCase();
  try { return posix.matchesGlob(fl, pl) || posix.matchesGlob(escDot(fl), escDot(pl)) || (pl.endsWith('/**') && fl === pl.slice(0, -3)); }
  catch { return true; }
}

export function matchProtectedPaths(changedFiles, customProtectedPaths = []) {
  if (!Array.isArray(changedFiles)) return { protected: true, matched: ['<invalid-changed-files>'] };
  if (customProtectedPaths !== undefined && !Array.isArray(customProtectedPaths)) return { protected: true, matched: ['<invalid-protected-paths>'] };
  const patterns = [];
  for (const raw of [...IMMUTABLE_PROTECTED_PATHS, ...ownItems(customProtectedPaths ?? [])]) {
    const norm = normPat(raw);
    if (!norm) return { protected: true, matched: ['<invalid-protected-pattern>'] };
    patterns.push(norm);
  }
  const seen = new Set();
  for (const entry of ownItems(changedFiles)) {
    if (typeof entry !== 'string' || !entry.trim() || entry.length > 2048 || hasCtrl(entry) || entry.includes('"') || DRIVE_RE.test(entry)) { seen.add('<invalid-path>'); continue; }
    const rawSegs = entry.replaceAll('\\', '/').replace(/\/{2,}/g, '/').replace(/^(?:\.\/)+/, '').replace(/^\/+|\/+$/g, '').split('/');
    if (rawSegs.includes('..')) { seen.add(redactOutbound(entry).trim() || '<traversal-path>'); continue; }
    const normPath = rawSegs.filter(s => s.length > 0 && s !== '.').join('/');
    if (!normPath) { seen.add('<invalid-path>'); continue; }
    if (patterns.some(pat => globMatches(normPath, pat))) seen.add(normPath);
  }
  const matched = [...seen];
  return { protected: matched.length > 0, matched };
}

function inspectChecks(rawChecks, rerunsUsed = 0) {
  const list = isPlainObj(rawChecks) ? (own(rawChecks, 'checks') ?? own(rawChecks, 'check_runs')) : rawChecks;
  if (!Array.isArray(list) || list.length === 0) return { state: 'blocked', reason: !Array.isArray(list) ? 'missing-ci-checks' : 'no-ci-checks', targets: [] };
  let pending = false, failed = 0, allRetryable = true;
  const targets = [];
  for (const c of ownItems(list)) {
    if (!isPlainObj(c)) return { state: 'blocked', reason: 'invalid-check-entry', targets: [] };
    const st = String(own(c, 'status') ?? '').toLowerCase(), conc = String(own(c, 'conclusion') ?? own(c, 'state') ?? '').toLowerCase();
    if (PENDING_ST.has(st) || conc === 'pending') { pending = true; continue; }
    if (PASS_CONC.has(conc) || conc === 'success' || own(c, 'passed') === true) continue;
    failed += 1;
    const retryable = own(c, 'retryable') !== false && (RETRY_CONC.has(conc) || conc === 'failure');
    if (!retryable) allRetryable = false;
    const jobId = own(c, 'jobId') ?? own(c, 'job_id') ?? null, runId = own(c, 'runId') ?? own(c, 'run_id') ?? null;
    if (jobId || runId) targets.push({ jobId: jobId ? String(jobId) : null, runId: runId ? String(runId) : null });
  }
  if (pending) return { state: 'blocked', reason: 'ci-checks-pending', targets: [] };
  if (failed === 0) return { state: 'pass', reason: 'ci-checks-passed', targets: [] };
  if (rerunsUsed > 0) return { state: 'blocked', reason: 'flake-rerun-exhausted', targets: [] };
  return allRetryable && targets.length > 0 ? { state: 'rerun', reason: 'retry-failed-ci-shard', targets } : { state: 'blocked', reason: 'ci-checks-failed', targets: [] };
}

function validatePull(pull, baseBranch, expectedRepo, normSha) {
  if (!isPlainObj(pull)) return { ok: false, reason: 'invalid-pull', headSha: null };
  if (String(own(pull, 'state') ?? '').toLowerCase() !== 'open' || own(pull, 'merged') === true || own(pull, 'merged_at') != null) return { ok: false, reason: 'pr-not-open', headSha: null };
  if (own(pull, 'draft') === true) return { ok: false, reason: 'pr-is-draft', headSha: null };
  if (!nonEmpty(baseBranch) || ownAt(pull, 'base', 'ref') !== baseBranch) return { ok: false, reason: 'base-branch-mismatch', headSha: null };
  const pullRepo = ownAt(pull, 'base', 'repo', 'full_name');
  if (typeof pullRepo !== 'string' || !sameRepo(pullRepo, expectedRepo)) return { ok: false, reason: 'base-repo-mismatch', headSha: null };
  const pullSha = ownAt(pull, 'head', 'sha');
  if (!isSha40(pullSha) || pullSha.toLowerCase() !== normSha) return { ok: false, reason: 'head-sha-mismatch', headSha: isSha40(pullSha) ? pullSha.toLowerCase() : null };
  return own(pull, 'mergeable') === false || String(own(pull, 'mergeable_state') ?? '').toLowerCase() === 'dirty' ? { ok: false, reason: 'pr-merge-conflict', headSha: normSha } : { ok: true, headSha: normSha };
}

function validateReceipts(receipts, normSha, isAuto, reqCrossAuto = true) {
  if (!isPlainObj(receipts)) return 'missing-receipts';
  const vRes = verifyReceiptMatchesHead(own(receipts, 'verify'), normSha);
  if (!vRes.valid) return vRes.reason;
  const brk = own(receipts, 'breakIt');
  if (!isPlainObj(brk) || own(brk, 'passed') !== true || String(own(brk, 'headSha') ?? '').toLowerCase() !== normSha) return 'break-it-not-passed';
  const rev = own(receipts, 'review');
  if (!isPlainObj(rev) || own(rev, 'passed') !== true || (own(rev, 'verdict') !== undefined && own(rev, 'verdict') !== 'PASS') || String(own(rev, 'headSha') ?? '').toLowerCase() !== normSha) return 'review-not-passed';
  const mf = own(rev, 'must_fix') ?? own(rev, 'mustFix');
  if (mf !== undefined && (!Array.isArray(mf) || mf.length > 0)) return 'review-has-must-fix';
  const adv = own(rev, 'advisory');
  if (adv !== undefined && (!Array.isArray(adv) || adv.length > 7)) return 'review-exceeds-findings-cap';
  const cf = own(rev, 'crossFamily') ?? own(rev, 'cross_family');
  if (isAuto && reqCrossAuto && cf !== true) return 'cross-family-review-required';
  return null;
}

function checkRiskTier(changedFiles, reviewReceipt, opts) {
  if (opts.isStackedPr === true) return { autoEligible: false, reason: 'stacked-pr-human-merge' };
  if (opts.isPromptSpaceBatch === true) return { autoEligible: false, reason: 'prompt-space-batch-human-merge' };
  const revTier = String(own(reviewReceipt, 'risk_tier') ?? '').toLowerCase();
  if (revTier === 'high' || revTier === 'medium') return { autoEligible: false, reason: `risk-tier-${revTier}-human-merge` };
  if (own(reviewReceipt, 'all_phases_complete') === false) return { autoEligible: false, reason: 'partial-issue-human-merge' };
  const files = Array.isArray(changedFiles) ? changedFiles : [];
  if (files.length > 5) return { autoEligible: false, reason: 'blast-radius-over-5-files-human-merge' };
  if (files.some(f => typeof f === 'string' && UI_FILE_RE.test(f))) return { autoEligible: false, reason: 'ui-change-human-merge' };
  return { autoEligible: true, reason: 'tier-1-reversible' };
}

export function evaluateMergeGate(rawOpts = {}) {
  const opts = ownOpts(rawOpts), ret = (action, reason, headSha = null, matchedProtectedPaths = []) => ({ action, reason: redactOutbound(reason), matchedProtectedPaths, headSha });
  if (!isSha40(opts.verifiedHeadSha)) return ret('blocked', 'invalid-verified-head-sha');
  const normSha = opts.verifiedHeadSha.toLowerCase(), pv = validatePull(opts.pull, opts.baseBranch, opts.expectedRepo, normSha);
  if (!pv.ok) return ret('blocked', pv.reason, pv.headSha);
  const config = isPlainObj(opts.config) ? opts.config : {}, rawMode = own(config, 'mode'), isAuto = rawMode === 'auto';
  const recErr = validateReceipts(opts.receipts, normSha, isAuto, own(config, 'require_cross_family_in_auto') !== false);
  if (recErr) return ret('blocked', recErr, normSha);
  const ut = Number.isSafeInteger(opts.unresolvedThreads) ? opts.unresolvedThreads : (Array.isArray(opts.unresolvedThreads) ? ownItems(opts.unresolvedThreads).filter(n => !isPlainObj(n) || own(n, 'isResolved') !== true).length : null);
  if (ut === null) return ret('blocked', 'unknown-unresolved-threads', normSha);
  if (ut > 0) return ret('blocked', 'unresolved-review-threads', normSha);
  const prot = matchProtectedPaths(opts.changedFiles, own(config, 'protected_paths') ?? []);
  if (prot.protected) return ret('held-protected', 'protected-path-human-hold', normSha, prot.matched);
  if (rawMode === undefined || rawMode === 'observe') return ret('held-observe', 'observe-mode-hold', normSha);
  if (!isAuto) return ret('blocked', 'invalid-workflow-mode', normSha);
  const risk = checkRiskTier(opts.changedFiles, own(own(opts.receipts, 'review'), 'verdict') !== undefined ? own(opts.receipts, 'review') : opts.receipts?.review, opts);
  if (!risk.autoEligible) return ret('held-risk-tier', risk.reason, normSha);
  const ci = inspectChecks(opts.checks, opts.flakeRerunsUsed ?? opts.rerunCount ?? 0);
  if (ci.state === 'rerun') return ret('rerun-flake', ci.reason, normSha);
  if (ci.state !== 'pass') return ret('blocked', ci.reason, normSha);
  const strategy = own(config, 'merge_strategy') ?? 'merge-queue';
  if (!VALID_STRAT.has(strategy)) return ret('blocked', 'invalid-merge-strategy', normSha);
  const rs = isPlainObj(opts.repoSettings) ? opts.repoSettings : {}, baseRepo = isPlainObj(ownAt(opts.pull, 'base', 'repo')) ? ownAt(opts.pull, 'base', 'repo') : {};
  const mq = opts.mergeQueueEnabled === true || own(rs, 'mergeQueueEnabled') === true || Boolean(own(rs, 'mergeQueue'));
  const squashOk = (own(rs, 'squashMergeAllowed') ?? own(rs, 'allow_squash_merge') ?? own(baseRepo, 'allow_squash_merge')) !== false;
  const mergeOk = (own(rs, 'mergeCommitAllowed') ?? own(rs, 'allow_merge_commit') ?? own(baseRepo, 'allow_merge_commit')) !== false;
  if (strategy === 'merge-queue') return mq ? ret('enqueue-mq', 'ready-for-merge-queue', normSha) : (squashOk ? ret('merge-squash', 'merge-queue-disabled-using-squash', normSha) : (mergeOk ? ret('merge-commit', 'merge-queue-disabled-using-merge-commit', normSha) : ret('blocked', 'no-allowed-merge-method', normSha)));
  if (strategy === 'squash') return squashOk ? ret('merge-squash', 'ready-for-squash-merge', normSha) : ret('blocked', 'squash-merge-disallowed', normSha);
  return mergeOk ? ret('merge-commit', 'ready-for-merge-commit', normSha) : (squashOk ? ret('merge-squash', 'merge-commit-disallowed-using-squash', normSha) : ret('blocked', 'no-allowed-merge-method', normSha));
}

export async function executeMergeGate(rawOpts = {}) {
  const opts = ownOpts(rawOpts), { owner, repo, prNumber, expectedHeadSha, baseBranch, ghApi, ghGraphql } = opts;
  const failExec = (reason, headSha = null, matched = []) => ({ action: 'blocked', executed: false, reason: redactOutbound(reason), matchedProtectedPaths: matched, headSha, details: null });
  if (!LOGIN_RE.test(String(owner ?? '')) || !REPO_RE.test(String(repo ?? '')) || !posInt(prNumber) || !isSha40(expectedHeadSha) || !nonEmpty(baseBranch)) return failExec('invalid-input');
  const fullRepo = `${owner}/${repo}`, normSha = expectedHeadSha.toLowerCase();
  let pull;
  try { pull = await callGhRest(ghApi, 'GET', `repos/${owner}/${repo}/pulls/${prNumber}`, undefined, fullRepo); } catch (err) { return failExec(`pull-fetch-failed: ${err?.message || String(err)}`); }
  const pv = validatePull(pull, baseBranch, fullRepo, normSha);
  if (!pv.ok) return failExec(pv.reason, pv.headSha);
  let changedFiles = opts.changedFiles, unresolvedThreads = opts.unresolvedThreads, repoSettings = opts.repoSettings, mergeQueueEnabled = opts.mergeQueueEnabled, metaPullId = null;
  if (changedFiles === undefined) {
    try {
      const files = await callGhRest(ghApi, 'GET', `repos/${owner}/${repo}/pulls/${prNumber}/files?per_page=100`, undefined, fullRepo);
      if (!Array.isArray(files)) return failExec('invalid-pr-files-response', normSha);
      changedFiles = files.flatMap(it => (own(it, 'previous_filename') ? [own(it, 'filename'), own(it, 'previous_filename')] : [own(it, 'filename')]));
    } catch (err) { return failExec(`files-fetch-failed: ${err?.message || String(err)}`, normSha); }
  }
  const fetchMeta = async () => {
    const gql = await callGhGraphql(ghGraphql, ghApi, PR_META_QUERY, { owner, repo, number: prNumber, branch: baseBranch }, fullRepo);
    if (!gql.ok) return { ok: false, reason: gql.reason };
    const rNode = ownAt(gql.data, 'repository'), prNode = own(rNode, 'pullRequest'), threads = own(prNode, 'reviewThreads'), nodes = own(threads, 'nodes');
    if (!isPlainObj(prNode) || !Array.isArray(nodes) || ownAt(threads, 'pageInfo', 'hasNextPage') === true) return { ok: false, reason: 'invalid-or-truncated-pr-meta' };
    metaPullId = own(prNode, 'id') ?? null;
    if (mergeQueueEnabled === undefined) mergeQueueEnabled = Boolean(own(rNode, 'mergeQueue') || own(prNode, 'mergeQueue'));
    if (repoSettings === undefined) repoSettings = { squashMergeAllowed: own(rNode, 'squashMergeAllowed'), mergeCommitAllowed: own(rNode, 'mergeCommitAllowed') };
    return { ok: true, unresolved: nodes.filter(n => own(n, 'isResolved') !== true).length };
  };
  if (unresolvedThreads === undefined) { const meta = await fetchMeta(); if (!meta.ok) return failExec(meta.reason, normSha); unresolvedThreads = meta.unresolved; }
  let checks = opts.checks;
  if (checks === undefined && own(opts.config, 'mode') === 'auto') {
    try {
      const cr = await callGhRest(ghApi, 'GET', `repos/${owner}/${repo}/commits/${normSha}/check-runs?per_page=100`, undefined, fullRepo);
      checks = isPlainObj(cr) && Array.isArray(own(cr, 'check_runs')) ? own(cr, 'check_runs') : (Array.isArray(cr) ? cr : []);
    } catch (err) { return failExec(`check-runs-fetch-failed: ${err?.message || String(err)}`, normSha); }
  }
  const decision = evaluateMergeGate({ pull, baseBranch, expectedRepo: fullRepo, verifiedHeadSha: normSha, changedFiles, config: opts.config, receipts: opts.receipts, checks, unresolvedThreads, flakeRerunsUsed: opts.flakeRerunsUsed ?? 0, mergeQueueEnabled, repoSettings, isPromptSpaceBatch: opts.isPromptSpaceBatch, isStackedPr: opts.isStackedPr });
  if (['held-observe', 'held-protected', 'held-risk-tier', 'blocked'].includes(decision.action)) return { ...decision, executed: false, details: null };
  if (decision.action === 'rerun-flake') {
    const { targets } = inspectChecks(checks, opts.flakeRerunsUsed ?? 0), invoked = [];
    for (const t of targets) {
      const endpoint = t.jobId ? `repos/${owner}/${repo}/actions/jobs/${t.jobId}/rerun` : `repos/${owner}/${repo}/actions/runs/${t.runId}/rerun-failed-jobs`;
      await callGhRest(ghApi, 'POST', endpoint, undefined, fullRepo); invoked.push({ ...t, endpoint });
    }
    return { ...decision, executed: true, details: { targets: invoked } };
  }
  if (decision.action === 'enqueue-mq') {
    const pullRequestId = own(pull, 'node_id') ?? metaPullId;
    if (!nonEmpty(pullRequestId)) return failExec('missing-pull-request-id', decision.headSha);
    const gql = await callGhGraphql(ghGraphql, ghApi, ENQUEUE_MUTATION, { pullRequestId, expectedHeadOid: normSha }, fullRepo), entry = gql.ok ? ownAt(gql.data, 'enqueuePullRequest', 'mergeQueueEntry') : null;
    if (!gql.ok || !isPlainObj(entry) || !nonEmpty(own(entry, 'id'))) return failExec(gql.ok ? 'enqueue-mq-invalid-response' : gql.reason, decision.headSha);
    return { ...decision, executed: true, details: { mergeQueueEntry: entry } };
  }
  const mergeMethod = decision.action === 'merge-squash' ? 'squash' : 'merge';
  const res = await callGhRest(ghApi, 'PUT', `repos/${owner}/${repo}/pulls/${prNumber}/merge`, { sha: normSha, merge_method: mergeMethod }, fullRepo);
  if (!isPlainObj(res) || own(res, 'merged') !== true) return failExec(`merge-rejected: ${own(res, 'message') ?? 'not merged'}`, decision.headSha);
  return { ...decision, executed: true, details: { merged: true, sha: own(res, 'sha') ?? normSha, mergeMethod } };
}
