// Prompt: prompts/autopilot-v2/post-merge-breaker.prompt.md

import * as nativeFs from 'node:fs';
import { join, resolve } from 'node:path';
import { assertSafePrivateDir, isPathAtOrInside, writeAtomicPrivate } from '../../shared/atomic-fs.mjs';
import { acquireRunLock } from '../../shared/file-lock.mjs';
import { autopilotStateRoot, shortHash } from '../../shared/state-dir.mjs';
import { FAIL_CLOSED_REDACTED, redactJsonLine, redactOutbound } from './secret-redaction.mjs';

const HEX_SHA_RE = /^[0-9a-f]{7,40}$/i, RED_CONC = new Set(['failure', 'timed_out', 'startup_failure']), SLEEP_VIEW = new Int32Array(new SharedArrayBuffer(4));
const GIT_REVERT_RE = /\bThis reverts (?:merge )?commit ([0-9a-f]{7,40})\b/gi;
const GH_REVERT_RE = /^Revert\s+(?:"[^"\r\n]*\(#(\d+)\)"|'[^'\r\n]*\(#(\d+)\)'|[^\r\n]*?\(#(\d+)\))/i;

const own = (o, k) => (o !== null && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const hasCtrl = s => { for (let i = 0; i < s.length; i += 1) { const c = s.charCodeAt(i); if (c < 0x20 || c === 0x7f) return true; } return false; };
const posInt = v => Number.isSafeInteger(v) && v > 0, num = v => (typeof v === 'number' && Number.isFinite(v) ? v : Number.NaN);
const parseMs = v => (typeof v === 'number' && Number.isFinite(v) ? v : (typeof v === 'string' && v.trim() ? Date.parse(v) : Number.NaN));
const firstFinite = (...xs) => xs.find(Number.isFinite) ?? Number.NaN, lowerStr = v => (typeof v === 'string' ? v.trim().toLowerCase() : '');
const normHexSha = v => (typeof v === 'string' && HEX_SHA_RE.test(v.trim()) ? v.trim().toLowerCase() : null);
const sameShaPrefix = (a, b) => Boolean(a && b && (a.startsWith(b) || b.startsWith(a))), matchesWatchedSha = (cand, watched) => Boolean(cand && watched.some(w => sameShaPrefix(cand, w)));
const fail = (msg, code) => { throw Object.assign(new Error(msg), { code }); };
const resolveNowMs = (now = Date.now) => { const t = typeof now === 'function' ? now() : now; return Number.isFinite(t) && Math.abs(t) <= 8.64e15 ? t : fail('Invalid clock timestamp', 'invalid_time'); };
const inactiveDefault = () => ({ active: false, forcedMode: null, stickyAuto: false, reason: null, evidence: null, trippedAt: null, clearedAt: null });
const corruptState = errMsg => ({ active: true, forcedMode: 'observe', stickyAuto: false, reason: 'corrupt-breaker-state', evidence: { error: redactOutbound(String(errMsg || 'corrupt')) }, trippedAt: null, clearedAt: null });
const parseRedactedEvidence = ev => { if (ev == null) return null; try { const p = JSON.parse(redactJsonLine(ev)); return isPlainObj(p) ? p : { value: p }; } catch { return { error: FAIL_CLOSED_REDACTED }; } };

function collectWatched(watchedMerges) {
  const shas = new Set(), prs = new Set(), issues = new Set();
  let earliest = Number.POSITIVE_INFINITY, hasIssueFilter = false, validMerges = 0;
  for (const m of ownItems(watchedMerges)) {
    if (!isPlainObj(m)) continue; validMerges += 1;
    const sha = normHexSha(own(m, 'mergeSha') ?? own(m, 'mergeCommitSha') ?? own(m, 'merge_commit_sha') ?? own(m, 'sha'));
    if (sha) shas.add(sha);
    const pr = own(m, 'prNumber') ?? own(m, 'pr') ?? own(m, 'number');
    if (posInt(pr)) prs.add(pr);
    for (const k of ['closedIssues', 'closed_issues', 'issues', 'issueNumbers', 'issue_numbers']) { const l = own(m, k); if (Array.isArray(l)) { let added = 0; for (const n of ownItems(l)) if (posInt(n)) { issues.add(n); added += 1; } if (l.length === 0 || added > 0) hasIssueFilter = true; } }
    for (const k of ['issueNumber', 'issue']) { const n = own(m, k); if (posInt(n)) { hasIssueFilter = true; issues.add(n); } }
    const ts = parseMs(own(m, 'mergedAt') ?? own(m, 'merged_at') ?? own(m, 'at'));
    if (Number.isFinite(ts) && ts < earliest) earliest = ts;
  }
  return { watchedShas: [...shas], watchedPrs: prs, watchedIssues: issues, hasIssueFilter, validMerges, earliestMergeMs: Number.isFinite(earliest) ? earliest : Number.NaN };
}
function detectBaseCiRed(baseCiRuns, watchedShas, earliestMergeMs) {
  if (!Array.isArray(baseCiRuns)) return null;
  const groups = new Map();
  ownItems(baseCiRuns).forEach((r, idx) => {
    if (!isPlainObj(r)) return;
    const status = lowerStr(own(r, 'status')), conc = lowerStr(own(r, 'conclusion')), state = lowerStr(own(r, 'state'));
    if (status && status !== 'completed') return;
    const color = (conc === 'success' || (!conc && state === 'success')) ? 'green' : (RED_CONC.has(conc) || (!conc && (state === 'failure' || state === 'error')) ? 'red' : null);
    if (!color) return;
    const rawName = own(r, 'name') ?? own(r, 'workflowName') ?? own(r, 'workflow'), wfDisplay = typeof rawName === 'string' && rawName.trim() ? rawName.trim() : '__default__';
    const key = wfDisplay.toLowerCase(), ts = firstFinite(parseMs(own(r, 'createdAt') ?? own(r, 'created_at')), parseMs(own(r, 'completedAt') ?? own(r, 'completed_at')));
    const seq = firstFinite(num(own(r, 'runNumber') ?? own(r, 'run_number')), num(own(r, 'id')));
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push({ idx, color, wfDisplay, ts, seq, headSha: normHexSha(own(r, 'headSha') ?? own(r, 'head_sha')), conclusion: conc || state || color, runId: own(r, 'id') ?? own(r, 'runId') ?? own(r, 'run_id') ?? null, url: own(r, 'html_url') ?? own(r, 'url') ?? null });
  });
  for (const runs of groups.values()) {
    runs.sort((a, b) => (Number.isFinite(a.ts) && Number.isFinite(b.ts) && a.ts !== b.ts ? a.ts - b.ts : (Number.isFinite(a.seq) && Number.isFinite(b.seq) && a.seq !== b.seq ? a.seq - b.seq : a.idx - b.idx)));
    const last = runs.at(-1);
    if (!last || last.color !== 'red') continue;
    let lastGreen = -1;
    for (let i = runs.length - 2; i >= 0; i -= 1) if (runs[i].color === 'green') { lastGreen = i; break; }
    if (lastGreen < 0) continue;
    const firstRed = runs[lastGreen + 1];
    if (firstRed?.color === 'red' && (matchesWatchedSha(firstRed.headSha, watchedShas) || (Number.isFinite(earliestMergeMs) && Number.isFinite(firstRed.ts) && firstRed.ts >= earliestMergeMs))) {
      return { workflow: last.wfDisplay, failingRunId: last.runId, headSha: last.headSha, previousGreenSha: runs[lastGreen].headSha, conclusion: last.conclusion, url: last.url };
    }
  }
  return null;
}
function detectRevert(recentCommits, watchedShas, watchedPrs) {
  if (!Array.isArray(recentCommits)) return null;
  for (const c of ownItems(recentCommits)) {
    if (!isPlainObj(c)) continue;
    const commitSha = normHexSha(own(c, 'sha')), revSha = normHexSha(own(c, 'revertedSha') ?? own(c, 'reverted_sha'));
    if (revSha && (!commitSha || !sameShaPrefix(revSha, commitSha)) && matchesWatchedSha(revSha, watchedShas)) return { commitSha, revertedSha: revSha, revertedPrNumber: null, matchedBy: 'structured-sha' };
    const revPr = own(c, 'revertedPrNumber') ?? own(c, 'reverted_pr_number') ?? own(c, 'revertedPr');
    if (posInt(revPr) && watchedPrs.has(revPr)) return { commitSha, revertedSha: revSha, revertedPrNumber: revPr, matchedBy: 'structured-pr' };
    const msg = own(c, 'message') ?? (isPlainObj(own(c, 'commit')) ? own(own(c, 'commit'), 'message') : undefined);
    for (const t of [msg, own(c, 'body'), own(c, 'title'), own(c, 'subject')]) {
      if (typeof t !== 'string' || !t) continue;
      GIT_REVERT_RE.lastIndex = 0;
      for (let m = GIT_REVERT_RE.exec(t); m !== null; m = GIT_REVERT_RE.exec(t)) {
        const cand = m[1].toLowerCase();
        if ((!commitSha || !sameShaPrefix(cand, commitSha)) && matchesWatchedSha(cand, watchedShas)) return { commitSha, revertedSha: cand, revertedPrNumber: null, matchedBy: 'git-revert-trailer' };
      }
    }
    const firstLine = typeof msg === 'string' ? msg.split(/\r?\n/, 1)[0] : null;
    for (const hdr of [own(c, 'title'), own(c, 'subject'), firstLine]) {
      if (typeof hdr !== 'string' || !hdr) continue;
      const hm = GH_REVERT_RE.exec(hdr.trim()), prNum = hm ? Number(hm[1] || hm[2] || hm[3]) : Number.NaN;
      if (posInt(prNum) && watchedPrs.has(prNum)) return { commitSha, revertedSha: null, revertedPrNumber: prNum, matchedBy: 'github-revert-header' };
    }
  }
  return null;
}

export function checkPostMergeHealth(rawOpts = {}) {
  const opts = ownOpts(rawOpts), threshold = opts.reopenThreshold === undefined ? 2 : opts.reopenThreshold;
  if (!posInt(threshold)) throw new RangeError('reopenThreshold must be a positive safe integer');
  if (!Array.isArray(opts.watchedMerges) || opts.watchedMerges.length === 0) return { tripped: false, trigger: null, evidence: null };
  const { watchedShas, watchedPrs, watchedIssues, hasIssueFilter, validMerges, earliestMergeMs } = collectWatched(opts.watchedMerges);
  const ci = detectBaseCiRed(opts.baseCiRuns, watchedShas, earliestMergeMs);
  if (ci) return { tripped: true, trigger: 'base-ci-red', evidence: ci };
  const rev = detectRevert(opts.recentCommits, watchedShas, watchedPrs);
  if (rev) return { tripped: true, trigger: 'revert-detected', evidence: rev };
  if (Array.isArray(opts.reopenedIssues) && validMerges > 0 && (!hasIssueFilter || watchedIssues.size > 0)) {
    const matched = new Set();
    for (const item of ownItems(opts.reopenedIssues)) {
      let n = posInt(item) ? item : null;
      if (n === null && isPlainObj(item)) {
        const st = own(item, 'state');
        if (st === undefined || lowerStr(st) === 'open') n = own(item, 'number') ?? own(item, 'issueNumber');
      }
      if (posInt(n) && (!hasIssueFilter || watchedIssues.has(n))) matched.add(n);
    }
    if (matched.size >= threshold) return { tripped: true, trigger: 'reopened-issues', evidence: { threshold, count: matched.size, issues: [...matched] } };
  }
  return { tripped: false, trigger: null, evidence: null };
}

function resolveBreakerPaths({ stateRoot, repoKey }) {
  if (typeof repoKey !== 'string' || !repoKey.trim() || hasCtrl(repoKey)) fail('repoKey must be a non-empty control-free string', 'invalid_repo_key');
  if (stateRoot !== undefined && (typeof stateRoot !== 'string' || !stateRoot.trim() || hasCtrl(stateRoot))) fail('stateRoot must be a non-empty control-free path', 'invalid_state_root');
  const normalizedRepoKey = repoKey.trim().toLowerCase(), repoHash = shortHash(normalizedRepoKey);
  const breakerDir = join(stateRoot !== undefined ? resolve(stateRoot) : autopilotStateRoot(), 'v2-breaker'), statePath = join(breakerDir, `${repoHash}.breaker.json`);
  return { normalizedRepoKey, breakerDir, statePath, latchPath: `${statePath}.trip`, lockFile: `${repoHash}.lock` };
}
function assertWritableTarget(f, breakerDir, statePath, latchPath) {
  assertSafePrivateDir(f, breakerDir, { label: 'Autopilot v2 breaker' });
  if (!isPathAtOrInside(statePath, breakerDir, f) || !isPathAtOrInside(latchPath, breakerDir, f)) fail('Breaker path escaped state directory', 'unsafe_runtime_dir');
  for (const p of [statePath, latchPath]) {
    try { const st = f.lstatSync(p); if (st.isSymbolicLink() || !st.isFile()) fail(`Refusing non-regular breaker file: ${p}`, 'symlink_rejected'); }
    catch (err) { if (own(err, 'code') !== 'ENOENT') throw err; }
  }
}
function tryAcquireLock(breakerDir, lockFile, f) {
  for (let i = 0; i < 5; i += 1) {
    try { return acquireRunLock(breakerDir, lockFile, { fs: f }); }
    catch (err) { if (own(err, 'code') !== 'run_busy') throw err; if (i < 4) Atomics.wait(SLEEP_VIEW, 0, 0, 5); }
  }
  return null;
}
function parseValidatedState(f, targetPath) {
  let st, rec;
  try { st = f.lstatSync(targetPath); } catch (err) { return own(err, 'code') === 'ENOENT' ? { kind: 'absent' } : { kind: 'corrupt', error: err?.message || String(err) }; }
  if (st.isSymbolicLink() || !st.isFile()) return { kind: 'corrupt', error: 'symlink-or-non-regular-file' };
  try { rec = JSON.parse(f.readFileSync(targetPath, 'utf8')); } catch (err) { return { kind: 'corrupt', error: err?.message || 'invalid-json' }; }
  if (!isPlainObj(rec) || own(rec, 'v') !== 1) return { kind: 'corrupt', error: 'invalid-schema-version' };
  const active = own(rec, 'active'), forcedMode = own(rec, 'forcedMode'), stickyAuto = own(rec, 'stickyAuto'), mode = own(rec, 'mode');
  const reason = own(rec, 'reason'), evidence = own(rec, 'evidence'), trippedAt = own(rec, 'trippedAt'), clearedAt = own(rec, 'clearedAt');
  const isoOk = v => typeof v === 'string' && Number.isFinite(Date.parse(v));
  if (typeof active !== 'boolean' || (forcedMode !== null && forcedMode !== 'observe') || stickyAuto !== false || (mode !== undefined && mode !== 'observe')) return { kind: 'corrupt', error: 'invalid-breaker-flags' };
  if ((active && (forcedMode !== 'observe' || !isoOk(trippedAt))) || (trippedAt !== null && !isoOk(trippedAt)) || (clearedAt !== null && !isoOk(clearedAt))) return { kind: 'corrupt', error: 'invalid-timestamps' };
  if ((reason !== null && typeof reason !== 'string') || (evidence !== null && !isPlainObj(evidence))) return { kind: 'corrupt', error: 'invalid-fields' };
  return { kind: 'ok', state: { active, forcedMode, stickyAuto: false, reason, evidence, trippedAt, clearedAt } };
}

export function tripCircuitBreaker(rawOpts = {}) {
  const opts = ownOpts(rawOpts), f = opts.fs ?? nativeFs, { normalizedRepoKey, breakerDir, statePath, latchPath, lockFile } = resolveBreakerPaths(opts);
  assertWritableTarget(f, breakerDir, statePath, latchPath);
  const isoNow = new Date(resolveNowMs(opts.now)).toISOString();
  const safeReason = redactOutbound(typeof opts.reason === 'string' && opts.reason.trim() ? opts.reason : 'post-merge-breaker-tripped') || FAIL_CLOSED_REDACTED;
  const safeEvidence = parseRedactedEvidence(opts.evidence);
  const serialized = `${JSON.stringify({ v: 1, repoKey: normalizedRepoKey, active: true, forcedMode: 'observe', stickyAuto: false, reason: safeReason, evidence: safeEvidence, trippedAt: isoNow, clearedAt: null }, null, 2)}\n`;
  const release = tryAcquireLock(breakerDir, lockFile, f);
  let lockContended = false;
  if (release) { try { writeAtomicPrivate(f, statePath, serialized); try { f.unlinkSync(latchPath); } catch {} } finally { release(); } }
  else { lockContended = true; writeAtomicPrivate(f, latchPath, serialized); writeAtomicPrivate(f, statePath, serialized); }
  return { active: true, forcedMode: 'observe', stickyAuto: false, reason: safeReason, evidence: safeEvidence, trippedAt: isoNow, clearedAt: null, statePath, lockContended };
}

export function readBreakerState(rawOpts = {}) {
  const opts = ownOpts(rawOpts), f = opts.fs ?? nativeFs, { breakerDir, statePath, latchPath } = resolveBreakerPaths(opts);
  let dirStat;
  try { dirStat = f.lstatSync(breakerDir); } catch (err) { return own(err, 'code') === 'ENOENT' ? inactiveDefault() : corruptState(err?.message); }
  if (dirStat.isSymbolicLink() || !dirStat.isDirectory()) return corruptState('unsafe-breaker-dir');
  if (!isPathAtOrInside(statePath, breakerDir, f) || !isPathAtOrInside(latchPath, breakerDir, f)) return corruptState('breaker-path-escape');
  const main = parseValidatedState(f, statePath), latch = parseValidatedState(f, latchPath);
  if (main.kind === 'corrupt' || latch.kind === 'corrupt') return corruptState(main.kind === 'corrupt' ? main.error : latch.error);
  if (main.kind === 'absent' && latch.kind === 'absent') return inactiveDefault();
  if (latch.kind === 'ok' && latch.state.active) {
    const lMs = Date.parse(latch.state.trippedAt);
    if (main.kind === 'absent' || (!main.state.active && (main.state.clearedAt === null || lMs >= Date.parse(main.state.clearedAt))) || (main.state.active && lMs > Date.parse(main.state.trippedAt))) return latch.state;
  }
  return main.kind === 'ok' ? main.state : inactiveDefault();
}

export function clearBreakerState(rawOpts = {}) {
  const opts = ownOpts(rawOpts), f = opts.fs ?? nativeFs, { normalizedRepoKey, breakerDir, statePath, latchPath, lockFile } = resolveBreakerPaths(opts);
  assertWritableTarget(f, breakerDir, statePath, latchPath);
  const clearMs = resolveNowMs(opts.now), isoNow = new Date(clearMs).toISOString();
  const serialized = `${JSON.stringify({ v: 1, repoKey: normalizedRepoKey, active: false, forcedMode: 'observe', stickyAuto: false, reason: null, evidence: null, trippedAt: null, clearedAt: isoNow }, null, 2)}\n`;
  const release = tryAcquireLock(breakerDir, lockFile, f);
  const commit = () => {
    writeAtomicPrivate(f, statePath, serialized);
    const latch = parseValidatedState(f, latchPath);
    if (latch.kind === 'corrupt' || (latch.kind === 'ok' && (!latch.state.active || Date.parse(latch.state.trippedAt) <= clearMs))) { try { f.unlinkSync(latchPath); } catch {} }
  };
  if (release) { try { commit(); } finally { release(); } } else { commit(); }
  return { active: false, forcedMode: 'observe', stickyAuto: false, reason: null, evidence: null, trippedAt: null, clearedAt: isoNow, statePath };
}
