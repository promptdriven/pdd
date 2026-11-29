// Prompt: prompts/autopilot-v2/claims-and-trust.prompt.md

import { execFile, execFileSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import { closeSync, constants as fsConst, fstatSync, fsyncSync, linkSync, lstatSync, mkdirSync, openSync, readSync, unlinkSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';
import { githubOriginRepository, sameRepo } from '../../shared/github-repo.mjs';
import { githubReply, nativeGithubCounter } from '../../github-calls.mjs';
import { FAIL_CLOSED_REDACTED, redactJsonLine, redactOutbound } from './secret-redaction.mjs';

const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}$/, REPO_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$/;
const CLAIM_LABEL = 'pdd:working', CLAIM_PREFIX = '<!-- pdd:claim ', CLAIM_SUFFIX = ' -->', DEFAULT_LEASE_TTL = 4 * 3600 * 1000, MAX_FUTURE_SKEW_MS = 5 * 60 * 1000, MAX_ZOMBIE_SKEW_MS = 15 * 60 * 1000, MAX_STALE_GAPS = 16;
const ORIGIN_PREFIXES = ['https://github.com/', 'ssh://git@github.com/', 'git@github.com:'], EXCL_FLAGS = fsConst.O_CREAT | fsConst.O_EXCL | fsConst.O_WRONLY | (fsConst.O_NOFOLLOW || 0);
const EDGE_KEYS = [['from', 'to'], ['issue', 'blockedBy'], ['issue', 'blocked_by'], ['issueNumber', 'blockingIssueNumber'], ['issueId', 'blockingIssueId'], ['dependent', 'blocker']];
const BLOCKED_BY_QUERY = 'query($owner: String!, $repo: String!, $number: Int!) { repository(owner: $owner, name: $repo) { issue(number: $number) { blockedBy(first: 100) { nodes { id number state } pageInfo { hasNextPage } } } } }';
const ADD_BLOCKED_BY_MUTATION = 'mutation($issueId: ID!, $blockingIssueId: ID!) { addBlockedBy(input: { issueId: $issueId, blockingIssueId: $blockingIssueId }) { issue { id number } blockingIssue { id number } } }';

const fail = (msg, code, cause) => { throw Object.assign(new Error(msg, cause !== undefined ? { cause } : undefined), { code }); };
const own = (o, k) => (o && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined), ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const ownAt = (o, ...ks) => { let v = o; for (const k of ks) { if (!isPlainObj(v)) return undefined; v = own(v, k); } return v; };
const errStatus = e => own(e, 'status') ?? own(e, 'statusCode'), posInt = v => Number.isSafeInteger(v) && v > 0, sameId = (a, b) => a != null && b != null && String(a) === String(b), cmpLex = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const validRepo = (o, r) => typeof o === 'string' && LOGIN_RE.test(o) && typeof r === 'string' && REPO_RE.test(r), validCommentId = v => posInt(v) || (typeof v === 'string' && /^[1-9]\d{0,30}$/.test(v)), validLease = (o, r, ttl, tu) => validRepo(o, r) && Number.isFinite(ttl) && ttl > 0 && Array.isArray(tu);
const parseMs = v => (typeof v === 'string' && v.length > 0 ? Date.parse(v) : Number.NaN), firstFinite = (...xs) => xs.find(Number.isFinite) ?? Number.NaN, usableSrv = (t, nowMs) => (Number.isFinite(t) && t <= nowMs + MAX_FUTURE_SKEW_MS ? t : Number.NaN);
const fSkewOf = ttl => Math.min(MAX_FUTURE_SKEW_MS, Math.floor(ttl / 4)), zSkewOf = ttl => Math.min(MAX_ZOMBIE_SKEW_MS, Math.max(fSkewOf(ttl), Math.floor(ttl / 2)));
const clampTs = (raw, rawSrv, srv, fb, nowMs, skew = MAX_FUTURE_SKEW_MS, zSkew = MAX_ZOMBIE_SKEW_MS) => (Number.isFinite(srv) && raw > srv + skew ? Math.min(srv, nowMs) : raw > nowMs + skew ? ((Number.isFinite(rawSrv) ? raw <= rawSrv + skew : raw <= nowMs + zSkew) ? nowMs : Math.min(fb, nowMs)) : raw);
const parseGaps = gs => { if (gs == null) return []; if (!Array.isArray(gs) || gs.length > MAX_STALE_GAPS) return false; const out = []; for (const g of ownItems(gs)) { const s = Array.isArray(g) && g.length === 2 ? parseMs(own(g, 0)) : Number.NaN, e = Array.isArray(g) && g.length === 2 ? parseMs(own(g, 1)) : Number.NaN; if (!Number.isFinite(s) || !Number.isFinite(e) || s > e) return false; out.push([s, e]); } return out; };
const supOk = (tc, sup, opt = false) => (tc === 0 ? (sup === null || (opt && sup === undefined)) : tc === 1 ? (sup === null || validCommentId(sup)) : validCommentId(sup));
const badCode = (s, fn) => { for (let i = 0; i < s.length; i += 1) if (fn(s.charCodeAt(i))) return true; return false; };
const hasCtrl = s => badCode(s, c => c < 0x20 || c === 0x7f), isPrintAscii = s => s.length > 0 && !badCode(s, c => c < 0x21 || c > 0x7e), nonEmptyText = v => typeof v === 'string' && v.trim().length > 0 && !hasCtrl(v), validEventId = v => posInt(v) || (nonEmptyText(v) && v.length <= 64);
const ignore404 = async fn => { try { await fn(); } catch (e) { if (errStatus(e) !== 404) throw e; } }, resolveNow = (now = Date.now) => { const t = typeof now === 'function' ? now() : now; return Number.isFinite(t) && Math.abs(t) <= 8.64e15 ? t : fail('Invalid clock timestamp', 'invalid_time'); };
const cmpId = (a, b) => { const sa = String(a), sb = String(b); return /^\d+$/.test(sa) && /^\d+$/.test(sb) ? cmpLex(BigInt(sa), BigInt(sb)) : cmpLex(sa, sb); };
const sanitizeIdent = (v, f) => { const clean = nonEmptyText(v) ? redactOutbound(v.trim()) : fail(`Invalid ${f}`, 'invalid_input'); return clean && clean !== FAIL_CLOSED_REDACTED ? clean : fail(`${f} redaction failed closed`, 'redaction_failed'); };
const stripInterimHttp = text => { let s = String(text ?? ''); while (/^HTTP\/\S+\s+1\d\d\b/.test(s)) { const m = /\r?\n\r?\n/.exec(s), rest = m ? s.slice(m.index + m[0].length) : ''; if (!/^HTTP\/\S+\s+\d{3}\b/.test(rest)) break; s = rest; } return s; };
const actorField = (o, k) => { const v = own(o, k); if (v == null) return { present: false, login: null }; const l = typeof v === 'object' && !Array.isArray(v) ? own(v, 'login') : undefined; return { present: true, login: typeof l === 'string' && l.length > 0 ? l : null }; };
export function createGhApi(rawCfg = {}) {
  const { purpose = 'claims', env, stateRoot, timeout = 15_000, repository: defRepo } = ownOpts(rawCfg), envOpt = env !== undefined ? { env } : {};
  const countedExec = nativeGithubCounter((file, args, rawOpts = {}) => new Promise((res, rej) => {
    const { input, ...opts } = ownOpts(rawOpts), child = execFile(file, args, { encoding: 'utf8', shell: false, timeout, maxBuffer: 8 * 1024 * 1024, ...envOpt, ...opts }, (err, stdout, stderr) => (err ? rej(Object.assign(err, { stdout, stderr })) : res({ stdout, stderr })));
    if (input !== undefined) { child.stdin.on('error', () => {}); child.stdin.end(input); }
  }), { purpose, ...envOpt, ...(stateRoot !== undefined ? { stateRoot } : {}) });
  return async (rawOpts = {}) => {
    const { method = 'GET', path, endpoint, body, repository } = ownOpts(rawOpts), clean = String(path ?? endpoint ?? '').replace(/^\/+/, ''), repoOpt = repository ?? defRepo;
    try {
      const out = await countedExec('gh', ['api', '--include', '--method', method, clean, '-H', 'Accept: application/vnd.github+json', ...(body !== undefined ? ['--input', '-'] : [])], { ...(body !== undefined ? { input: JSON.stringify(body) } : {}), ...(repoOpt ? { repository: repoOpt } : {}) }), text = stripInterimHttp(out.stdout), r = githubReply(text);
      if (r && !/\r?\n\r?\n/.test(text)) fail('Truncated HTTP response headers', 'invalid_response');
      return r ? { status: r.status, data: r.status === 204 || !r.body ? null : r.body } : (text.trim() ? JSON.parse(text) : null);
    } catch (e) { throw Object.assign(e, { status: githubReply(stripInterimHttp(own(e, 'stdout')))?.status ?? (Number(/\bHTTP ([0-9]{3})\b/.exec(String(own(e, 'stderr') ?? ''))?.[1]) || null) }); }
  };
}
const defaultGhApi = createGhApi({ purpose: 'claims' });
export function unwrapEnvelope(res) {
  if (!res || typeof res !== 'object' || Array.isArray(res)) return res;
  const ok = own(res, 'ok'), status = own(res, 'status'), data = own(res, 'data'), body = own(res, 'body'), p = data !== undefined ? data : body;
  if (typeof ok !== 'boolean' && typeof status !== 'number') return res;
  if (ok === false || (typeof status === 'number' && (status < 200 || status >= 300))) throw Object.assign(new Error(`GitHub API HTTP ${status ?? 'error'}`), { status: status ?? null, data: data ?? body });
  return p == null || p === '' ? null : (typeof p === 'string' ? JSON.parse(p) : p);
}
const callGhRest = async (ghApi, method, path, body) => { const c = String(path ?? '').replace(/^\/+/, ''); return unwrapEnvelope(await (ghApi ?? defaultGhApi)({ method, path: c, endpoint: c, ...(body !== undefined ? { body } : {}) })); };
async function callGhGraphql(ghGraphql, query, variables, repository) {
  try {
    const res = unwrapEnvelope(await (ghGraphql ? ghGraphql({ query, variables }) : defaultGhApi({ method: 'POST', path: 'graphql', body: { query, variables }, repository }))), errs = own(res, 'errors');
    if (!isPlainObj(res)) return { ok: false, reason: 'malformed-response' };
    return errs !== undefined && (!Array.isArray(errs) || errs.length > 0) ? { ok: false, reason: 'graphql-errors' } : { ok: true, data: own(res, 'data') };
  } catch { return { ok: false, reason: 'graphql-error' }; }
}
async function listPages(ghApi, basePath) {
  const items = [];
  for (let page = 1; page <= 25; page += 1) {
    const data = await callGhRest(ghApi, 'GET', `${basePath}?per_page=100&page=${page}`);
    if (!Array.isArray(data)) fail(`Expected array from ${basePath}`, 'invalid_response');
    items.push(...ownItems(data)); if (data.length < 100) return items;
  }
  fail(`Pagination limit exceeded for ${basePath}`, 'pagination_truncated');
}
function isValidClaim(rec) {
  const g = k => own(rec, k), repo = isPlainObj(rec) && g('v') === 1 ? g('repository') : null, parts = typeof repo === 'string' ? repo.split('/') : [], tc = g('takeoverCount'), ttl = g('leaseTtlMs');
  return parts.length === 2 && validRepo(parts[0], parts[1]) && posInt(g('issueNumber')) && nonEmptyText(g('coordinatorId')) && nonEmptyText(g('machine')) && validEventId(g('labelEventId'))
    && Number.isFinite(parseMs(g('claimedAt'))) && Number.isFinite(parseMs(g('lastSeen'))) && parseGaps(g('staleGaps')) !== false && (ttl === undefined || (Number.isFinite(ttl) && ttl > 0))
    && Number.isSafeInteger(tc) && tc >= 0 && supOk(tc, g('supersedesCommentId')) && typeof g('released') === 'boolean';
}
const makeClaimRecord = raw => { const { repository, issueNumber, coordinatorId, machine, claimedAt, lastSeen, staleGaps = [], leaseTtlMs, labelEventId, takeoverCount, supersedesCommentId, released = false } = ownOpts(raw); return { v: 1, repository, issueNumber, coordinatorId, machine, claimedAt, lastSeen, staleGaps, leaseTtlMs, labelEventId: String(labelEventId), takeoverCount, supersedesCommentId: supersedesCommentId == null ? null : String(supersedesCommentId), released }; };
function formatClaimComment(record) {
  const rawJson = redactJsonLine(record), parsed = JSON.parse(rawJson), summary = redactOutbound(`PDD Autopilot claim (${record.released ? 'released' : 'active'}): coordinator=${record.coordinatorId} machine=${record.machine} takeover=${record.takeoverCount}`);
  if (!isPlainObj(parsed) || own(parsed, 'v') !== 1 || summary === FAIL_CLOSED_REDACTED) fail('Claim redaction failed closed', 'redaction_failed');
  return `${summary.replaceAll('<!--', '[!--').replaceAll('-->', '--]')}\n\n${CLAIM_PREFIX}${rawJson.replaceAll('<', '\\u003c').replaceAll('>', '\\u003e')}${CLAIM_SUFFIX}`;
}
function parseClaimMarker(body) {
  if (typeof body !== 'string') return null;
  let pos = 0, last = null;
  const trySlice = (a, b) => { try { const rec = JSON.parse(body.slice(a + CLAIM_PREFIX.length, b)); if (isValidClaim(rec)) { last = rec; return true; } } catch {} return false; };
  while (pos < body.length) {
    const s = body.indexOf(CLAIM_PREFIX, pos), e = s < 0 ? -1 : body.indexOf(CLAIM_SUFFIX, s + CLAIM_PREFIX.length); if (e < 0) break;
    let cur = e - CLAIM_PREFIX.length, ok = false; pos = e + CLAIM_SUFFIX.length;
    for (let k = 0; k < 4 && cur >= s && !ok; k += 1) { const p = body.lastIndexOf(CLAIM_PREFIX, cur); if (p < s) break; ok = trySlice(p, e); cur = p - 1; }
    if (!ok && cur >= s) trySlice(s, e);
  }
  return last;
}

const normOrigin = t => { const lo = t.toLowerCase(), p = ORIGIN_PREFIXES.find(x => lo.startsWith(x)); return p ? p + t.slice(p.length) : null; };
export function resolvePinnedRepo(opts = {}) {
  const { cwd = process.cwd(), gitExec } = ownOpts(opts);
  if (typeof cwd !== 'string' || !cwd || hasCtrl(cwd)) fail('Invalid cwd', 'invalid_cwd'); if (gitExec !== undefined && typeof gitExec !== 'function') fail('Invalid gitExec', 'invalid_git_exec');
  let raw;
  try { raw = (gitExec ?? ((args, o) => execFileSync('git', args, { ...o, encoding: 'utf8', shell: false, stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024 })))(['remote', 'get-url', 'origin'], { cwd }); } catch (err) { fail('Unable to read git origin remote', 'origin_remote_unavailable', err); }
  const t = typeof raw === 'string' ? raw.trim() : '', b = isPrintAscii(t) && !/[\\?%#]/.test(t) && !/(?:^|[/:])\.\.?(?:\/|$)/.test(t) && !/\.git\/+$/i.test(t) ? normOrigin(t) : null;
  const full = b ? githubOriginRepository(b.endsWith('/') ? b.slice(0, -1) : b) : null, [owner, repo] = full ? full.split('/') : [];
  if (!full || !validRepo(owner, repo) || repo.toLowerCase().endsWith('.git')) fail('Origin remote is not a valid GitHub repository URL', 'invalid_pinned_repo');
  return { owner, repo, fullName: `${owner}/${repo}` };
}
export async function isTrustedCollaborator(opts = {}) {
  const { owner, repo, login, trustedUsers = [], ghApi } = ownOpts(opts), deny = (reason, permission = null) => ({ trusted: false, permission, reason });
  if (!validRepo(owner, repo)) return deny('invalid_repo'); if (typeof login !== 'string' || !LOGIN_RE.test(login)) return deny('invalid_login'); if (!Array.isArray(trustedUsers)) return deny('invalid_trusted_users');
  const lo = login.toLowerCase();
  if (ownItems(trustedUsers).some(u => typeof u === 'string' && LOGIN_RE.test(u) && u.toLowerCase() === lo)) return { trusted: true, permission: 'trusted_user', reason: 'trusted_user' };
  let data;
  try { data = await callGhRest(ghApi, 'GET', `repos/${owner}/${repo}/collaborators/${login}/permission`); } catch (err) { return deny(errStatus(err) === 404 ? 'not_collaborator' : 'api_error'); }
  if (!isPlainObj(data)) return deny('api_error');
  const du = own(data, 'user'), duLogin = isPlainObj(du) ? own(du, 'login') : undefined, p = own(data, 'permission'), perm = typeof p === 'string' ? p : null;
  if (du !== undefined && (typeof duLogin !== 'string' || duLogin.toLowerCase() !== lo)) return deny('login_mismatch');
  return perm === 'admin' || perm === 'maintain' || perm === 'write' ? { trusted: true, permission: perm, reason: 'collaborator' } : perm === 'read' || perm === 'triage' || perm === 'none' ? deny('untrusted_permission', perm) : deny('unknown_permission');
}
export async function filterTrustedComments(opts = {}) {
  const { owner, repo, comments = [], trustedUsers = [], ghApi } = ownOpts(opts);
  if (!Array.isArray(comments)) return { trustedComments: [], strippedCount: 0, strippedAuthors: [] };
  const trustedComments = [], strippedAuthors = [], seen = new Set(), cache = new Map(), note = n => { if (n && !seen.has(n.toLowerCase())) { seen.add(n.toLowerCase()); strippedAuthors.push(n); } };
  let strippedCount = 0;
  for (const c of ownItems(comments)) {
    const o = c && typeof c === 'object' && !Array.isArray(c) ? c : null, u = actorField(o, 'user'), a = actorField(o, 'author');
    if ((u.present && !u.login) || (a.present && !a.login) || (u.login && a.login && u.login.toLowerCase() !== a.login.toLowerCase())) { strippedCount += 1; note(u.login); note(a.login); continue; }
    const login = u.login ?? a.login; if (!login) { strippedCount += 1; continue; }
    const key = login.toLowerCase(), res = cache.get(key) ?? (await isTrustedCollaborator({ owner, repo, login, trustedUsers, ghApi }));
    cache.set(key, res); if (res.trusted) trustedComments.push(c); else { strippedCount += 1; note(login); }
  }
  return { trustedComments, strippedCount, strippedAuthors };
}

const findCurrentEpoch = tl => tl.reduce((ep, ev) => (!isPlainObj(ev) || ownAt(ev, 'label', 'name') !== CLAIM_LABEL ? ep : own(ev, 'event') === 'unlabeled' ? null : own(ev, 'event') === 'labeled' && !ep && validEventId(own(ev, 'id')) ? ev : ep), null);
function activeOf(epoch, e, gen, nowMs, ttl) {
  const epId = own(epoch, 'id'), epMs = parseMs(own(epoch, 'created_at'));
  if (!e) return { coordinatorId: actorField(epoch, 'actor').login, labelEventId: epId, commentId: null, comment: null, takeoverCount: 0, record: null, claimedMs: epMs, lastSeenMs: epMs, srvC: Number.NaN, srvU: Number.NaN, staleGaps: [], released: false, orphan: true };
  const fSkew = fSkewOf(ttl), zSkew = zSkewOf(ttl), cC = parseMs(own(e.c, 'created_at')), cU = parseMs(own(e.c, 'updated_at')), srvEp = usableSrv(epMs, nowMs);
  const srvSynced = Number.isFinite(srvEp) || Math.abs(cC - parseMs(e.rec.claimedAt)) <= MAX_ZOMBIE_SKEW_MS || Math.abs(cU - parseMs(e.rec.lastSeen)) <= MAX_ZOMBIE_SKEW_MS;
  const pickAct = t => (Number.isFinite(t) && (t <= nowMs + MAX_ZOMBIE_SKEW_MS || srvSynced) ? t : Number.NaN), srvC = pickAct(cC), srvU = pickAct(cU);
  const claimedMs = clampTs(parseMs(e.rec.claimedAt), cC, srvC, firstFinite(srvC, srvEp, nowMs), nowMs, fSkew, zSkew), lastSeenMs = clampTs(parseMs(e.rec.lastSeen), cU, srvU, firstFinite(srvU, srvC, claimedMs, srvEp, nowMs), nowMs, fSkew, zSkew);
  const staleGaps = (parseGaps(own(e.rec, 'staleGaps')) || []).flatMap(([gs, ge]) => { const cGe = Number.isFinite(srvU) && ge > srvU ? srvU : ge, cap = Number.isFinite(srvU) && ge > srvU ? Math.min(ge, srvU + fSkew) : cGe; return Number.isFinite(srvU) ? (gs <= cGe ? [[gs, cGe, cap]] : []) : (cGe <= nowMs + zSkew ? [[gs, cGe, cap]] : []); });
  return { coordinatorId: e.rec.coordinatorId, labelEventId: epId, commentId: e.id, comment: e.c, takeoverCount: gen, record: e.rec, claimedMs, lastSeenMs, srvC, srvU, staleGaps, released: e.rec.released, orphan: false };
}
function canTakeover(active, e, leaseTtlMs, nowMs, upperSrvMs = Number.NaN) {
  const cClaimedMs = parseMs(e.rec.claimedAt); if (!Number.isFinite(cClaimedMs)) return false;
  const fSkew = fSkewOf(leaseTtlMs), zSkew = zSkewOf(leaseTtlMs), rawSrvC = parseMs(own(e.c, 'created_at')), rawActC = parseMs(own(active.comment, 'created_at')), rawActU = parseMs(own(active.comment, 'updated_at')), rawAC = parseMs(own(active.record, 'claimedAt')), rawAL = parseMs(own(active.record, 'lastSeen'));
  const actSynced = Math.abs(rawActC - active.claimedMs) <= MAX_ZOMBIE_SKEW_MS || Math.abs(rawActC - rawAC) <= MAX_ZOMBIE_SKEW_MS || Math.abs(rawActU - active.lastSeenMs) <= MAX_ZOMBIE_SKEW_MS || Math.abs(rawActU - rawAL) <= MAX_ZOMBIE_SKEW_MS || ((active.orphan ? Number.isFinite(active.claimedMs) && active.claimedMs <= nowMs + MAX_ZOMBIE_SKEW_MS : Number.isFinite(active.srvC) && Number.isFinite(active.srvU)) && Math.abs(rawSrvC - cClaimedMs) <= MAX_ZOMBIE_SKEW_MS);
  const pickSrv = t => (Number.isFinite(t) && (t <= nowMs + MAX_ZOMBIE_SKEW_MS || actSynced) ? t : Number.NaN);
  const srvC = firstFinite(pickSrv(rawSrvC), pickSrv(upperSrvMs)), srvAnchored = Number.isFinite(srvC) && (active.orphan || (Number.isFinite(active.srvC) && Number.isFinite(active.srvU)));
  const effMs = srvAnchored ? (cClaimedMs > srvC + fSkew ? srvC : cClaimedMs) : (Number.isFinite(srvC) && cClaimedMs > srvC + fSkew ? Math.min(srvC, nowMs) : Math.min(cClaimedMs, nowMs));
  const aClaimMs = srvAnchored && !active.orphan ? (Number.isFinite(rawAC) ? (rawAC > active.srvC + fSkew ? active.srvC : rawAC) : active.srvC) : active.claimedMs, aLastMs = srvAnchored && !active.orphan ? (Number.isFinite(rawAL) ? (rawAL > active.srvU + fSkew ? active.srvU : rawAL) : active.srvU) : active.lastSeenMs;
  if (active.released) return effMs >= aLastMs - fSkew && (!Number.isFinite(srvC) || srvC + fSkew >= aLastMs);
  if (!Number.isFinite(aLastMs) || !Number.isFinite(aClaimMs) || effMs - aClaimMs < leaseTtlMs) return false;
  return effMs - aLastMs >= leaseTtlMs || active.staleGaps.some(([gs, ge, cap]) => cap - gs >= leaseTtlMs && gs >= aClaimMs - fSkew && effMs >= gs + leaseTtlMs && effMs <= ge + (ge - gs < leaseTtlMs ? fSkew : zSkew) && (!Number.isFinite(srvC) || (srvC >= gs + leaseTtlMs - fSkew && srvC <= ge + (ge - gs < leaseTtlMs ? 0 : zSkew))) && (!Number.isFinite(rawSrvC) || !Number.isFinite(rawActC) || rawSrvC - rawActC <= ge - aClaimMs + zSkew + fSkew));
}
function resolveActiveClaim({ owner, repo, issueNumber, timeline, comments, leaseTtlMs, nowMs }) {
  const epoch = findCurrentEpoch(timeline); if (!epoch) return null;
  const epId = own(epoch, 'id'), matched = ownItems(comments).map(c => ({ c, id: own(c, 'id'), rec: c && typeof c === 'object' && !Array.isArray(c) && validCommentId(own(c, 'id')) ? parseClaimMarker(own(c, 'body')) : null }))
    .filter(({ rec }) => rec && sameRepo(rec.repository, `${owner}/${repo}`) && rec.issueNumber === issueNumber && sameId(rec.labelEventId, epId)).sort((a, b) => cmpId(a.id, b.id));
  const actor = actorField(epoch, 'actor').login?.toLowerCase() ?? null, gen0 = matched.find(({ c, rec }) => { const l = actorField(c, 'user').login ?? actorField(c, 'author').login; return rec.takeoverCount === 0 && (!actor || !l || l.toLowerCase() === actor); }) ?? null;
  const fallbackTtl = leaseTtlMs ?? DEFAULT_LEASE_TTL, linkTtl = rec => { const v = own(rec, 'leaseTtlMs'); return Number.isFinite(v) && v > 0 ? v : fallbackTtl; };
  const orphanTtl = linkTtl(actor ? gen0?.rec : null), orphan = activeOf(epoch, null, 0, nowMs, orphanTtl), gen0Srv = gen0 ? parseMs(own(gen0.c, 'created_at')) : Number.NaN;
  const orphanGen1 = gen0 && matched.find(e => e.rec.takeoverCount === 1 && e.rec.supersedesCommentId === null && cmpId(e.id, gen0.id) < 0 && canTakeover(orphan, e, orphanTtl, nowMs, gen0Srv));
  let active = orphanGen1 ? activeOf(epoch, orphanGen1, 1, nowMs, linkTtl(orphanGen1.rec)) : activeOf(epoch, gen0, 0, nowMs, linkTtl(gen0?.rec));
  for (let gen = orphanGen1 ? 2 : 1; ; gen += 1) {
    const stepTtl = linkTtl(active.record), next = matched.find(e => e.rec.takeoverCount === gen && (active.commentId !== null ? (cmpId(e.id, active.commentId) > 0 && sameId(e.rec.supersedesCommentId, active.commentId)) : e.rec.supersedesCommentId === null) && canTakeover(active, e, stepTtl, nowMs));
    if (!next) break;
    active = activeOf(epoch, next, gen, nowMs, linkTtl(next.rec));
  }
  const effTtl = linkTtl(active.record);
  return { ...active, leaseTtlMs: effTtl, stale: active.released || (Number.isFinite(active.lastSeenMs) && nowMs - active.lastSeenMs >= effTtl) };
}
async function readLiveClaim({ owner, repo, issueNumber, leaseTtlMs, nowMs, trustedUsers = [], ghApi }) {
  const base = `repos/${owner}/${repo}/issues/${issueNumber}`, [timeline, raw] = await Promise.all([listPages(ghApi, `${base}/timeline`), listPages(ghApi, `${base}/comments`)]);
  return resolveActiveClaim({ owner, repo, issueNumber, timeline, comments: (await filterTrustedComments({ owner, repo, comments: raw, trustedUsers, ghApi })).trustedComments, leaseTtlMs, nowMs });
}
export async function claimIssue(opts = {}) {
  const { owner, repo, issueNumber, coordinatorId, machine, leaseTtlMs = DEFAULT_LEASE_TTL, maxTakeovers = 3, now = Date.now, trustedUsers = [], ghApi } = ownOpts(opts);
  if (!validLease(owner, repo, leaseTtlMs, trustedUsers) || !posInt(issueNumber) || !Number.isSafeInteger(maxTakeovers) || maxTakeovers < 0) fail('Invalid claimIssue arguments', 'invalid_input');
  const nowMs = resolveNow(now), safeCoord = sanitizeIdent(coordinatorId, 'coordinatorId'), safeMachine = sanitizeIdent(machine, 'machine'), base = `repos/${owner}/${repo}/issues/${issueNumber}`;
  const res = (claimed, o, labelEventId, commentId, takeoverCount, reason, supersedesCommentId = null, claimRecord = null) => ({ claimed, owner: o, labelEventId, commentId, takeoverCount, supersedesCommentId, claimRecord, reason });
  const pre = await readLiveClaim({ owner, repo, issueNumber, leaseTtlMs, nowMs, trustedUsers, ghApi });
  if (pre && !pre.stale) { const owned = !pre.orphan && pre.coordinatorId === safeCoord; return res(owned, pre.coordinatorId, pre.labelEventId, pre.commentId, pre.takeoverCount, owned ? 'already-owned' : 'already-claimed', pre.record?.supersedesCommentId ?? null, owned && pre.record ? { ...pre.record } : null); }
  if (pre?.stale && pre.takeoverCount >= maxTakeovers) return res(false, pre.coordinatorId, pre.labelEventId, pre.commentId, pre.takeoverCount, 'max-takeovers-exceeded', pre.record?.supersedesCommentId ?? null, null);
  let nextTakeover = pre?.stale ? pre.takeoverCount + 1 : 0, supersedes = pre?.stale ? (pre.commentId ?? null) : null, isTakeover = Boolean(pre?.stale);
  await callGhRest(ghApi, 'POST', `${base}/labels`, { labels: [CLAIM_LABEL] });
  const epoch = findCurrentEpoch(await listPages(ghApi, `${base}/timeline`)), epId = own(epoch, 'id');
  if (!epoch) return res(false, null, null, null, 0, 'no-label-event');
  if (isTakeover && !sameId(epId, pre.labelEventId)) { nextTakeover = 0; supersedes = null; isTakeover = false; }
  const iso = new Date(nowMs).toISOString(), record = makeClaimRecord({ repository: `${owner}/${repo}`, issueNumber, coordinatorId: safeCoord, machine: safeMachine, claimedAt: iso, lastSeen: iso, staleGaps: [], leaseTtlMs, labelEventId: epId, takeoverCount: nextTakeover, supersedesCommentId: supersedes });
  const myCommentId = own(await callGhRest(ghApi, 'POST', `${base}/comments`, { body: formatClaimComment(record) }), 'id') ?? null;
  if (!validCommentId(myCommentId)) fail('Claim comment creation returned invalid id', 'invalid_response');
  const active = await readLiveClaim({ owner, repo, issueNumber, leaseTtlMs, nowMs, trustedUsers, ghApi });
  if (active && sameId(active.commentId, myCommentId) && sameId(active.labelEventId, epId)) return res(true, safeCoord, epId, myCommentId, nextTakeover, isTakeover ? 'takeover' : 'claimed', record.supersedesCommentId, { ...(active.record ?? record) });
  await ignore404(() => callGhRest(ghApi, 'DELETE', `repos/${owner}/${repo}/issues/comments/${myCommentId}`));
  return res(false, active?.coordinatorId ?? null, active?.labelEventId ?? epId, active?.commentId ?? null, active?.takeoverCount ?? 0, 'lost-race', active?.record?.supersedesCommentId ?? null, null);
}
export async function heartbeatClaim(opts = {}) {
  const { owner, repo, commentId, claimRecord, leaseTtlMs: optTtl, now = Date.now, trustedUsers = [], ghApi } = ownOpts(opts);
  if (!validLease(owner, repo, optTtl === undefined ? DEFAULT_LEASE_TTL : optTtl, trustedUsers) || !validCommentId(commentId) || !isPlainObj(claimRecord)) fail('Invalid heartbeat arguments', 'invalid_input');
  const g = k => own(claimRecord, k), nowMs = resolveNow(now), tc = g('takeoverCount') ?? 0, issueNum = g('issueNumber'), recRepo = g('repository'), released = g('released'), prevLastRaw = g('lastSeen'), recTtl = g('leaseTtlMs'), labelEventId = g('labelEventId');
  if (!posInt(issueNum) || (recRepo !== undefined && (typeof recRepo !== 'string' || !sameRepo(recRepo, `${owner}/${repo}`))) || (released !== undefined && released !== false) || !Number.isFinite(parseMs(g('claimedAt'))) || (prevLastRaw !== undefined && !Number.isFinite(parseMs(prevLastRaw)))
    || parseGaps(g('staleGaps')) === false || (recTtl !== undefined && (!Number.isFinite(recTtl) || recTtl <= 0)) || !validEventId(labelEventId) || !Number.isSafeInteger(tc) || tc < 0 || !supOk(tc, g('supersedesCommentId'), true)) fail('Invalid claimRecord fields', 'invalid_input');
  const safeCoord = sanitizeIdent(g('coordinatorId'), 'coordinatorId'), safeMachine = sanitizeIdent(g('machine'), 'machine'), deny = (reason, o = null) => ({ updated: false, commentId, owner: o, lastSeen: null, record: null, claimRecord: null, reason });
  const active = await readLiveClaim({ owner, repo, issueNumber: issueNum, leaseTtlMs: optTtl, nowMs, trustedUsers, ghApi });
  if (!active) return deny('not-claimed');
  if (active.orphan || active.released || active.coordinatorId !== safeCoord || active.takeoverCount !== tc || !sameId(active.labelEventId, labelEventId) || !sameId(active.commentId, commentId)) return deny('not-owner', active.coordinatorId);
  const srvRec = active.record, effTtl = active.leaseTtlMs, rawPrev = parseMs(srvRec.lastSeen);
  const prevMs = Number.isFinite(active.srvU) ? (rawPrev <= active.srvU + fSkewOf(effTtl) ? rawPrev : active.srvU) : (rawPrev <= nowMs + effTtl ? rawPrev : active.lastSeenMs), effMs = Number.isFinite(prevMs) ? Math.max(nowMs, prevMs) : nowMs, lastSeen = new Date(effMs).toISOString();
  const prevGaps = (Number.isFinite(active.srvU) ? active.staleGaps.filter(([s, e]) => e - s >= effTtl) : (parseGaps(own(srvRec, 'staleGaps')) || [])).map(([s, e]) => [new Date(s).toISOString(), new Date(e).toISOString()]);
  const staleGaps = (Number.isFinite(prevMs) && effMs - prevMs >= effTtl ? [...prevGaps, [new Date(prevMs).toISOString(), lastSeen]] : prevGaps).slice(-MAX_STALE_GAPS);
  const record = makeClaimRecord({ repository: `${owner}/${repo}`, issueNumber: issueNum, coordinatorId: safeCoord, machine: safeMachine, claimedAt: srvRec.claimedAt, lastSeen, staleGaps, leaseTtlMs: effTtl, labelEventId: active.labelEventId, takeoverCount: active.takeoverCount, supersedesCommentId: srvRec.supersedesCommentId });
  await callGhRest(ghApi, 'PATCH', `repos/${owner}/${repo}/issues/comments/${commentId}`, { body: formatClaimComment(record) });
  return { updated: true, commentId, owner: safeCoord, lastSeen, record, claimRecord: { ...record }, reason: 'updated' };
}
export async function releaseClaim(opts = {}) {
  const { owner, repo, issueNumber, coordinatorId, labelEventId, commentId, leaseTtlMs, now = Date.now, trustedUsers = [], ghApi } = ownOpts(opts);
  if (!validLease(owner, repo, leaseTtlMs === undefined ? DEFAULT_LEASE_TTL : leaseTtlMs, trustedUsers) || !posInt(issueNumber) || (labelEventId != null && !validEventId(labelEventId)) || (commentId != null && !validCommentId(commentId))) fail('Invalid releaseClaim arguments', 'invalid_input');
  const nowMs = resolveNow(now), safeCoord = sanitizeIdent(coordinatorId, 'coordinatorId'), out = (released, reason, a = null) => ({ released, owner: a?.coordinatorId ?? null, labelEventId: a?.labelEventId ?? null, commentId: a?.commentId ?? null, reason });
  const active = await readLiveClaim({ owner, repo, issueNumber, leaseTtlMs, nowMs, trustedUsers, ghApi });
  if (!active) return out(false, 'not-claimed');
  if (active.orphan || active.coordinatorId !== safeCoord || (labelEventId != null && !sameId(active.labelEventId, labelEventId)) || (commentId != null && !sameId(active.commentId, commentId))) return out(false, 'not-owner', active);
  await ignore404(() => callGhRest(ghApi, 'DELETE', `repos/${owner}/${repo}/issues/${issueNumber}/labels/${encodeURIComponent(CLAIM_LABEL)}`));
  if (active.commentId !== null && active.record) await ignore404(() => callGhRest(ghApi, 'PATCH', `repos/${owner}/${repo}/issues/comments/${active.commentId}`, { body: formatClaimComment({ ...active.record, lastSeen: new Date(Math.max(nowMs, Number.isFinite(active.lastSeenMs) ? active.lastSeenMs : nowMs)).toISOString(), released: true }) }));
  return out(true, 'released', { ...active, coordinatorId: safeCoord });
}

const sameSnap = (a, b) => a.ino === b.ino && a.dev === b.dev && a.raw === b.raw, tryUnlink = p => { try { unlinkSync(p); } catch {} };
const openNoFollow = (p, flags, mode, miss) => { try { return openSync(p, flags, mode); } catch (e) { const c = own(e, 'code'); if (c === miss) return null; if (c === 'ELOOP') fail(`Symlink rejected at ${p}`, 'symlink_rejected', e); throw e; } };
const writeExcl = (p, payload) => { const fd = openNoFollow(p, EXCL_FLAGS, 0o600, 'EEXIST'); if (fd === null) return null; try { writeFileSync(fd, payload, 'utf8'); fsyncSync(fd); const st = fstatSync(fd); return { ino: st.ino, dev: st.dev }; } finally { closeSync(fd); } };
function readLockSnapshot(p) {
  const fd = openNoFollow(p, fsConst.O_RDONLY | (fsConst.O_NOFOLLOW || 0) | (fsConst.O_NONBLOCK || 0), 0, 'ENOENT'); if (fd === null) return null;
  try {
    const st = fstatSync(fd), buf = Buffer.alloc(4097); let len = 0, parsed = null; if (!st.isFile()) fail(`Non-file lock path ${p}`, 'invalid_lock_path');
    while (len < 4097) { const n = readSync(fd, buf, len, 4097 - len, len); if (n <= 0) break; len += n; }
    const raw = buf.toString('utf8', 0, len);
    if (len > 0 && len <= 4096) try { const o = JSON.parse(raw), pid = own(o, 'pid'), token = own(o, 'token'), createdAt = own(o, 'createdAt'); if (isPlainObj(o) && posInt(pid) && typeof token === 'string' && token.length >= 8 && token.length <= 128 && !hasCtrl(token) && Number.isFinite(createdAt)) parsed = { pid, token, createdAt }; } catch {}
    return { raw, ino: st.ino, dev: st.dev, parsed };
  } finally { closeSync(fd); }
}
function publishLock(lockPath, payload) {
  const tmpPath = `${lockPath}.${process.pid}.${randomUUID()}.tmp`, st = writeExcl(tmpPath, payload); if (!st) return null;
  try { linkSync(tmpPath, lockPath); return st; } catch (e) { const c = own(e, 'code'); return c === 'EEXIST' ? null : (c === 'EXDEV' || c === 'ENOTSUP' || c === 'EPERM' ? writeExcl(lockPath, payload) : (() => { throw e; })()); } finally { tryUnlink(tmpPath); }
}
const probePid = (p, k) => { if (!posInt(p)) return 'dead'; try { (k ?? process.kill)(p, 0); return 'alive'; } catch (e) { const c = own(e, 'code'); return c === 'EPERM' ? 'eperm' : (c === 'ESRCH' || e instanceof RangeError ? 'dead' : 'alive'); } };
const isLockStale = (snap, nowMs, ttlMs, k) => !snap.parsed || probePid(snap.parsed.pid, k) === 'dead' || nowMs - snap.parsed.createdAt >= ttlMs;
function assertSafeDir(lockPath, create = false) {
  const dir = dirname(lockPath); let st;
  try { st = lstatSync(dir); } catch (e) { if (!create || own(e, 'code') !== 'ENOENT') throw e; mkdirSync(dir, { recursive: true, mode: 0o700 }); st = lstatSync(dir); }
  if (st.isSymbolicLink() || !st.isDirectory()) fail('Lock directory must not be a symlink', 'symlink_rejected');
}
function withLockGuard(lockPath, nowMs, ttlMs, pid, killFn, fn) {
  const rp = `${lockPath}.reclaim`, tok = randomUUID(), gTtl = Math.min(ttlMs, 30_000), gp = JSON.stringify({ pid, token: tok, createdAt: nowMs });
  for (let i = 0; i < 2; i += 1) {
    if (publishLock(rp, gp)) { try { return { ran: true, value: fn() }; } finally { try { if (readLockSnapshot(rp)?.parsed?.token === tok) tryUnlink(rp); } catch {} } }
    const gSnap = readLockSnapshot(rp); if (!gSnap) continue; if (!isLockStale(gSnap, nowMs, gTtl, killFn)) return { ran: false };
    const gCur = readLockSnapshot(rp); if (gCur && sameSnap(gCur, gSnap)) tryUnlink(rp);
  }
  return { ran: false };
}
export function acquireLocalTickLock(opts = {}) {
  const { lockPath, ttlMs = 30 * 60 * 1000, now = Date.now, pid = process.pid, killFn } = ownOpts(opts);
  if (typeof lockPath !== 'string' || !lockPath || hasCtrl(lockPath) || lockPath.endsWith('/') || lockPath.endsWith('\\')) fail('Invalid lockPath', 'invalid_lock_path');
  if (!Number.isFinite(ttlMs) || ttlMs <= 0) fail('Invalid ttlMs', 'invalid_ttl'); if (!posInt(pid)) fail('Invalid pid', 'invalid_pid');
  const nowMs = resolveNow(now), token = randomUUID(), payload = JSON.stringify({ pid, token, createdAt: nowMs }); assertSafeDir(lockPath, true);
  const ok = (st, reason) => ({ acquired: true, lockPath, pid, token, createdAt: nowMs, ino: st.ino, dev: st.dev, reason }), busy = holder => ({ acquired: false, lockPath, pid: null, token: null, createdAt: null, ino: null, dev: null, holder, reason: 'locked' });
  for (let i = 0; i < 4; i += 1) {
    const st = publishLock(lockPath, payload); if (st) return ok(st, 'acquired');
    const snap = readLockSnapshot(lockPath); if (!snap) continue; if (!isLockStale(snap, nowMs, ttlMs, killFn)) return busy(snap.parsed);
    const g = withLockGuard(lockPath, nowMs, ttlMs, pid, killFn, () => {
      const cur = readLockSnapshot(lockPath); if (cur && (!sameSnap(cur, snap) || !isLockStale(cur, nowMs, ttlMs, killFn))) return null;
      if (cur) tryUnlink(lockPath); const st2 = publishLock(lockPath, payload); return st2 ? ok(st2, 'reclaimed') : null;
    });
    if (g.ran && g.value) return g.value;
  }
  return busy(readLockSnapshot(lockPath)?.parsed ?? null);
}
export function releaseLocalTickLock(handle, opts = {}) {
  try {
    const h = ownOpts(handle), { now = Date.now, killFn } = ownOpts(opts), out = (released, reason) => ({ released, reason });
    if (h.acquired !== true || !nonEmptyText(h.lockPath) || !nonEmptyText(h.token) || !posInt(h.pid)) return out(false, 'not_acquired');
    for (let i = 0; i < 4; i += 1) {
      assertSafeDir(h.lockPath, false);
      const g = withLockGuard(h.lockPath, resolveNow(now), 30_000, h.pid, killFn, () => {
        const cur = readLockSnapshot(h.lockPath); if (!cur) return out(false, 'already_released');
        if (cur.parsed?.pid !== h.pid || cur.parsed?.token !== h.token || (h.ino !== undefined && cur.ino !== h.ino) || (h.dev !== undefined && cur.dev !== h.dev)) return out(false, 'owner_mismatch');
        try { unlinkSync(h.lockPath); } catch (e) { if (own(e, 'code') !== 'ENOENT') throw e; } return out(true, 'released');
      });
      if (g.ran) return g.value; if (i < 3) try { Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2); } catch {}
    }
    return out(false, 'guard_busy');
  } catch (e) { const c = own(e, 'code'); return { released: false, reason: c === 'ENOENT' ? 'already_released' : (c === 'symlink_rejected' ? 'symlink_rejected' : 'release_error') }; }
}

export async function fetchBlockedBy(opts = {}) {
  const { owner, repo, issueNumber, ghGraphql } = ownOpts(opts), deny = (reason, openBlockers = [], truncated = false) => ({ blocked: true, openBlockers, truncated, reason });
  if (!validRepo(owner, repo) || !posInt(issueNumber)) return deny('invalid-input');
  const gql = await callGhGraphql(ghGraphql, BLOCKED_BY_QUERY, { owner, repo, number: issueNumber }, `${owner}/${repo}`); if (!gql.ok) return deny(gql.reason);
  const b = ownAt(gql.data, 'repository', 'issue', 'blockedBy'); if (!isPlainObj(b)) return deny('missing-issue-data');
  const nodes = own(b, 'nodes'), hasNext = ownAt(b, 'pageInfo', 'hasNextPage'), open = [];
  if (!Array.isArray(nodes) || typeof hasNext !== 'boolean') return deny('malformed-response');
  for (const n of ownItems(nodes)) {
    const id = own(n, 'id'), num = own(n, 'number'), state = own(n, 'state');
    if (!isPlainObj(n) || !nonEmptyText(id) || !posInt(num) || (state !== 'OPEN' && state !== 'CLOSED')) return deny('malformed-blocker-node', open, hasNext);
    if (state === 'OPEN') open.push({ id, number: num, state });
  }
  return hasNext ? deny('truncated', open, true) : (open.length ? deny('open-blockers', open, false) : { blocked: false, openBlockers: [], truncated: false, reason: 'clear' });
}
const normNode = v => (Number.isSafeInteger(v) ? v : (nonEmptyText(v) ? v.trim() : (() => { throw new TypeError('Invalid dependency graph node'); })()));
const cmpNode = (a, b) => (typeof a === typeof b ? (typeof a === 'number' ? a - b : cmpLex(a, b)) : (typeof a === 'number' ? -1 : 1));
const cmpCycle = (a, b) => { for (let i = 0; i < Math.min(a.length, b.length); i += 1) { const d = cmpNode(a[i], b[i]); if (d) return d; } return a.length - b.length; };
export function detectDependencyCycles(edges = []) {
  if (!Array.isArray(edges)) throw new TypeError('edges must be an array');
  const adj = new Map(), ensure = n => adj.get(n) ?? adj.set(n, new Set()).get(n);
  for (const e of ownItems(edges)) {
    const pairs = isPlainObj(e) ? EDGE_KEYS.filter(([a, b]) => Object.hasOwn(e, a) && Object.hasOwn(e, b) && (e[a] !== undefined || e[b] !== undefined)) : null;
    if (pairs ? pairs.length === 0 : !(Array.isArray(e) && e.length === 2)) throw new TypeError('Malformed dependency edge');
    for (const pair of pairs ?? [null]) {
      const src = pair ? e[pair[0]] : own(e, 0), raw = pair ? e[pair[1]] : own(e, 1), set = ensure(normNode(src));
      for (const rawT of pair && (pair[1] === 'blockedBy' || pair[1] === 'blocked_by') && Array.isArray(raw) ? ownItems(raw) : [raw]) { const v = normNode(rawT); ensure(v); set.add(v); }
    }
  }
  const nodes = Array.from(adj.keys()).sort(cmpNode), sortedAdj = new Map(nodes.map(n => [n, Array.from(adj.get(n)).sort(cmpNode)])), color = new Map(), seen = new Set(), cycles = [];
  for (const start of nodes) {
    if (color.get(start)) continue;
    const stack = [{ node: start, idx: 0 }], path = [start], pathIdx = new Map([[start, 0]]); color.set(start, 1);
    while (stack.length > 0) {
      const top = stack[stack.length - 1], nexts = sortedAdj.get(top.node);
      if (top.idx >= nexts.length) { stack.pop(); path.pop(); pathIdx.delete(top.node); color.set(top.node, 2); continue; }
      const next = nexts[top.idx++], c = color.get(next) ?? 0;
      if (c === 0) { color.set(next, 1); pathIdx.set(next, path.length); path.push(next); stack.push({ node: next, idx: 0 }); }
      else if (c === 1) {
        const body = path.slice(pathIdx.get(next)); let minI = 0;
        for (let i = 1; i < body.length; i += 1) if (cmpNode(body[i], body[minI]) < 0) minI = i;
        const rot = body.slice(minI).concat(body.slice(0, minI), [body[minI]]), sig = JSON.stringify(rot); if (!seen.has(sig)) { seen.add(sig); cycles.push(rot); }
      }
    }
  }
  return { hasCycle: cycles.length > 0, cycles: cycles.sort(cmpCycle) };
}
export async function linkBlockedBy(opts = {}) {
  const { owner, repo, issueId, blockingIssueId, issueNumber, blockingIssueNumber, existingEdges = [], ghGraphql } = ownOpts(opts), deny = (reason, cycles = []) => ({ linked: false, reason, cycles });
  if (!nonEmptyText(issueId) || !nonEmptyText(blockingIssueId) || !Array.isArray(existingEdges) || ((owner !== undefined || repo !== undefined) && !validRepo(owner, repo)) || ((issueNumber !== undefined || blockingIssueNumber !== undefined) && (!posInt(issueNumber) || !posInt(blockingIssueNumber)))) return deny('invalid-input');
  const id = issueId.trim(), blkId = blockingIssueId.trim(), baseEdges = ownItems(existingEdges);
  if (id === blkId || (issueNumber !== undefined && issueNumber === blockingIssueNumber)) return deny('self-loop', [id === blkId ? [id, id] : [issueNumber, issueNumber]]);
  try { for (const edge of issueNumber !== undefined ? [[id, blkId], [issueNumber, blockingIssueNumber]] : [[id, blkId]]) { const c = detectDependencyCycles([...baseEdges, edge]); if (c.hasCycle) return deny('cycle-detected', c.cycles); } } catch { return deny('invalid-input'); }
  const gql = await callGhGraphql(ghGraphql, ADD_BLOCKED_BY_MUTATION, { issueId: id, blockingIssueId: blkId }, owner && repo ? `${owner}/${repo}` : undefined); if (!gql.ok) return deny(gql.reason);
  const p = ownAt(gql.data, 'addBlockedBy'), iss = own(p, 'issue'), blk = own(p, 'blockingIssue');
  return isPlainObj(iss) && nonEmptyText(own(iss, 'id')) && isPlainObj(blk) && nonEmptyText(own(blk, 'id')) ? { linked: true, issue: iss, blockingIssue: blk, reason: 'linked' } : deny('malformed-response');
}
export function resolveBundleClaim(opts = {}) {
  const { issueNumber, bundles = [], openIssues = [] } = ownOpts(opts), out = (skip, parentIssue = null, bundledChildren = []) => ({ skipAsBundledChild: skip, parentIssue, bundledChildren });
  if (!posInt(issueNumber)) return out(false);
  const openSet = new Set(), openParentOf = new Map(), openList = Array.isArray(openIssues) ? ownItems(openIssues) : (openIssues && typeof openIssues === 'object' && !isPlainObj(openIssues) && typeof openIssues[Symbol.iterator] === 'function' && openIssues[Symbol.iterator] !== own(Object.prototype, Symbol.iterator) ? openIssues : []);
  for (const it of openList) { const num = own(it, 'number'), st = own(it, 'state'); if (posInt(it)) openSet.add(it); else if (isPlainObj(it) && posInt(num) && (st === undefined || String(st).toLowerCase() === 'open')) openSet.add(num); }
  for (const b of Array.isArray(bundles) ? ownItems(bundles) : []) {
    const p = own(b, 'parent'), ch = own(b, 'children'); if (!isPlainObj(b) || !posInt(p) || !Array.isArray(ch) || !openSet.has(p)) continue;
    for (const c of ownItems(ch)) if (posInt(c) && c !== p && !openParentOf.has(c)) openParentOf.set(c, p);
  }
  if (openParentOf.has(issueNumber)) {
    const seen = new Set(); let cur = issueNumber; while (cur !== undefined && !seen.has(cur)) { seen.add(cur); cur = openParentOf.get(cur); }
    if (cur !== issueNumber || [...seen].some(n => n < cur)) return out(true, openParentOf.get(issueNumber));
  }
  const kids = [...openParentOf].filter(([c, p]) => p === issueNumber && openSet.has(c)).map(([c]) => c);
  return kids.length > 0 ? out(false, issueNumber, kids) : out(false);
}
