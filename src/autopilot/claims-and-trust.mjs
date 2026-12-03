// Prompt: prompts/autopilot/claims-and-trust.prompt.md

import { execFile, execFileSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import * as nativeFs from 'node:fs';
import { closeSync, constants as fsConst, fstatSync, fsyncSync, linkSync, lstatSync, mkdirSync, openSync, readSync, unlinkSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { githubOriginRepository } from '../shared/github-repo.mjs';
import { assertSafePrivateDir, readJsonObjectQuiet, writeAtomicPrivate } from '../shared/atomic-fs.mjs';
import { autopilotStateRoot, shortHash } from '../shared/state-dir.mjs';
import { githubReply, nativeGithubCounter } from '../github-calls.mjs';

const LOGIN_RE = /^[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}$/, REPO_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$/;
const ORIGIN_PREFIXES = ['https://github.com/', 'ssh://git@github.com/', 'git@github.com:'];
const EXCL_FLAGS = fsConst.O_CREAT | fsConst.O_EXCL | fsConst.O_WRONLY | (fsConst.O_NOFOLLOW || 0);
const EDGE_KEYS = [['from', 'to'], ['issue', 'blockedBy'], ['issue', 'blocked_by'], ['issueNumber', 'blockingIssueNumber'], ['issueId', 'blockingIssueId'], ['dependent', 'blocker']];
const BLOCKED_BY_QUERY = 'query($owner: String!, $repo: String!, $number: Int!) { repository(owner: $owner, name: $repo) { issue(number: $number) { blockedBy(first: 100) { nodes { id number state } pageInfo { hasNextPage } } } } }';
const ADD_BLOCKED_BY_MUTATION = 'mutation($issueId: ID!, $blockingIssueId: ID!) { addBlockedBy(input: { issueId: $issueId, blockingIssueId: $blockingIssueId }) { issue { id number } blockingIssue { id number } } }';

const fail = (msg, code, cause) => { throw Object.assign(new Error(msg, cause !== undefined ? { cause } : undefined), { code }); };
const own = (o, k) => (o && typeof o === 'object' && Object.hasOwn(o, k) ? o[k] : undefined);
const ownOpts = o => (o && typeof o === 'object' ? Object.assign(Object.create(null), o) : Object.create(null));
const ownItems = a => { const out = []; for (let i = 0; i < a.length; i += 1) out.push(own(a, i)); return out; };
const isPlainObj = v => v !== null && typeof v === 'object' && !Array.isArray(v) && (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);
const ownAt = (o, ...ks) => { let v = o; for (const k of ks) { if (!isPlainObj(v)) return undefined; v = own(v, k); } return v; };
const errStatus = e => own(e, 'status') ?? own(e, 'statusCode'), posInt = v => Number.isSafeInteger(v) && v > 0, cmpLex = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
const validRepo = (o, r) => typeof o === 'string' && LOGIN_RE.test(o) && typeof r === 'string' && REPO_RE.test(r);
const badCode = (s, fn) => { for (let i = 0; i < s.length; i += 1) if (fn(s.charCodeAt(i))) return true; return false; };
const hasCtrl = s => badCode(s, c => c < 0x20 || c === 0x7f), isPrintAscii = s => s.length > 0 && !badCode(s, c => c < 0x21 || c > 0x7e);
const nonEmptyText = v => typeof v === 'string' && v.trim().length > 0 && !hasCtrl(v);
const resolveNow = (now = Date.now) => { const t = typeof now === 'function' ? now() : now; return Number.isFinite(t) && Math.abs(t) <= 8.64e15 ? t : fail('Invalid clock timestamp', 'invalid_time'); };
const stripInterimHttp = text => { let s = String(text ?? ''); while (/^HTTP\/\S+\s+1\d\d\b/.test(s)) { const m = /\r?\n\r?\n/.exec(s), rest = m ? s.slice(m.index + m[0].length) : ''; if (!/^HTTP\/\S+\s+\d{3}\b/.test(rest)) break; s = rest; } return s; };
const extractHeader = (text, name) => { const idx = text.search(/\r?\n\r?\n/); const hdrs = idx >= 0 ? text.slice(0, idx) : text; const m = new RegExp(`^${name}:\\s*(.+)$`, 'im').exec(hdrs); return m ? m[1].trim() : null; };
const actorField = (o, k) => { const v = own(o, k); if (v == null) return { present: false, login: null }; const l = typeof v === 'object' && !Array.isArray(v) ? own(v, 'login') : undefined; return { present: true, login: typeof l === 'string' && l.length > 0 ? l : null }; };

export function createGhApi(rawCfg = {}) {
  const { purpose = 'claims', env, stateRoot, timeout = 15_000, repository: defRepo, fs = nativeFs } = ownOpts(rawCfg);
  const envOpt = env !== undefined ? { env } : {};
  const etagDir = join(stateRoot ?? autopilotStateRoot({ env }), 'etag-cache');
  const countedExec = nativeGithubCounter((file, args, rawOpts = {}) => new Promise((res, rej) => {
    const { input, ...opts } = ownOpts(rawOpts);
    const child = execFile(file, args, { encoding: 'utf8', shell: false, timeout, maxBuffer: 8 * 1024 * 1024, ...envOpt, ...opts }, (err, stdout, stderr) => (err ? rej(Object.assign(err, { stdout, stderr })) : res({ stdout, stderr })));
    if (input !== undefined) { child.stdin.on('error', () => {}); child.stdin.end(input); }
  }), { purpose, ...envOpt, ...(stateRoot !== undefined ? { stateRoot } : {}) });

  return async (rawOpts = {}) => {
    const { method = 'GET', path, endpoint, body, repository, useEtag = false } = ownOpts(rawOpts);
    const clean = String(path ?? endpoint ?? '').replace(/^\/+/, ''), repoOpt = repository ?? defRepo;
    const isGet = String(method).toUpperCase() === 'GET' && useEtag;
    const cacheFile = isGet ? join(etagDir, `${shortHash(`${repoOpt || ''}:${clean}`)}.json`) : null;
    const cached = cacheFile ? readJsonObjectQuiet(fs, cacheFile) : null;
    const headers = ['-H', 'Accept: application/vnd.github+json'];
    if (isGet && typeof cached?.etag === 'string' && cached.etag) headers.push('-H', `If-None-Match: ${cached.etag}`);
    try {
      const out = await countedExec('gh', ['api', '--include', '--method', method, clean, ...headers, ...(body !== undefined ? ['--input', '-'] : [])], { ...(body !== undefined ? { input: JSON.stringify(body) } : {}), ...(repoOpt ? { repository: repoOpt } : {}) });
      const text = stripInterimHttp(out.stdout), r = githubReply(text);
      if (r && !/\r?\n\r?\n/.test(text)) fail('Truncated HTTP response headers', 'invalid_response');
      if (r && r.status === 304 && cached) return { status: 304, notModified: true, etag: cached.etag, data: cached.data };
      const data = r ? (r.status === 204 || !r.body ? null : r.body) : (text.trim() ? JSON.parse(text) : null);
      const etag = r ? extractHeader(text, 'etag') : null;
      if (cacheFile && etag && r?.status >= 200 && r?.status < 300) {
        try { assertSafePrivateDir(fs, etagDir, { label: 'Autopilot ETag cache' }); writeAtomicPrivate(fs, cacheFile, `${JSON.stringify({ etag, data })}\n`); } catch {}
      }
      return r ? { status: r.status, notModified: false, ...(etag ? { etag } : {}), data } : data;
    } catch (e) {
      const status = githubReply(stripInterimHttp(own(e, 'stdout')))?.status ?? (Number(/\bHTTP ([0-9]{3})\b/.exec(String(own(e, 'stderr') ?? ''))?.[1]) || null);
      if (status === 304 && cached) return { status: 304, notModified: true, etag: cached.etag, data: cached.data };
      throw Object.assign(e, { status });
    }
  };
}
const defaultGhApi = createGhApi({ purpose: 'claims' });

export function unwrapEnvelope(res) {
  if (!res || typeof res !== 'object' || Array.isArray(res)) return res;
  const ok = own(res, 'ok'), status = own(res, 'status'), data = own(res, 'data'), body = own(res, 'body'), p = data !== undefined ? data : body;
  if (typeof ok !== 'boolean' && typeof status !== 'number') return res;
  if (ok === false || (typeof status === 'number' && status !== 304 && (status < 200 || status >= 300))) throw Object.assign(new Error(`GitHub API HTTP ${status ?? 'error'}`), { status: status ?? null, data: data ?? body });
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

const normOrigin = t => { const lo = t.toLowerCase(), p = ORIGIN_PREFIXES.find(x => lo.startsWith(x)); return p ? p + t.slice(p.length) : null; };
export function resolvePinnedRepo(opts = {}) {
  const { cwd = process.cwd(), gitExec } = ownOpts(opts);
  if (typeof cwd !== 'string' || !cwd || hasCtrl(cwd)) fail('Invalid cwd', 'invalid_cwd');
  if (gitExec !== undefined && typeof gitExec !== 'function') fail('Invalid gitExec', 'invalid_git_exec');
  let raw;
  try { raw = (gitExec ?? ((args, o) => execFileSync('git', args, { ...o, encoding: 'utf8', shell: false, stdio: ['ignore', 'pipe', 'pipe'], maxBuffer: 2 * 1024 * 1024 })))(['remote', 'get-url', 'origin'], { cwd }); } catch (err) { fail('Unable to read git origin remote', 'origin_remote_unavailable', err); }
  const t = typeof raw === 'string' ? raw.trim() : '', b = isPrintAscii(t) && !/[\\?%#]/.test(t) && !/(?:^|[/:])\.\.?(?:\/|$)/.test(t) && !/\.git\/+$/i.test(t) ? normOrigin(t) : null;
  const full = b ? githubOriginRepository(b.endsWith('/') ? b.slice(0, -1) : b) : null, [owner, repo] = full ? full.split('/') : [];
  if (!full || !validRepo(owner, repo) || repo.toLowerCase().endsWith('.git')) fail('Origin remote is not a valid GitHub repository URL', 'invalid_pinned_repo');
  return { owner, repo, fullName: `${owner}/${repo}` };
}

export async function isTrustedCollaborator(opts = {}) {
  const { owner, repo, login, trustedUsers = [], ghApi } = ownOpts(opts), deny = (reason, permission = null) => ({ trusted: false, permission, reason });
  if (!validRepo(owner, repo)) return deny('invalid_repo');
  if (typeof login !== 'string' || !LOGIN_RE.test(login)) return deny('invalid_login');
  if (!Array.isArray(trustedUsers)) return deny('invalid_trusted_users');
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

export function acquireLocalTickLock(opts = {}) {
  const { lockPath, ttlMs = 30 * 60 * 1000, now = Date.now, pid = process.pid, killFn } = ownOpts(opts);
  if (typeof lockPath !== 'string' || !lockPath || hasCtrl(lockPath) || lockPath.endsWith('/') || lockPath.endsWith('\\')) fail('Invalid lockPath', 'invalid_lock_path');
  if (!Number.isFinite(ttlMs) || ttlMs <= 0) fail('Invalid ttlMs', 'invalid_ttl'); if (!posInt(pid)) fail('Invalid pid', 'invalid_pid');
  const nowMs = resolveNow(now), token = randomUUID(), payload = JSON.stringify({ pid, token, createdAt: nowMs }); assertSafeDir(lockPath, true);
  const ok = (st, reason) => ({ acquired: true, lockPath, pid, token, createdAt: nowMs, ino: st.ino, dev: st.dev, reason }), busy = holder => ({ acquired: false, lockPath, pid: null, token: null, createdAt: null, ino: null, dev: null, holder, reason: 'locked' });
  for (let i = 0; i < 4; i += 1) {
    const st = publishLock(lockPath, payload); if (st) return ok(st, 'acquired');
    const snap = readLockSnapshot(lockPath); if (!snap) continue;
    if (!isLockStale(snap, nowMs, ttlMs, killFn)) return busy(snap.parsed);
    const cur = readLockSnapshot(lockPath);
    if (cur && sameSnap(cur, snap) && isLockStale(cur, nowMs, ttlMs, killFn)) { tryUnlink(lockPath); const st2 = publishLock(lockPath, payload); if (st2) return ok(st2, 'reclaimed'); }
  }
  return busy(readLockSnapshot(lockPath)?.parsed ?? null);
}

export function releaseLocalTickLock(handle) {
  try {
    const h = ownOpts(handle), out = (released, reason) => ({ released, reason });
    if (h.acquired !== true || !nonEmptyText(h.lockPath) || !nonEmptyText(h.token) || !posInt(h.pid)) return out(false, 'not_acquired');
    assertSafeDir(h.lockPath, false);
    const cur = readLockSnapshot(h.lockPath); if (!cur) return out(false, 'already_released');
    if (cur.parsed?.pid !== h.pid || cur.parsed?.token !== h.token || (h.ino !== undefined && cur.ino !== h.ino) || (h.dev !== undefined && cur.dev !== h.dev)) return out(false, 'owner_mismatch');
    try { unlinkSync(h.lockPath); } catch (e) { if (own(e, 'code') !== 'ENOENT') throw e; }
    return out(true, 'released');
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
  const openSet = new Set(), openParentOf = new Map(), openList = Array.isArray(openIssues) ? ownItems(openIssues) : (openIssues && typeof openIssues[Symbol.iterator] === 'function' ? [...openIssues] : []);
  for (const it of openList) { const num = own(it, 'number'), st = own(it, 'state'); if (posInt(it)) openSet.add(it); else if (isPlainObj(it) && posInt(num) && (st === undefined || String(st).toLowerCase() === 'open')) openSet.add(num); }
  for (const b of Array.isArray(bundles) ? ownItems(bundles) : []) {
    const p = own(b, 'parent'), ch = own(b, 'children');
    if (!posInt(p) || !Array.isArray(ch) || !openSet.has(p)) continue;
    const kids = [...new Set(ownItems(ch).filter(n => posInt(n) && n !== p && openSet.has(n)))];
    if (p === issueNumber) return out(false, p, kids);
    for (const k of kids) if (!openParentOf.has(k)) openParentOf.set(k, p);
  }
  return openParentOf.has(issueNumber) ? out(true, openParentOf.get(issueNumber), []) : out(false);
}
