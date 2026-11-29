import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join } from 'node:path';
import { githubLedger, githubStateRoot } from '../../src/github-calls.mjs';
import { acquireLocalTickLock, claimIssue, createGhApi, detectDependencyCycles, fetchBlockedBy, filterTrustedComments, heartbeatClaim, isTrustedCollaborator, linkBlockedBy, releaseClaim, releaseLocalTickLock, resolveBundleClaim, resolvePinnedRepo, unwrapEnvelope } from '../../src/autopilot/v2/claims-and-trust.mjs';

function makeTempDir(t, prefix = 'pdd-v2-m2-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}
function gitRun(cwd, args) {
  return execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
}
function createFakeGithubIssue({ owner = 'octo', repo = 'demo', issueNumber = 42, permissions = {}, initialTimeline = [], initialComments = [], startCommentId = 1000n, startEventId = 500n, now = Date.now, omitUpdatedAt = false, onMutation } = {}) {
  const timeline = [...initialTimeline], comments = [...initialComments], mutations = [];
  let nextCommentId = BigInt(startCommentId), nextEventId = BigInt(startEventId), hasLabel = false;
  const stamp = () => new Date(typeof now === 'function' ? now() : now).toISOString();
  for (const ev of timeline) if (ev.label?.name === 'pdd:working') hasLabel = ev.event === 'labeled';
  function makeGhApi(actorLogin = 'runner-bot') {
    return async ({ method = 'GET', path, body }) => {
      assert.equal(path.startsWith('/'), false, `REST path must omit leading slash: ${path}`);
      const [cleanPath, queryStr = ''] = path.split('?'), params = new URLSearchParams(queryStr), page = Number(params.get('page') || 1), perPage = Number(params.get('per_page') || 100);
      const permMatch = /^repos\/([^/]+)\/([^/]+)\/collaborators\/([^/]+)\/permission$/.exec(cleanPath);
      if (method === 'GET' && permMatch) {
        const login = permMatch[3].toLowerCase();
        if (!Object.hasOwn(permissions, login)) throw Object.assign(new Error('Not Found'), { status: 404 });
        return { permission: permissions[login], user: { login: permMatch[3] } };
      }
      if (method === 'GET' && cleanPath === `repos/${owner}/${repo}/issues/${issueNumber}/timeline`) return timeline.slice((page - 1) * perPage, page * perPage);
      if (method === 'GET' && cleanPath === `repos/${owner}/${repo}/issues/${issueNumber}/comments`) return comments.slice((page - 1) * perPage, page * perPage);
      if (method === 'POST' && cleanPath === `repos/${owner}/${repo}/issues/${issueNumber}/labels`) {
        mutations.push({ actorLogin, method, path: cleanPath, body });
        if (onMutation) await onMutation({ actorLogin, method, path: cleanPath, body, timeline, comments });
        if (Array.isArray(body?.labels) && body.labels.includes('pdd:working') && !hasLabel) {
          hasLabel = true;
          timeline.push({ id: (nextEventId++).toString(), event: 'labeled', label: { name: 'pdd:working' }, actor: { login: actorLogin }, created_at: stamp() });
        }
        return [{ name: 'pdd:working' }];
      }
      if (method === 'DELETE' && cleanPath === `repos/${owner}/${repo}/issues/${issueNumber}/labels/pdd%3Aworking`) {
        mutations.push({ actorLogin, method, path: cleanPath });
        if (onMutation) await onMutation({ actorLogin, method, path: cleanPath, timeline, comments });
        if (!hasLabel) throw Object.assign(new Error('Label does not exist'), { status: 404 });
        hasLabel = false;
        timeline.push({ id: (nextEventId++).toString(), event: 'unlabeled', label: { name: 'pdd:working' }, actor: { login: actorLogin }, created_at: stamp() });
        return [];
      }
      if (method === 'POST' && cleanPath === `repos/${owner}/${repo}/issues/${issueNumber}/comments`) {
        mutations.push({ actorLogin, method, path: cleanPath, body });
        if (onMutation) await onMutation({ actorLogin, method, path: cleanPath, body, timeline, comments });
        const id = (nextCommentId++).toString(), ts = stamp(), created = { id, body: body.body, user: { login: actorLogin }, created_at: ts, ...(omitUpdatedAt ? {} : { updated_at: ts }) };
        comments.push(created);
        return created;
      }
      const patchMatch = new RegExp(`^repos/${owner}/${repo}/issues/comments/(\\d+)$`).exec(cleanPath);
      if (method === 'PATCH' && patchMatch) {
        mutations.push({ actorLogin, method, path: cleanPath, body });
        if (onMutation) await onMutation({ actorLogin, method, path: cleanPath, body, timeline, comments });
        const target = comments.find(c => String(c.id) === patchMatch[1]);
        if (!target) throw Object.assign(new Error('Comment not found'), { status: 404 });
        target.body = body.body;
        if (!omitUpdatedAt) target.updated_at = stamp();
        return target;
      }
      if (method === 'DELETE' && patchMatch) {
        mutations.push({ actorLogin, method, path: cleanPath });
        const idx = comments.findIndex(c => String(c.id) === patchMatch[1]);
        if (idx < 0) throw Object.assign(new Error('Comment not found'), { status: 404 });
        comments.splice(idx, 1);
        return null;
      }
      throw new Error(`Unhandled fake GitHub API call: ${method} ${path}`);
    };
  }
  return { timeline, comments, mutations, makeGhApi, hasLabel: () => hasLabel };
}

// ---------------------------------------------------------------------------
// Suite 1: resolvePinnedRepo
// ---------------------------------------------------------------------------
test('resolvePinnedRepo normalizes valid GitHub origin remotes and ignores upstream', (t) => {
  const validCases = [
    ['https://github.com/Octo-Org/My_Repo.1.git\n', { owner: 'Octo-Org', repo: 'My_Repo.1', fullName: 'Octo-Org/My_Repo.1' }],
    ['https://GitHub.COM/octo/demo/', { owner: 'octo', repo: 'demo', fullName: 'octo/demo' }],
    ['git@github.com:octo/demo.git', { owner: 'octo', repo: 'demo', fullName: 'octo/demo' }],
    ['git@GitHub.com:Octo/Demo/', { owner: 'Octo', repo: 'Demo', fullName: 'Octo/Demo' }],
    ['ssh://git@github.com/octo/demo.git', { owner: 'octo', repo: 'demo', fullName: 'octo/demo' }],
    ['ssh://git@GitHub.COM/PromptDriven/pdd.git', { owner: 'PromptDriven', repo: 'pdd', fullName: 'PromptDriven/pdd' }],
    ['ssh://git@github.com/octo/demo/', { owner: 'octo', repo: 'demo', fullName: 'octo/demo' }],
  ];
  for (const [remote, expected] of validCases) {
    const calls = [];
    const res = resolvePinnedRepo({
      cwd: '/tmp/fake',
      gitExec: (args, opts) => { calls.push({ args, opts }); return remote; },
    });
    assert.deepEqual(res, expected, `failed on ${remote}`);
    assert.deepEqual(calls[0].args, ['remote', 'get-url', 'origin']);
  }

  // Real local git repo with BOTH origin (fork) and upstream (parent)
  const dir = makeTempDir(t, 'pdd-v2-pin-');
  gitRun(dir, ['init']);
  gitRun(dir, ['remote', 'add', 'origin', 'https://github.com/fork-user/fork-app.git']);
  gitRun(dir, ['remote', 'add', 'upstream', 'https://github.com/parent-org/parent-app.git']);
  assert.deepEqual(resolvePinnedRepo({ cwd: dir }), { owner: 'fork-user', repo: 'fork-app', fullName: 'fork-user/fork-app' });
});

test('resolvePinnedRepo rejects URL bypasses, non-GitHub remotes, and missing origin fail-closed', (t) => {
  const badRemotes = [
    'https://github.com/owner/evil/../repo',
    'https://github.com/owner\\repo',
    'https://github.com/ow\nner/re\tpo',
    'https://github.com/owner/repo?a=1',
    'https://github.com/owner/repo#frag',
    'https://user:pass@github.com/owner/repo',
    'https://github.com/owner/repo%2f..',
    'https://github.com/owner/repo//',
    'https://github.com/owner/..',
    'git@github.com:../repo',
    'http://github.com/owner/repo',
    'git://github.com/owner/repo',
    'https://gitlab.com/owner/repo',
    'https://github.com.evil.com/owner/repo',
    'ssh://git@github.com:22/owner/repo',
    '/local/bare.git',
    'https://github.com/bad_owner/repo',
    'https://github.com/bad--owner/repo',
    // Fix 5: Unicode IDNA confusables/ignorables, empty authority, explicit ports, malformed .git suffixes
    'https://github\u3002com/owner/repo',
    'https://github\uFF0Ecom/owner/repo',
    'https://github\uFF61com/owner/repo',
    'https://\uFF47\uFF49\uFF54\uFF48\uFF55\uFF42.com/owner/repo',
    'https://git\u00adhub.com/owner/repo',
    'https://git\u200bhub.com/owner/repo',
    'https://@github.com/owner/repo.git',
    'https://:@github.com/owner/repo.git',
    'https://github.com:443/owner/repo.git',
    'https://github.com/owner/repo.git.git',
    'https://github.com/owner/repo.GIT',
    'https://github.com/octo/demo.git/',
    '',
    '   ',
  ];
  for (const remote of badRemotes) {
    assert.throws(() => resolvePinnedRepo({ cwd: '/tmp/fake', gitExec: () => remote }), { code: 'invalid_pinned_repo' }, `must reject ${JSON.stringify(remote)}`);
  }

  assert.throws(() => resolvePinnedRepo({ cwd: '/tmp/fake', gitExec: () => null }), { code: 'invalid_pinned_repo' });
  assert.throws(() => resolvePinnedRepo({ cwd: '/tmp/fake', gitExec: () => Promise.resolve('https://github.com/o/r') }), { code: 'invalid_pinned_repo' });
  assert.throws(() => resolvePinnedRepo({ cwd: '/tmp/fake', gitExec: () => { throw new Error('no remote'); } }), { code: 'origin_remote_unavailable' });
  assert.throws(() => resolvePinnedRepo({ cwd: '' }), { code: 'invalid_cwd' });
  assert.throws(() => resolvePinnedRepo({ cwd: 'bad\x00cwd' }), { code: 'invalid_cwd' });
  assert.throws(() => resolvePinnedRepo({ cwd: '/tmp/fake', gitExec: 'not-a-fn' }), { code: 'invalid_git_exec' });

  const noOriginDir = makeTempDir(t, 'pdd-v2-noorigin-');
  gitRun(noOriginDir, ['init']);
  gitRun(noOriginDir, ['remote', 'add', 'upstream', 'https://github.com/parent-org/parent-app.git']);
  assert.throws(() => resolvePinnedRepo({ cwd: noOriginDir }), { code: 'origin_remote_unavailable' });
});

// ---------------------------------------------------------------------------
// Suite 2: isTrustedCollaborator
// ---------------------------------------------------------------------------
test('isTrustedCollaborator validates inputs, short-circuits trustedUsers, and checks O(1) permission', async () => {
  let apiCalls = 0;
  const neverCalledApi = async () => { apiCalls += 1; throw new Error('must not be called'); };

  // Invalid repos & logins -> 0 API calls even if present in trustedUsers
  for (const bad of [
    { owner: '../evil', repo: 'demo', login: 'alice' },
    { owner: 'octo', repo: 'r?x=1', login: 'alice' },
    { owner: 'bad_owner', repo: 'demo', login: 'alice' },
  ]) {
    const r = await isTrustedCollaborator({ ...bad, trustedUsers: ['alice'], ghApi: neverCalledApi });
    assert.deepEqual(r, { trusted: false, permission: null, reason: 'invalid_repo' });
  }

  for (const badLogin of ['../admin', 'a%2fb', '@alice', ' alice', 'al--ice', '-alice', 'a'.repeat(40), 'dependabot[bot]', '', null, '__proto__']) {
    const r = await isTrustedCollaborator({
      owner: 'octo', repo: 'demo', login: badLogin, trustedUsers: [String(badLogin ?? '')], ghApi: neverCalledApi,
    });
    assert.deepEqual(r, { trusted: false, permission: null, reason: 'invalid_login' }, `failed for ${String(badLogin)}`);
  }

  // Non-array trustedUsers (including null) fails closed with 0 API calls
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'a', trustedUsers: 'alice', ghApi: neverCalledApi }), { trusted: false, permission: null, reason: 'invalid_trusted_users' });
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice', trustedUsers: null, ghApi: neverCalledApi }), { trusted: false, permission: null, reason: 'invalid_trusted_users' });

  // Validated trustedUsers short-circuits case-insensitively with 0 API calls
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice', trustedUsers: ['Alice', '../evil', '@bob', 123, null], ghApi: neverCalledApi }), { trusted: true, permission: 'trusted_user', reason: 'trusted_user' });
  assert.equal(apiCalls, 0);

  // Never throws even on null opts
  assert.deepEqual(await isTrustedCollaborator(null), { trusted: false, permission: null, reason: 'invalid_repo' });

  // O(1) REST permission checks + envelope handling + mismatch + prototype pollution
  const seenPaths = [];
  const makeApi = fn => async req => { seenPaths.push(req.path); return fn(req); };
  for (const perm of ['admin', 'maintain', 'write']) {
    const r = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: makeApi(() => ({ permission: perm })) });
    assert.deepEqual(r, { trusted: true, permission: perm, reason: 'collaborator' });
  }
  assert.equal(seenPaths[0], 'repos/octo/demo/collaborators/bob/permission');

  for (const perm of ['read', 'triage', 'none']) {
    const r = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: makeApi(() => ({ permission: perm })) });
    assert.deepEqual(r, { trusted: false, permission: perm, reason: 'untrusted_permission' });
  }
  for (const badPerm of [' write ', 'custom', null, undefined]) {
    const r = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: makeApi(() => ({ permission: badPerm })) });
    assert.deepEqual(r, { trusted: false, permission: null, reason: 'unknown_permission' });
  }

  // HTTP envelopes (200 ok, 404 not found, 500 error) and thrown errors
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => ({ status: 200, ok: true, data: { permission: 'write', user: { login: 'Bob' } } }) }), { trusted: true, permission: 'write', reason: 'collaborator' });
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => ({ status: 404, ok: false }) }), { trusted: false, permission: null, reason: 'not_collaborator' });
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => ({ status: 500, ok: false }) }), { trusted: false, permission: null, reason: 'api_error' });
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => { throw new Error('timeout'); } }), { trusted: false, permission: null, reason: 'api_error' });

  // User login mismatch guard & prototype pollution immunity
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => ({ permission: 'admin', user: { login: 'mallory' } }) }), { trusted: false, permission: null, reason: 'login_mismatch' });
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'constructor', ghApi: async () => Object.create({ permission: 'admin' }) }), { trusted: false, permission: null, reason: 'api_error' });
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'toString', ghApi: async () => { throw Object.assign(new Error('404'), { status: 404 }); } }), { trusted: false, permission: null, reason: 'not_collaborator' });

  // Fix 10: Prototype pollution on data.user.login must not pass login match
  Object.defineProperty(Object.prototype, 'login', { value: 'bob', configurable: true, writable: true });
  try {
    assert.deepEqual(
      await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => ({ permission: 'admin', user: {} }) }),
      { trusted: false, permission: null, reason: 'login_mismatch' },
    );
  } finally {
    delete Object.prototype.login;
  }
});

// ---------------------------------------------------------------------------
// Suite 3: filterTrustedComments
// ---------------------------------------------------------------------------
test('filterTrustedComments strips untrusted/conflicting/malformed comments and caches per call', async () => {
  const apiCalls = [];
  const ghApi = async ({ path }) => {
    apiCalls.push(path);
    if (path.endsWith('/alice/permission') || path.endsWith('/Alice/permission')) return { permission: 'write' };
    if (path.endsWith('/mallory/permission') || path.endsWith('/Mallory/permission')) return { permission: 'read' };
    if (path.endsWith('/crash/permission')) throw new Error('network boom');
    throw Object.assign(new Error('404'), { status: 404 });
  };

  const c1 = { id: 1, user: { login: 'Alice' }, body: 'trusted REST' };
  const c2 = { id: 2, author: { login: 'alice' }, body: 'trusted GraphQL cached' };
  const c3 = { id: 3, user: { login: 'Mallory' }, body: 'untrusted fork 1' };
  const c4 = { id: 4, author: { login: 'mallory' }, body: 'untrusted fork 2 cached' };
  const c5 = { id: 5, user: { login: 'alice' }, author: { login: 'mallory' }, body: 'smuggled conflict' };
  const c6 = { id: 6, user: { login: '../evil' }, body: 'bad login' };
  const c7 = { id: 7, body: 'deleted ghost user' };
  const c8 = { id: 8, user: { login: 'crash' }, body: 'api error fails closed' };
  const c9 = { id: 9, user: { login: 'TrustedLocal' }, body: 'trustedUsers hit' };

  const res = await filterTrustedComments({ owner: 'octo', repo: 'demo', trustedUsers: ['trustedlocal'], comments: [c1, null, 'bad', [], c2, c3, c4, c5, c6, c7, c8, c9], ghApi });

  assert.equal(res.trustedComments.length, 3);
  assert.strictEqual(res.trustedComments[0], c1);
  assert.strictEqual(res.trustedComments[1], c2);
  assert.strictEqual(res.trustedComments[2], c9);
  assert.equal(res.strippedCount, 9);
  assert.deepEqual(res.strippedAuthors, ['Mallory', 'alice', '../evil', 'crash']);
  assert.equal(res.strippedAuthors.includes('unknown'), false);
  // Only 3 API calls: Alice (once), Mallory (once), crash (once); TrustedLocal, ../evil, conflict -> 0
  assert.equal(apiCalls.length, 3);

  assert.deepEqual(await filterTrustedComments({ owner: 'octo', repo: 'demo', comments: 'not-an-array', ghApi }), {
    trustedComments: [],
    strippedCount: 0,
    strippedAuthors: [],
  });

  // Fix 10: Own-property actor checks & malformed sibling actor field stripping
  const cBadSibling = { id: 10, user: { login: 'alice' }, author: { login: 999 }, body: 'malformed author' };
  const cEmptySibling = { id: 11, user: { login: 'alice' }, author: {}, body: 'empty author' };
  const cNullSibling = { id: 12, user: { login: 'alice' }, author: null, body: 'valid with null author' };
  const cInherited = Object.create({ user: { login: 'alice' } });
  Object.defineProperty(Object.prototype, 'login', { value: 'alice', configurable: true, writable: true });
  try {
    const cProtoLogin = { id: 13, user: {}, body: 'proto login' };
    const rProto = await filterTrustedComments({ owner: 'octo', repo: 'demo', comments: [cBadSibling, cEmptySibling, cNullSibling, cInherited, cProtoLogin], ghApi });
    assert.equal(rProto.trustedComments.length, 1);
    assert.strictEqual(rProto.trustedComments[0], cNullSibling);
    assert.equal(rProto.strippedCount, 4);
  } finally {
    delete Object.prototype.login;
  }
});

// ---------------------------------------------------------------------------
// Suite 4: claimIssue, heartbeatClaim, releaseClaim
// ---------------------------------------------------------------------------
test('claimIssue fresh claim, idempotency, rival block, heartbeat redaction, and clean release', async () => {
  const gh = createFakeGithubIssue({ permissions: { 'runner-a': 'write', 'runner-b': 'write' } });
  const t0 = Date.parse('2026-11-26T10:00:00.000Z');
  const fakeGhTok = ['ghp', '_', 'A1b2C3d4E5f6G7h8I9j0K1l2M3n4O5p6Q7r8'].join('');
  const secretCoord = `coord-a token=${fakeGhTok}`;
  const breakoutMachine = 'mac-1-->evil';

  const first = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: secretCoord, machine: breakoutMachine, now: () => t0, trustedUsers: [], ghApi: gh.makeGhApi('runner-a') });
  assert.equal(first.claimed, true);
  assert.equal(first.reason, 'claimed');
  assert.equal(first.takeoverCount, 0);
  assert.equal(first.owner.includes(fakeGhTok), false);
  assert.equal(gh.comments.length, 1);

  // Verify outbound secret redaction AND valid JSON marker (no quote corruption, no raw -->)
  const body = gh.comments[0].body;
  assert.equal(body.includes(fakeGhTok), false);
  const start = body.indexOf('<!-- pdd:claim ') + '<!-- pdd:claim '.length;
  const end = body.indexOf(' -->', start);
  const rawMarker = body.slice(start, end);
  assert.equal(rawMarker.includes('-->'), false);
  assert.equal(rawMarker.includes('\\u003e'), true);
  const parsed = JSON.parse(rawMarker);
  assert.equal(parsed.v, 1);
  assert.equal(parsed.machine, 'mac-1-->evil');
  assert.equal(parsed.coordinatorId, first.owner);

  // Idempotent re-claim by same coordinator performs 0 writes
  const writesBefore = gh.mutations.length;
  const owned = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: secretCoord, machine: breakoutMachine, now: () => t0 + 60_000, trustedUsers: [], ghApi: gh.makeGhApi('runner-a') });
  assert.equal(owned.claimed, true);
  assert.equal(owned.reason, 'already-owned');
  assert.equal(gh.mutations.length, writesBefore);

  // Rival runner blocked while fresh (0 writes)
  const blocked = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'vm-1', now: () => t0 + 60_000, trustedUsers: [], ghApi: gh.makeGhApi('runner-b') });
  assert.equal(blocked.claimed, false);
  assert.equal(blocked.reason, 'already-claimed');
  assert.equal(blocked.owner, first.owner);
  assert.equal(gh.mutations.length, writesBefore);

  // Heartbeat updates lastSeen and redacts token=... without breaking JSON
  const hb = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: first.commentId, claimRecord: { ...parsed, coordinatorId: `coord-a token=${fakeGhTok}` }, now: () => t0 + 2 * 3600 * 1000, ghApi: gh.makeGhApi('runner-a') });
  assert.equal(hb.updated, true);
  assert.equal(hb.lastSeen, new Date(t0 + 2 * 3600 * 1000).toISOString());
  assert.equal(gh.comments[0].body.includes(fakeGhTok), false);
  const hbMarker = gh.comments[0].body.slice(gh.comments[0].body.indexOf('<!-- pdd:claim ') + 15, gh.comments[0].body.indexOf(' -->'));
  assert.equal(JSON.parse(hbMarker).lastSeen, hb.lastSeen);

  // Non-owner / mismatched-ID releaseClaim performs 0 mutations
  const mutsBeforeRefuse = gh.mutations.length;
  assert.equal((await releaseClaim({
    owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b',
    now: () => t0 + 2 * 3600 * 1000, ghApi: gh.makeGhApi('runner-b'),
  })).reason, 'not-owner');
  assert.equal((await releaseClaim({
    owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: secretCoord, labelEventId: '999999',
    now: () => t0 + 2 * 3600 * 1000, ghApi: gh.makeGhApi('runner-a'),
  })).reason, 'not-owner');
  assert.equal(gh.mutations.length, mutsBeforeRefuse);

  // Verified owner release removes label FIRST, then marks comment released
  const rel = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: secretCoord, labelEventId: first.labelEventId, commentId: first.commentId, now: () => t0 + 2 * 3600 * 1000 + 5000, ghApi: gh.makeGhApi('runner-a') });
  assert.equal(rel.released, true);
  assert.equal(rel.reason, 'released');
  assert.equal(gh.hasLabel(), false);
  const releaseOps = gh.mutations.slice(mutsBeforeRefuse);
  assert.equal(releaseOps[0].method, 'DELETE');
  assert.match(releaseOps[0].path, /\/labels\/pdd%3Aworking$/);
  assert.equal(releaseOps[1].method, 'PATCH');
  assert.match(gh.comments[0].body, /"released":true/);
});

test('claimIssue handles same-login fresh race (BigInt min id), different-login race, and crash self-healing', async () => {
  // Same GitHub login racing on 64-bit > MAX_SAFE_INTEGER comment IDs
  const t0 = Date.parse('2026-11-26T12:00:00.000Z');
  let barrierResolve;
  const bothPosted = new Promise(r => { barrierResolve = r; });
  let postCount = 0;
  const gh = createFakeGithubIssue({
    permissions: { 'shared-user': 'write' },
    startCommentId: 9007199254740993n,
    onMutation: async ({ method, path }) => {
      if (method === 'POST' && path.endsWith('/comments')) {
        postCount += 1;
        if (postCount === 2) barrierResolve();
      }
    },
  });
  const baseApi = gh.makeGhApi('shared-user');
  const racingApi = async req => {
    const out = await baseApi(req);
    if (req.method === 'POST' && req.path.endsWith('/comments')) await bothPosted;
    return out;
  };
  const [resA, resB] = await Promise.all([
    claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-mac', machine: 'mac', now: () => t0, ghApi: racingApi }),
    claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-vm', machine: 'vm', now: () => t0, ghApi: racingApi }),
  ]);
  const winners = [resA, resB].filter(r => r.claimed);
  const losers = [resA, resB].filter(r => !r.claimed);
  assert.equal(winners.length, 1);
  assert.equal(losers.length, 1);
  assert.equal(winners[0].commentId, '9007199254740993');
  assert.equal(losers[0].reason, 'lost-race');
  assert.equal(losers[0].owner, winners[0].owner);
  assert.equal(gh.hasLabel(), true);
  assert.equal(gh.comments.length, 1);
  assert.equal(gh.mutations.filter(m => m.method === 'DELETE' && m.path.includes('/labels/')).length, 0);

  // Different GitHub logins: bot-a owns label epoch, bot-b posts comment BEFORE bot-a -> bot-b still loses!
  const ghRaceDiff = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' } });
  let labelInserted = false;
  const raceDiffApi = actor => async req => {
    // Let bot-b see unclaimed on pre-check, then let bot-a win the label before bot-b posts
    if (actor === 'bot-b' && req.method === 'POST' && req.path.endsWith('/labels') && !labelInserted) {
      labelInserted = true;
      await ghRaceDiff.makeGhApi('bot-a')({ method: 'POST', path: req.path, body: req.body });
      return [{ name: 'pdd:working' }];
    }
    return ghRaceDiff.makeGhApi(actor)(req);
  };
  const bRes = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'vm', now: () => t0, ghApi: raceDiffApi('bot-b') });
  assert.equal(bRes.claimed, false);
  assert.equal(bRes.reason, 'lost-race');
  assert.equal(ghRaceDiff.hasLabel(), true);
  assert.equal(ghRaceDiff.comments.length, 0);

  // Orphan loser comment (crash before cleanup) does not break deterministic min(commentId) ownership
  const orphanRecA = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm1', claimedAt: new Date(t0).toISOString(), lastSeen: new Date(t0).toISOString(), labelEventId: '700', takeoverCount: 0, supersedesCommentId: null, released: false };
  const orphanRecB = { ...orphanRecA, coordinatorId: 'coord-b', machine: 'm2' };
  const ghCrash = createFakeGithubIssue({
    permissions: { shared: 'write' },
    initialTimeline: [{ id: '700', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'shared' }, created_at: new Date(t0).toISOString() }],
    initialComments: [
      { id: '1002', user: { login: 'shared' }, body: `<!-- pdd:claim ${JSON.stringify(orphanRecB)} -->`, created_at: new Date(t0).toISOString() },
      { id: '1001', user: { login: 'shared' }, body: `<!-- pdd:claim ${JSON.stringify(orphanRecA)} -->`, created_at: new Date(t0).toISOString() },
    ],
  });
  const checkOwner = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm1', now: () => t0 + 1000, ghApi: ghCrash.makeGhApi('shared') });
  assert.equal(checkOwner.claimed, true);
  assert.equal(checkOwner.reason, 'already-owned');
  assert.equal(checkOwner.commentId, '1001');
});

test('claimIssue concurrent stale takeover, anti-zombie, anti-forgery, untrusted fork filter, and maxTakeovers cap', async () => {
  const t0 = Date.parse('2026-11-26T00:00:00.000Z');
  const ttl = 4 * 3600 * 1000;
  const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write', 'bot-c': 'write', 'fork-attacker': 'read' } });

  const aClaim = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, trustedUsers: [], ghApi: gh.makeGhApi('bot-a') });
  assert.equal(aClaim.claimed, true);

  // Forged future-dated claimedAt by trusted collaborator while A is still live MUST be ignored
  const futureRec = {
    v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-evil', machine: 'evil',
    claimedAt: new Date(t0 + 10 * 3600 * 1000).toISOString(), lastSeen: new Date(t0 + 10 * 3600 * 1000).toISOString(),
    labelEventId: String(aClaim.labelEventId), takeoverCount: 1, supersedesCommentId: String(aClaim.commentId), released: false,
  };
  gh.comments.push({ id: '1050', user: { login: 'bot-c' }, created_at: new Date(t0 + 3600 * 1000).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(futureRec)} -->` });
  const stillA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => t0 + 3600 * 1000, trustedUsers: [], ghApi: gh.makeGhApi('bot-b') });
  assert.equal(stillA.claimed, false);
  assert.equal(stillA.owner, 'coord-a');

  // Remove synthetic forged comment; let A expire at t0 + 5h
  gh.comments.pop();
  const tExpired = t0 + 5 * 3600 * 1000;

  // Untrusted fork commenter posting a valid-looking takeover marker MUST be stripped when trustedUsers is passed
  const forkTakeoverRec = {
    v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'fork-coord', machine: 'fork-box',
    claimedAt: new Date(tExpired).toISOString(), lastSeen: new Date(tExpired).toISOString(),
    labelEventId: String(aClaim.labelEventId), takeoverCount: 1, supersedesCommentId: String(aClaim.commentId), released: false,
  };
  gh.comments.push({ id: '1060', user: { login: 'fork-attacker' }, created_at: new Date(tExpired).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(forkTakeoverRec)} -->` });

  // Concurrent stale takeover race between B and C: ZERO DELETE of pdd:working!
  let barrier;
  const bothPosted = new Promise(r => { barrier = r; });
  let takeoverPosts = 0;
  const wrapRace = actor => {
    const api = gh.makeGhApi(actor);
    return async req => {
      const out = await api(req);
      if (req.method === 'POST' && req.path.endsWith('/comments')) {
        takeoverPosts += 1;
        if (takeoverPosts === 2) barrier();
        await bothPosted;
      }
      return out;
    };
  };
  const [bRes, cRes] = await Promise.all([
    claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => tExpired, trustedUsers: [], ghApi: wrapRace('bot-b') }),
    claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-c', machine: 'm-c', leaseTtlMs: ttl, now: () => tExpired, trustedUsers: [], ghApi: wrapRace('bot-c') }),
  ]);
  const winner = bRes.claimed ? bRes : cRes;
  const loser = bRes.claimed ? cRes : bRes;
  assert.equal(winner.claimed, true);
  assert.equal(winner.reason, 'takeover');
  assert.equal(winner.takeoverCount, 1);
  assert.equal(loser.claimed, false);
  assert.equal(loser.reason, 'lost-race');
  assert.equal(gh.hasLabel(), true);
  assert.equal(gh.mutations.filter(m => m.method === 'DELETE' && m.path.includes('/labels/')).length, 0);

  // Zombie A wakes up after takeover: Layer-1 live-ownership gate refuses BOTH heartbeats (0 PATCHes) & releaseClaim -> REFUSED!
  const tZombie = tExpired + 30 * 60 * 1000;
  const mutsBeforeZombieHb = gh.mutations.length;
  const zHb1 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: aClaim.commentId, claimRecord: aClaim.claimRecord, now: () => tZombie, ghApi: gh.makeGhApi('bot-a') });
  assert.equal(zHb1.updated, false);
  assert.equal(zHb1.reason, 'not-owner');
  assert.equal(zHb1.owner, winner.owner);
  assert.equal(zHb1.claimRecord, null);
  assert.equal(gh.mutations.length, mutsBeforeZombieHb);
  const zRel = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', leaseTtlMs: ttl, now: () => tZombie, ghApi: gh.makeGhApi('bot-a') });
  assert.equal(zRel.released, false);
  assert.equal(zRel.reason, 'not-owner');
  assert.equal(zRel.owner, winner.owner);
  assert.equal(gh.mutations.length, mutsBeforeZombieHb);
  assert.equal(gh.hasLabel(), true);

  // Zombie A retries a 2nd heartbeat -> still refused with 0 PATCHes; still CANNOT release!
  const tZombie2 = tExpired + 45 * 60 * 1000;
  const zHb2 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: aClaim.commentId, claimRecord: aClaim.claimRecord, now: () => tZombie2, ghApi: gh.makeGhApi('bot-a') });
  assert.equal(zHb2.updated, false);
  assert.equal(zHb2.reason, 'not-owner');
  assert.equal(gh.mutations.length, mutsBeforeZombieHb);
  const zRel2 = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', leaseTtlMs: ttl, now: () => tZombie2, ghApi: gh.makeGhApi('bot-a') });
  assert.equal(zRel2.released, false);
  assert.equal(zRel2.reason, 'not-owner');
  assert.equal(zRel2.owner, winner.owner);

  // Backdated claimedAt forgery: winner heartbeats at tExpired + 3h and + 6h (never stale), attacker posts at tExpired + 7h with backdated claimedAt = tExpired + 5h -> REJECTED both before AND after winner's next heartbeat!
  const wHb1 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: winner.commentId, claimRecord: winner.claimRecord, now: () => tExpired + 3 * 3600 * 1000, ghApi: gh.makeGhApi('bot-b') });
  const tHb = tExpired + 6 * 3600 * 1000;
  const wHb2 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: winner.commentId, claimRecord: wHb1.claimRecord, now: () => tHb, ghApi: gh.makeGhApi('bot-b') });
  const backdatedRec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-backdate', machine: 'm-x', claimedAt: new Date(tExpired + 5 * 3600 * 1000).toISOString(), lastSeen: new Date(tExpired + 5 * 3600 * 1000).toISOString(), labelEventId: String(winner.labelEventId), takeoverCount: 2, supersedesCommentId: String(winner.commentId), released: false };
  gh.comments.push({ id: '1200', user: { login: 'bot-c' }, created_at: new Date(tExpired + 7 * 3600 * 1000).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(backdatedRec)} -->` });
  const checkAfterBackdate = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-c', machine: 'm-c', leaseTtlMs: ttl, now: () => tExpired + 7 * 3600 * 1000, ghApi: gh.makeGhApi('bot-c') });
  assert.equal(checkAfterBackdate.claimed, false);
  assert.equal(checkAfterBackdate.owner, winner.owner);

  // Winner sends subsequent heartbeat at tExpired + 7h 30m -> backdated forgery STILL fails (Fix 1)!
  const tHb3 = tExpired + 7.5 * 3600 * 1000;
  await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: winner.commentId, claimRecord: wHb2.claimRecord, now: () => tHb3, ghApi: gh.makeGhApi('bot-b') });
  const checkAfterWinnerHb = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-c', machine: 'm-c', leaseTtlMs: ttl, now: () => tHb3, ghApi: gh.makeGhApi('bot-c') });
  assert.equal(checkAfterWinnerHb.claimed, false);
  assert.equal(checkAfterWinnerHb.owner, winner.owner);

  // maxTakeovers cap enforcement (0 mutations when exceeded)
  const capRes = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-d', machine: 'm-d', leaseTtlMs: ttl, maxTakeovers: 1, now: () => tHb3 + 5 * 3600 * 1000, ghApi: gh.makeGhApi('bot-c') });
  assert.equal(capRes.claimed, false);
  assert.equal(capRes.reason, 'max-takeovers-exceeded');
  assert.equal(capRes.takeoverCount, 1);

  // Pagination truncation fails closed (>25 pages of 100 items)
  const fullPage = Array.from({ length: 100 }, (_, i) => ({ id: String(i + 1), event: 'commented' }));
  await assert.rejects(
    () => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c', machine: 'm', ghApi: async () => fullPage }),
    { code: 'pagination_truncated' },
  );

  // Stale orphan label allows Gen-1 takeover (supersedesCommentId: null); orphan without created_at fails closed
  const ghStaleOrphan = createFakeGithubIssue({ permissions: { 'bot-a': 'write' }, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'manual-user' }, created_at: new Date(t0).toISOString() }] });
  const orphanTakeover = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-rescue', machine: 'm-r', leaseTtlMs: ttl, now: () => t0 + 5 * 3600 * 1000, ghApi: ghStaleOrphan.makeGhApi('bot-a') });
  assert.equal(orphanTakeover.claimed, true);
  assert.equal(orphanTakeover.reason, 'takeover');
  assert.equal(orphanTakeover.takeoverCount, 1);
  assert.equal(orphanTakeover.supersedesCommentId, null);
  assert.equal(orphanTakeover.claimRecord.takeoverCount, 1);

  const ghMissingTsOrphan = createFakeGithubIssue({ permissions: { 'bot-a': 'write' }, initialTimeline: [{ id: '801', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'manual-user' } }] });
  const missingTsRes = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-rescue', machine: 'm-r', leaseTtlMs: ttl, now: () => t0 + 5 * 3600 * 1000, ghApi: ghMissingTsOrphan.makeGhApi('bot-a') });
  assert.equal(missingTsRes.claimed, false);
  assert.equal(missingTsRes.reason, 'already-claimed');
  assert.equal(ghMissingTsOrphan.mutations.length, 0);

  // Invalid inputs reject fail-closed with 0 API calls
  let calls = 0;
  const failApi = async () => { calls += 1; throw new Error('must not be called'); };
  await assert.rejects(() => claimIssue({ owner: '../bad', repo: 'demo', issueNumber: 1, coordinatorId: 'c', machine: 'm', ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 0, coordinatorId: 'c', machine: 'm', ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 1, coordinatorId: '', machine: 'm', ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 1, coordinatorId: 'c', machine: 'm', now: () => Number.NaN, ghApi: failApi }), { code: 'invalid_time' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '../1', claimRecord: {}, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 1, coordinatorId: 'c', commentId: 'bad', ghApi: failApi }), { code: 'invalid_input' });
  assert.equal(calls, 0);
});

// ---------------------------------------------------------------------------
// Suite 5: acquireLocalTickLock & releaseLocalTickLock
// ---------------------------------------------------------------------------
test('acquireLocalTickLock & releaseLocalTickLock enforce mutual exclusion, TTL/EPERM recovery, and symlink/owner safety', (t) => {
  const dir = makeTempDir(t, 'pdd-v2-lock-');
  const lockPath = join(dir, 'nested', 'tick.lock');
  let clock = 1_700_000_000_000;
  const aliveKill = () => {};
  const deadKill = () => { throw Object.assign(new Error('ESRCH'), { code: 'ESRCH' }); };
  const epermKill = () => { throw Object.assign(new Error('EPERM'), { code: 'EPERM' }); };

  // Acquire -> contention -> release -> idempotent release -> re-acquire
  const h1 = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock, pid: 1001, killFn: aliveKill });
  assert.equal(h1.acquired, true);
  assert.equal(h1.reason, 'acquired');
  assert.equal(h1.pid, 1001);

  const busy = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock + 1000, pid: 1002, killFn: aliveKill });
  assert.equal(busy.acquired, false);
  assert.equal(busy.reason, 'locked');
  assert.equal(busy.holder.pid, 1001);

  assert.deepEqual(releaseLocalTickLock(h1, { now: () => clock + 2000, killFn: aliveKill }), { released: true, reason: 'released' });
  assert.deepEqual(releaseLocalTickLock(h1, { now: () => clock + 3000, killFn: aliveKill }), { released: false, reason: 'already_released' });
  assert.deepEqual(releaseLocalTickLock(null), { released: false, reason: 'not_acquired' });

  // Dead PID (ESRCH) reclaimed immediately before TTL
  const hDead = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock, pid: 2001, killFn: aliveKill });
  assert.equal(hDead.acquired, true);
  const hReclaimDead = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock + 1000, pid: 2002, killFn: deadKill });
  assert.equal(hReclaimDead.acquired, true);
  assert.equal(hReclaimDead.reason, 'reclaimed');
  assert.equal(hReclaimDead.pid, 2002);

  // EPERM PID: busy before TTL, reclaimed at/after TTL (fixes AREA-2 P0#2!)
  const epermBusy = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock + 30_000, pid: 2003, killFn: epermKill });
  assert.equal(epermBusy.acquired, false);
  assert.equal(epermBusy.reason, 'locked');
  const epermReclaimed = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock + 61_000, pid: 2003, killFn: epermKill });
  assert.equal(epermReclaimed.acquired, true);
  assert.equal(epermReclaimed.reason, 'reclaimed');

  // Same-user live PID reuse / hung tick: reclaimed at/after TTL AND stale handle A CANNOT unlink B's live lock!
  clock += 200_000;
  const hLiveB = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock, pid: 2004, killFn: aliveKill });
  assert.equal(hLiveB.acquired, true);
  assert.equal(hLiveB.reason, 'reclaimed');
  const staleRelease = releaseLocalTickLock(epermReclaimed, { now: () => clock + 100, killFn: aliveKill });
  assert.deepEqual(staleRelease, { released: false, reason: 'owner_mismatch' });
  assert.equal(existsSync(lockPath), true);
  assert.equal(JSON.parse(readFileSync(lockPath, 'utf8')).token, hLiveB.token);
  assert.deepEqual(releaseLocalTickLock(hLiveB, { now: () => clock + 200, killFn: aliveKill }), { released: true, reason: 'released' });

  // Corrupt / empty / oversized lock files & stale .reclaim sidecar recover cleanly
  for (const junk of ['', '{bad-json', '{"pid":-1,"token":"short","createdAt":1}', 'x'.repeat(5000)]) {
    writeFileSync(lockPath, junk, 'utf8');
    writeFileSync(`${lockPath}.reclaim`, JSON.stringify({ pid: 9999, token: 'orphaned-token-1234', createdAt: clock - 40_000 }), 'utf8');
    const h = acquireLocalTickLock({ lockPath, ttlMs: 60_000, now: () => clock, pid: 3001, killFn: deadKill });
    assert.equal(h.acquired, true);
    assert.equal(h.reason, 'reclaimed');
    assert.deepEqual(releaseLocalTickLock(h, { now: () => clock + 10, killFn: aliveKill }), { released: true, reason: 'released' });
  }

  // Symlink attacks: lockPath (live & dangling), parent dir, .reclaim, and release-time swap
  const victim = join(dir, 'victim.txt');
  writeFileSync(victim, 'DO-NOT-TOUCH', 'utf8');
  const symLock = join(dir, 'sym.lock');
  symlinkSync(victim, symLock);
  assert.throws(() => acquireLocalTickLock({ lockPath: symLock, now: () => clock }), { code: 'symlink_rejected' });
  assert.equal(readFileSync(victim, 'utf8'), 'DO-NOT-TOUCH');

  const danglingSym = join(dir, 'dangling.lock');
  symlinkSync(join(dir, 'does-not-exist-target'), danglingSym);
  assert.throws(() => acquireLocalTickLock({ lockPath: danglingSym, now: () => clock }), { code: 'symlink_rejected' });
  assert.equal(existsSync(join(dir, 'does-not-exist-target')), false);

  const realSub = join(dir, 'real-sub');
  mkdirSync(realSub);
  const symDir = join(dir, 'sym-dir');
  symlinkSync(realSub, symDir);
  assert.throws(() => acquireLocalTickLock({ lockPath: join(symDir, 'tick.lock'), now: () => clock }), { code: 'symlink_rejected' });

  const reclaimTarget = join(dir, 'reclaim-attack.lock');
  writeFileSync(reclaimTarget, '', 'utf8');
  symlinkSync(victim, `${reclaimTarget}.reclaim`);
  assert.throws(() => acquireLocalTickLock({ lockPath: reclaimTarget, now: () => clock }), { code: 'symlink_rejected' });
  assert.equal(readFileSync(victim, 'utf8'), 'DO-NOT-TOUCH');

  // Lock swapped to symlink before release -> never unlinks, never throws out of finally
  const swapLock = join(dir, 'swap.lock');
  const hSwap = acquireLocalTickLock({ lockPath: swapLock, now: () => clock, pid: 4001, killFn: aliveKill });
  rmSync(swapLock);
  symlinkSync(victim, swapLock);
  assert.deepEqual(releaseLocalTickLock(hSwap, { now: () => clock + 10, killFn: aliveKill }), { released: false, reason: 'symlink_rejected' });
  assert.equal(readFileSync(victim, 'utf8'), 'DO-NOT-TOUCH');

  // Fix 7: dirname swapped to symlink before release -> symlink_rejected & victim .reclaim UNTOUCHED!
  const swapParent = join(dir, 'swap-parent');
  const hDirSwap = acquireLocalTickLock({ lockPath: join(swapParent, 'tick.lock'), now: () => clock, pid: 4002, killFn: aliveKill });
  const victimDir = join(dir, 'victim-dir');
  mkdirSync(victimDir);
  const victimReclaim = join(victimDir, 'tick.lock.reclaim');
  writeFileSync(victimReclaim, 'NOT-JSON-VICTIM-DATA', 'utf8');
  renameSync(swapParent, join(dir, 'swap-parent-moved'));
  symlinkSync(victimDir, swapParent);
  assert.deepEqual(releaseLocalTickLock(hDirSwap, { now: () => clock + 10, killFn: aliveKill }), { released: false, reason: 'symlink_rejected' });
  assert.equal(existsSync(victimReclaim), true);
  assert.equal(readFileSync(victimReclaim, 'utf8'), 'NOT-JSON-VICTIM-DATA');

  // Fix 7: deleted lock directory before release -> already_released (never throws)
  const delParent = join(dir, 'del-parent');
  const hDelDir = acquireLocalTickLock({ lockPath: join(delParent, 'tick.lock'), now: () => clock, pid: 4003, killFn: aliveKill });
  rmSync(delParent, { recursive: true, force: true });
  assert.deepEqual(releaseLocalTickLock(hDelDir, { now: () => clock + 10, killFn: aliveKill }), { released: false, reason: 'already_released' });

  // Fix 7: releaseLocalTickLock retries transient .reclaim guard contention up to 4 attempts
  const retryLock = join(dir, 'retry.lock');
  const hRetry = acquireLocalTickLock({ lockPath: retryLock, now: () => clock, pid: 4004, killFn: aliveKill });
  writeFileSync(`${retryLock}.reclaim`, JSON.stringify({ pid: 4005, token: 'busy-guard-token-1234', createdAt: clock }), 'utf8');
  let probeCalls = 0;
  const transientKill = () => {
    probeCalls += 1;
    if (probeCalls === 2) rmSync(`${retryLock}.reclaim`, { force: true });
  };
  assert.deepEqual(releaseLocalTickLock(hRetry, { now: () => clock + 10, killFn: transientKill }), { released: true, reason: 'released' });
  assert.equal(probeCalls, 2);

  // Guard held live across all 4 attempts -> returns guard_busy cleanly
  const busyLock = join(dir, 'busy-guard.lock');
  const hBusy = acquireLocalTickLock({ lockPath: busyLock, now: () => clock, pid: 4006, killFn: aliveKill });
  writeFileSync(`${busyLock}.reclaim`, JSON.stringify({ pid: 4007, token: 'held-guard-token-1234', createdAt: clock }), 'utf8');
  assert.deepEqual(releaseLocalTickLock(hBusy, { now: () => clock + 10, killFn: aliveKill }), { released: false, reason: 'guard_busy' });
  rmSync(`${busyLock}.reclaim`, { force: true });
  assert.deepEqual(releaseLocalTickLock(hBusy, { now: () => clock + 10, killFn: aliveKill }), { released: true, reason: 'released' });
});

// ---------------------------------------------------------------------------
// Suite 6: fetchBlockedBy
// ---------------------------------------------------------------------------
test('fetchBlockedBy uses GA GraphQL with zero preview headers and fails closed on every ambiguity', async () => {
  const seenCalls = [];
  const makeGql = reply => async req => { seenCalls.push(req); return typeof reply === 'function' ? reply(req) : reply; };

  const clear = await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 12, ghGraphql: makeGql({ data: { repository: { issue: { blockedBy: { nodes: [{ id: 'I_1', number: 1, state: 'CLOSED' }], pageInfo: { hasNextPage: false } } } } } }) });
  assert.deepEqual(clear, { blocked: false, openBlockers: [], truncated: false, reason: 'clear' });
  assert.equal(seenCalls[0].headers, undefined);
  assert.match(seenCalls[0].query, /blockedBy\(first: 100\)/);
  assert.deepEqual(seenCalls[0].variables, { owner: 'octo', repo: 'demo', number: 12 });
  const openRes = await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 12, ghGraphql: makeGql({ data: { repository: { issue: { blockedBy: { nodes: [{ id: 'I_1', number: 1, state: 'CLOSED' }, { id: 'I_2', number: 2, state: 'OPEN' }], pageInfo: { hasNextPage: false } } } } } }) });
  assert.deepEqual(openRes, { blocked: true, openBlockers: [{ id: 'I_2', number: 2, state: 'OPEN' }], truncated: false, reason: 'open-blockers' });
  // Truncated (hasNextPage: true) fails closed even if all page-1 nodes are CLOSED
  const trunc = await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 12, ghGraphql: makeGql({ data: { repository: { issue: { blockedBy: { nodes: [{ id: 'I_1', number: 1, state: 'CLOSED' }], pageInfo: { hasNextPage: true } } } } } }) });
  assert.deepEqual(trunc, { blocked: true, openBlockers: [], truncated: true, reason: 'truncated' });

  // Every failure/malformed case returns blocked: true
  assert.equal((await fetchBlockedBy({ owner: '../bad', repo: 'demo', issueNumber: 1 })).reason, 'invalid-input');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 0 })).reason, 'invalid-input');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => { throw new Error('boom'); } })).reason, 'graphql-error');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => ({ status: 500, ok: false }) })).reason, 'graphql-error');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: makeGql({ errors: [{ message: 'denied' }] }) })).reason, 'graphql-errors');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: makeGql({ data: { repository: { issue: null } } }) })).reason, 'missing-issue-data');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: makeGql({ data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: {} } } } } }) })).reason, 'malformed-response');
  assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: makeGql({ data: { repository: { issue: { blockedBy: { nodes: [{ id: 'I_1', number: 1, state: 'WEIRD' }], pageInfo: { hasNextPage: false } } } } } }) })).reason, 'malformed-blocker-node');
});

// ---------------------------------------------------------------------------
// Suite 7: detectDependencyCycles
// ---------------------------------------------------------------------------
test('detectDependencyCycles handles all formats, diamond DAGs, prototype keys, and 50k-node chains without overflow', () => {
  // Diamond DAG (zero false positives) & multi-format edges
  assert.deepEqual(detectDependencyCycles([
    [1, 2],
    { from: 1, to: 3 },
    { issue: 2, blocked_by: [4] },
    { issue: 3, blockedBy: 4 },
    { issueNumber: 5, blockingIssueNumber: 4 },
    { dependent: 6, blocker: 5 },
    { issue: 7, blocked_by: [] },
  ]), { hasCycle: false, cycles: [] });

  // Self-loop, 2-cycle, 3-hop cycle, canonical rotation independent of input order, AND globally sorted cycles (Fix 8)
  assert.deepEqual(detectDependencyCycles([[5, 5]]), { hasCycle: true, cycles: [[5, 5]] });
  const cA = detectDependencyCycles([[3, 1], [1, 2], [2, 3]]);
  const cB = detectDependencyCycles([[2, 3], [3, 1], [1, 2]]);
  assert.deepEqual(cA, { hasCycle: true, cycles: [[1, 2, 3, 1]] });
  assert.deepEqual(cB, cA);
  assert.deepEqual(
    detectDependencyCycles([[1, 3], [3, 4], [4, 3], [4, 5], [5, 2], [2, 5]]),
    { hasCycle: true, cycles: [[2, 5, 2], [3, 4, 3]] },
  );

  // Prototype-pollution node keys
  assert.deepEqual(
    detectDependencyCycles([{ issueId: '__proto__', blockingIssueId: 'constructor' }, { issueId: 'constructor', blockingIssueId: '__proto__' }]),
    { hasCycle: true, cycles: [['__proto__', 'constructor', '__proto__']] },
  );

  // 50,000-node acyclic chain AND 50,000-node cycle (stack-safe iterative DFS)
  const chain50k = Array.from({ length: 50_000 }, (_, i) => [i, i + 1]);
  assert.deepEqual(detectDependencyCycles(chain50k), { hasCycle: false, cycles: [] });
  chain50k.push([50_000, 0]);
  const bigCycle = detectDependencyCycles(chain50k);
  assert.equal(bigCycle.hasCycle, true);
  assert.equal(bigCycle.cycles.length, 1);
  assert.equal(bigCycle.cycles[0].length, 50_002);
  assert.equal(bigCycle.cycles[0][0], 0);
  assert.equal(bigCycle.cycles[0][50_001], 0);

  // Fail-closed TypeError on malformed input
  assert.throws(() => detectDependencyCycles('bad'), TypeError);
  assert.throws(() => detectDependencyCycles([[1]]), TypeError);
  assert.throws(() => detectDependencyCycles([{ unknown: 1 }]), TypeError);
  assert.throws(() => detectDependencyCycles([[1, '']]), TypeError);
  assert.throws(() => detectDependencyCycles([[1, Number.NaN]]), TypeError);
});

// ---------------------------------------------------------------------------
// Suite 8: linkBlockedBy
// ---------------------------------------------------------------------------
test('linkBlockedBy refuses self-loops and dual-domain cycles with 0 GraphQL calls and executes GA addBlockedBy', async () => {
  let gqlCalls = 0;
  const countingGql = async req => {
    gqlCalls += 1;
    assert.equal(req.headers, undefined);
    assert.match(req.query, /addBlockedBy/);
    return {
      data: {
        addBlockedBy: {
          issue: { id: req.variables.issueId, number: 11 },
          blockingIssue: { id: req.variables.blockingIssueId, number: 10 },
        },
      },
    };
  };

  // Self-loop via node ID or issueNumber -> 0 GraphQL calls
  assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_1', ghGraphql: countingGql })).reason, 'self-loop');
  assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', issueNumber: 10, blockingIssueNumber: 10, ghGraphql: countingGql })).reason, 'self-loop');

  // Cycle via node IDs -> 0 GraphQL calls
  const idCycle = await linkBlockedBy({ issueId: 'I_2', blockingIssueId: 'I_1', existingEdges: [['I_1', 'I_2']], ghGraphql: countingGql });
  assert.equal(idCycle.linked, false);
  assert.equal(idCycle.reason, 'cycle-detected');

  // Cycle via issue numbers (dual-domain guard!) -> 0 GraphQL calls
  const numCycle = await linkBlockedBy({ issueId: 'I_11', blockingIssueId: 'I_10', issueNumber: 11, blockingIssueNumber: 10, existingEdges: [{ issue: 10, blocked_by: [11] }], ghGraphql: countingGql });
  assert.equal(numCycle.linked, false);
  assert.equal(numCycle.reason, 'cycle-detected');

  // Fix 8: Dual-key existingEdges ({ issueId, blockingIssueId, issueNumber, blockingIssueNumber }) catches ID-only cycle -> 0 GraphQL calls!
  const dualKeyCycle = await linkBlockedBy({ owner: 'octo', repo: 'demo', issueId: 'I_1', blockingIssueId: 'I_2', existingEdges: [{ issueId: 'I_2', blockingIssueId: 'I_1', issueNumber: 2, blockingIssueNumber: 1 }], ghGraphql: countingGql });
  assert.equal(dualKeyCycle.linked, false);
  assert.equal(dualKeyCycle.reason, 'cycle-detected');
  assert.deepEqual(dualKeyCycle.cycles, [['I_1', 'I_2', 'I_1']]);

  // Invalid inputs -> 0 GraphQL calls
  assert.equal((await linkBlockedBy({ issueId: '', blockingIssueId: 'I_1', ghGraphql: countingGql })).reason, 'invalid-input');
  assert.equal((await linkBlockedBy({ owner: '../bad', repo: 'demo', issueId: 'I_1', blockingIssueId: 'I_2', ghGraphql: countingGql })).reason, 'invalid-input');
  assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', existingEdges: ['bad'], ghGraphql: countingGql })).reason, 'invalid-input');
  assert.equal(gqlCalls, 0);

  // Valid link executes GA GraphQL mutation
  const ok = await linkBlockedBy({ owner: 'octo', repo: 'demo', issueId: 'I_11', blockingIssueId: 'I_10', issueNumber: 11, blockingIssueNumber: 10, existingEdges: [{ issue: 12, blocked_by: [11] }], ghGraphql: countingGql });
  assert.equal(gqlCalls, 1);
  assert.deepEqual(ok, { linked: true, issue: { id: 'I_11', number: 11 }, blockingIssue: { id: 'I_10', number: 10 }, reason: 'linked' });

  // Fail closed on GraphQL errors / malformed reply
  assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', ghGraphql: async () => { throw new Error('net'); } })).reason, 'graphql-error');
  assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', ghGraphql: async () => ({ errors: [{ message: 'err' }] }) })).reason, 'graphql-errors');
  assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', ghGraphql: async () => ({ data: { addBlockedBy: null } }) })).reason, 'malformed-response');
});

// ---------------------------------------------------------------------------
// Suite 9: resolveBundleClaim
// ---------------------------------------------------------------------------
test('resolveBundleClaim coordinates open parent/child bundles, closed-parent fallback, and mutual bundle cycles', () => {
  const bundles = [{ parent: 10, children: [11, 12, 11, 13] }];
  const openObjs = [{ number: 10, state: 'OPEN' }, { number: 11, state: 'open' }, { number: 12, state: 'OPEN' }, { number: 13, state: 'CLOSED' }];
  // Open parent: child skipped; parent gets deduped open children only
  assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles, openIssues: openObjs }), { skipAsBundledChild: true, parentIssue: 10, bundledChildren: [] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 10, bundles, openIssues: openObjs }), { skipAsBundledChild: false, parentIssue: 10, bundledChildren: [11, 12] });
  // Closed/missing parent: child falls back safely to standalone claim (Set<number> openIssues); all-closed children -> standalone
  assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles, openIssues: new Set([11, 12]) }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 10, bundles, openIssues: [10] }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
  // Mutual bundle cycle (20 <-> 21) plus smaller leaf child 5 under 21 (leaf 5 must still skip despite 5 < 20!)
  const cyclicBundles = [{ parent: 20, children: [21] }, { parent: 21, children: [20, 5] }], openCyclic = [5, 20, 21];
  assert.deepEqual(resolveBundleClaim({ issueNumber: 20, bundles: cyclicBundles, openIssues: openCyclic }), { skipAsBundledChild: false, parentIssue: 20, bundledChildren: [21] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 21, bundles: cyclicBundles, openIssues: openCyclic }), { skipAsBundledChild: true, parentIssue: 20, bundledChildren: [] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 5, bundles: cyclicBundles, openIssues: openCyclic }), { skipAsBundledChild: true, parentIssue: 21, bundledChildren: [] });
  // Invalid issueNumber fails safely
  assert.deepEqual(resolveBundleClaim({ issueNumber: -1, bundles, openIssues: [10, 11] }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
  // Fix 9: Shared child listed under two open parents is claimed exclusively by one open parent
  const sharedBundles = [{ parent: 10, children: [20] }, { parent: 11, children: [20] }];
  assert.deepEqual(resolveBundleClaim({ issueNumber: 10, bundles: sharedBundles, openIssues: [10, 11, 20] }), { skipAsBundledChild: false, parentIssue: 10, bundledChildren: [20] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles: sharedBundles, openIssues: [10, 11, 20] }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
  assert.deepEqual(resolveBundleClaim({ issueNumber: 20, bundles: sharedBundles, openIssues: [10, 11, 20] }), { skipAsBundledChild: true, parentIssue: 10, bundledChildren: [] });
  // If parent 10 is closed, parent 11 becomes the canonical open parent of child 20
  assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles: sharedBundles, openIssues: [11, 20] }), { skipAsBundledChild: false, parentIssue: 11, bundledChildren: [20] });
});

// ---------------------------------------------------------------------------
// Suite 10: R2 Surgical Remediation Regressions (Fixes 1, 2, 3, 4, 6, 10)
// ---------------------------------------------------------------------------
test('Fix 1: healthy long-running heartbeats survive rogue Gen-1 (chained & static), slow-clock zombie cannot roll back, ancient gap rejected', async () => {
  const H = 3600 * 1000;
  const ttl = 4 * H;
  const t0 = Date.parse('2026-11-26T00:00:00.000Z');

  // 1a. Healthy runner heartbeating with chained claimRecord past leaseTtlMs survives abandoned/rogue Gen-1
  const ghChained = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-rogue': 'write' } });
  const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, ghApi: ghChained.makeGhApi('bot-a') });
  let rec = cA.claimRecord;
  for (const h of [1, 2, 3, 4]) {
    rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => t0 + h * H, ghApi: ghChained.makeGhApi('bot-a') })).claimRecord;
  }
  const rogueRec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-rogue', machine: 'm-r', claimedAt: new Date(t0 + 4 * H + 5 * 60_000).toISOString(), lastSeen: new Date(t0 + 4 * H + 5 * 60_000).toISOString(), labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: false };
  ghChained.comments.push({ id: '1500', user: { login: 'bot-rogue' }, created_at: rogueRec.claimedAt, body: `<!-- pdd:claim ${JSON.stringify(rogueRec)} -->` });
  rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => t0 + 4.5 * H, ghApi: ghChained.makeGhApi('bot-a') })).claimRecord;
  const relChained = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', labelEventId: cA.labelEventId, commentId: cA.commentId, leaseTtlMs: ttl, now: () => t0 + 4.5 * H, ghApi: ghChained.makeGhApi('bot-a') });
  assert.equal(relChained.released, true);
  assert.equal(relChained.owner, 'coord-a');

  // 1b. Healthy runner passing static claimRecord WITHOUT lastSeen also stays 100% immune to F1 live-claim hijack
  const ghStatic = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-rogue': 'write' } });
  const cS = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, ghApi: ghStatic.makeGhApi('bot-a') });
  const staticRec = { issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: new Date(t0).toISOString(), labelEventId: cS.labelEventId, takeoverCount: 0 };
  await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cS.commentId, claimRecord: staticRec, now: () => t0 + 3 * H + 50 * 60_000, ghApi: ghStatic.makeGhApi('bot-a') });
  ghStatic.comments.push({ id: '1501', user: { login: 'bot-rogue' }, created_at: new Date(t0 + 4 * H + 5 * 60_000).toISOString(), body: `<!-- pdd:claim ${JSON.stringify({ ...rogueRec, labelEventId: String(cS.labelEventId), supersedesCommentId: String(cS.commentId) })} -->` });
  await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cS.commentId, claimRecord: staticRec, now: () => t0 + 4 * H + 10 * 60_000, ghApi: ghStatic.makeGhApi('bot-a') });
  const relStatic = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', leaseTtlMs: ttl, now: () => t0 + 4 * H + 10 * 60_000, ghApi: ghStatic.makeGhApi('bot-a') });
  assert.equal(relStatic.released, true);
  assert.equal(relStatic.owner, 'coord-a');

  // 1c. Slow-clock F4 zombie heartbeat (lastSeen = 4h 55m after 5h 00m takeover) refused by Layer 1 (0 PATCHes) and CANNOT roll back takeover!
  const ghSlow = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' } });
  const slowA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, ghApi: ghSlow.makeGhApi('bot-a') });
  const slowB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => t0 + 5 * H, ghApi: ghSlow.makeGhApi('bot-b') });
  assert.equal(slowB.claimed, true);
  assert.equal(slowB.reason, 'takeover');
  const slowMuts = ghSlow.mutations.length;
  const zSlow = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: slowA.commentId, claimRecord: slowA.claimRecord, now: () => t0 + 4 * H + 55 * 60_000, ghApi: ghSlow.makeGhApi('bot-a') });
  assert.equal(zSlow.updated, false);
  assert.equal(zSlow.reason, 'not-owner');
  assert.equal(zSlow.owner, 'coord-b');
  assert.equal(ghSlow.mutations.length, slowMuts);
  const relSlowB = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', leaseTtlMs: ttl, now: () => t0 + 5 * H + 2 * 60_000, ghApi: ghSlow.makeGhApi('bot-b') });
  assert.equal(relSlowB.released, true);
  assert.equal(relSlowB.owner, 'coord-b');

  // 1d. Ancient recovered gap (stalled 0h..5h with no takeover, recovered 6h..8h) rejects rogue comment at 8h 30m
  const ghAncient = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-rogue': 'write' } });
  const ancA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, ghApi: ghAncient.makeGhApi('bot-a') });
  let ancRec = ancA.claimRecord;
  for (const h of [5, 6, 7, 8]) {
    ancRec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: ancA.commentId, claimRecord: ancRec, now: () => t0 + h * H, ghApi: ghAncient.makeGhApi('bot-a') })).claimRecord;
  }
  const lateRogue = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-rogue', machine: 'm-r', claimedAt: new Date(t0 + 8.5 * H).toISOString(), lastSeen: new Date(t0 + 8.5 * H).toISOString(), labelEventId: String(ancA.labelEventId), takeoverCount: 1, supersedesCommentId: String(ancA.commentId), released: false };
  ghAncient.comments.push({ id: '1502', user: { login: 'bot-rogue' }, created_at: lateRogue.claimedAt, body: `<!-- pdd:claim ${JSON.stringify(lateRogue)} -->` });
  const checkAnc = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0 + 8.5 * H, ghApi: ghAncient.makeGhApi('bot-a') });
  assert.equal(checkAnc.claimed, true);
  assert.equal(checkAnc.reason, 'already-owned');
});

test('Fix 2: claimIssue returns supersedesCommentId, staleGaps & leaseTtlMs; heartbeatClaim validates strictly & executes 1 verified PATCH', async () => {
  const H = 3600 * 1000;
  const t0 = Date.parse('2026-11-26T00:00:00.000Z');
  const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' } });

  const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', now: () => t0, ghApi: gh.makeGhApi('bot-a') });
  assert.equal(cA.supersedesCommentId, null);
  assert.equal(cA.claimRecord.issueNumber, 42);
  assert.deepEqual(cA.claimRecord.staleGaps, []);
  assert.equal(cA.claimRecord.leaseTtlMs, 4 * H);

  // Stale takeover returns supersedesCommentId & claimRecord; verified heartbeat preserves ownership in 1 PATCH
  const cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', now: () => t0 + 5 * H, ghApi: gh.makeGhApi('bot-b') });
  assert.equal(cB.claimed, true);
  assert.equal(cB.supersedesCommentId, String(cA.commentId));
  assert.equal(cB.claimRecord.supersedesCommentId, String(cA.commentId));

  let patchCalls = 0;
  const baseB = gh.makeGhApi('bot-b');
  const spyB = async req => { if (req.method === 'PATCH') patchCalls += 1; return baseB(req); };
  const hbB = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cB.commentId, claimRecord: cB.claimRecord, now: () => t0 + 6 * H, ghApi: spyB });
  assert.equal(patchCalls, 1);
  assert.equal(hbB.reason, 'updated');
  assert.equal(hbB.owner, 'coord-b');
  assert.deepEqual(hbB.claimRecord, hbB.record);
  assert.equal(hbB.claimRecord.supersedesCommentId, String(cA.commentId));
  const relB = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', now: () => t0 + 6 * H, ghApi: gh.makeGhApi('bot-b') });
  assert.equal(relB.released, true);

  // Strict fail-closed validation (0 API calls)
  let apiCalls = 0;
  const failApi = async () => { apiCalls += 1; throw new Error('must not be called'); };
  const baseRec = { issueNumber: 42, coordinatorId: 'c', machine: 'm', claimedAt: new Date(t0).toISOString(), labelEventId: '500', takeoverCount: 0, supersedesCommentId: null };
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, issueNumber: undefined }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, released: true }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, repository: 'other/repo' }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, takeoverCount: 0, supersedesCommentId: '1000' }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, takeoverCount: 1, supersedesCommentId: undefined }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, takeoverCount: 1, supersedesCommentId: 'bad' }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, takeoverCount: 2, supersedesCommentId: null }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, staleGaps: [[new Date(t0 + H).toISOString(), new Date(t0).toISOString()]] }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { ...baseRec, leaseTtlMs: 0 }, ghApi: failApi }), { code: 'invalid_input' });
  await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: baseRec, trustedUsers: null, ghApi: failApi }), { code: 'invalid_input' });
  assert.equal(apiCalls, 0);

  // Orphan takeover (takeoverCount: 1, supersedesCommentId: null) is valid in heartbeatClaim
  const ghOrph = createFakeGithubIssue({ permissions: { 'bot-a': 'write' }, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'u' }, created_at: new Date(t0).toISOString() }] });
  const oClaim = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-o', machine: 'm-o', now: () => t0 + 5 * H, ghApi: ghOrph.makeGhApi('bot-a') });
  const oHb = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: oClaim.commentId, claimRecord: oClaim.claimRecord, now: () => t0 + 6 * H, ghApi: ghOrph.makeGhApi('bot-a') });
  assert.equal(oHb.updated, true);
  assert.equal(oHb.claimRecord.supersedesCommentId, null);
});

test('Fix 3, 4 & 6: unconditional default trust filter, year-2099 clamping, delayed Gen-0 vs Gen-1 orphan, and unclosed marker recovery', async () => {
  const H = 3600 * 1000;
  const ttl = 4 * H;
  const t0 = Date.parse('2026-11-26T00:00:00.000Z');

  // Fix 3a: Omitted trustedUsers strips untrusted fork comments (blocks chained released:true DoS AND 2099 hijack)
  const ghFork = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write', 'evil-fork': 'read' } });
  const a1 = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, ghApi: ghFork.makeGhApi('bot-a') });
  let prevId = String(a1.commentId);
  for (let tc = 1; tc <= 3; tc += 1) {
    const cid = String(2000 + tc);
    const rec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'fork', machine: 'pwn', claimedAt: new Date(t0 + 5 * H).toISOString(), lastSeen: '2099-01-01T00:00:00.000Z', labelEventId: String(a1.labelEventId), takeoverCount: tc, supersedesCommentId: prevId, released: tc < 3 };
    ghFork.comments.push({ id: cid, user: { login: 'evil-fork' }, created_at: new Date(t0 + 5 * H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(rec)} -->` });
    prevId = cid;
  }
  const b1 = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => t0 + 5 * H, ghApi: ghFork.makeGhApi('bot-b') });
  assert.equal(b1.claimed, true);
  assert.equal(b1.reason, 'takeover');
  assert.equal(b1.takeoverCount, 1);

  // Non-array trustedUsers rejected fail-closed in claimIssue & releaseClaim
  await assert.rejects(() => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c', machine: 'm', trustedUsers: null, ghApi: ghFork.makeGhApi('bot-a') }), { code: 'invalid_input' });
  await assert.rejects(() => releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c', trustedUsers: 'bot-a', ghApi: ghFork.makeGhApi('bot-a') }), { code: 'invalid_input' });

  // Fix 3b: Even a trusted collaborator posting lastSeen=2099 & claimedAt=2099 cannot lock an issue past leaseTtlMs!
  const gh2099 = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, initialTimeline: [{ id: '900', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }], initialComments: [{ id: '1000', user: { login: 'bot-a' }, created_at: new Date(t0).toISOString(), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'clock-broken', machine: 'm', claimedAt: '2099-01-01T00:00:00.000Z', lastSeen: '2099-01-01T00:00:00.000Z', labelEventId: '900', takeoverCount: 0, supersedesCommentId: null, released: false })} -->` }] });
  const rescue2099 = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => t0 + 5 * H, ghApi: gh2099.makeGhApi('bot-b') });
  assert.equal(rescue2099.claimed, true);
  assert.equal(rescue2099.reason, 'takeover');

  // Fix 4: Delayed Gen-0 comment arriving AFTER an earlier valid Gen-1 orphan takeover cannot revoke Gen-1 rescuer
  const ghDelayed = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }] });
  const rescue = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => t0 + 5 * H, ghApi: ghDelayed.makeGhApi('bot-b') });
  assert.equal(rescue.claimed, true);
  ghDelayed.comments.push({ id: '2000', user: { login: 'bot-a' }, created_at: new Date(t0 + 5 * H + 60_000).toISOString(), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: new Date(t0).toISOString(), lastSeen: new Date(t0).toISOString(), labelEventId: '800', takeoverCount: 0, supersedesCommentId: null, released: false })} -->` });
  const relRescue = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', leaseTtlMs: ttl, now: () => t0 + 5 * H + 120_000, ghApi: ghDelayed.makeGhApi('bot-b') });
  assert.equal(relRescue.released, true);
  assert.equal(relRescue.owner, 'coord-b');

  // Fix 6: Unclosed '<!-- pdd:claim ' inside coordinatorId or earlier prose still parses cleanly in O(N) time
  const ghPrefix = createFakeGithubIssue({ permissions: { 'bot-a': 'write' } });
  const tricky = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord <!-- pdd:claim ', machine: 'm --> box', now: () => t0, ghApi: ghPrefix.makeGhApi('bot-a') });
  assert.equal(tricky.claimed, true);
  assert.equal(tricky.reason, 'claimed');
  assert.equal(tricky.owner, 'coord <!-- pdd:claim');
  assert.equal(ghPrefix.comments[0].body.split('\n\n')[0].includes('<!--'), false);
  // External comment with unclosed prefix + 200k adversarial prefix noise before real marker
  ghPrefix.comments[0].body = `${'<!-- pdd:claim '.repeat(2000)}prose\n\n${ghPrefix.comments[0].body.split('\n\n')[1]}`;
  const tStart = Date.now();
  const reOwn = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord <!-- pdd:claim ', machine: 'm --> box', now: () => t0 + 1000, ghApi: ghPrefix.makeGhApi('bot-a') });
  assert.equal(reOwn.claimed, true);
  assert.equal(reOwn.reason, 'already-owned');
  assert.ok(Date.now() - tStart < 2000, 'parseClaimMarker must stay linear on large prefix-spam bodies');
});

test('Fix 10: default gh adapter strips HTTP 100 Continue headers and attributes GraphQL calls to repo ledger', async (t) => {
  const dir = makeTempDir(t, 'pdd-v2-ghshim-');
  const binDir = join(dir, 'bin');
  mkdirSync(binDir, { recursive: true });

  // Pre-seed Autopilot repository ledger for octo/demo under isolated test HOME
  const ledger = githubLedger({ root: githubStateRoot(process.env), repository: 'octo/demo' });
  mkdirSync(join(ledger.file, '..'), { recursive: true });
  writeFileSync(ledger.file, '', 'utf8');
  t.after(() => rmSync(ledger.file, { force: true }));

  const fakeGh = join(binDir, 'gh');
  writeFileSync(fakeGh, `#!/usr/bin/env node
const args = process.argv.slice(2);
const endpoint = args.find((a, i) => i > 0 && !a.startsWith('-') && !['--method', '-H', '--input'].includes(args[i - 1]));
let body = '';
if (args.includes('--input')) {
  const fs = require('node:fs');
  body = fs.readFileSync(0, 'utf8');
}
if (endpoint === 'graphql') {
  const parsed = JSON.parse(body);
  const payload = parsed.query.includes('addBlockedBy')
    ? { data: { addBlockedBy: { issue: { id: 'I_2', number: 2 }, blockingIssue: { id: 'I_1', number: 1 } } } }
    : { data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } } };
  process.stdout.write('HTTP/1.1 100 Continue\\r\\n\\r\\nHTTP/1.1 200 OK\\r\\nContent-Type: application/json\\r\\n\\r\\n' + JSON.stringify(payload));
} else {
  process.stdout.write('HTTP/1.1 100 Continue\\r\\n\\r\\nHTTP/1.1 200 OK\\r\\nContent-Type: application/json\\r\\n\\r\\n{"permission":"write","user":{"login":"alice"}}');
}
`, 'utf8');
  chmodSync(fakeGh, 0o755);

  const prevPath = process.env.PATH;
  process.env.PATH = `${binDir}${delimiter}${prevPath}`;
  t.after(() => { process.env.PATH = prevPath; });

  const trust = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice' });
  assert.deepEqual(trust, { trusted: true, permission: 'write', reason: 'collaborator' });

  const blk = await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 2 });
  assert.deepEqual(blk, { blocked: false, openBlockers: [], truncated: false, reason: 'clear' });

  const lnk = await linkBlockedBy({ owner: 'octo', repo: 'demo', issueId: 'I_2', blockingIssueId: 'I_1' });
  assert.equal(lnk.linked, true);

  const entries = ledger.read();
  assert.equal(entries.filter(e => e.api === 'rest' && e.repo === 'octo/demo').length, 1);
  assert.equal(entries.filter(e => e.api === 'graphql' && e.repo === 'octo/demo').length, 2);
});


// ---------------------------------------------------------------------------
// Suite 11: R3 Track 1 — Two-Layer Protocol, TOCTOU, A1–A6, B7b & Third-Order
// ---------------------------------------------------------------------------
test('R3 Track 1: A1/S2/S3 multi-stall, B7b double-stall, R1-F4 slow-clock, A2 static, and A3 non-chained (Layer-1 + TOCTOU)', async () => {
  const H = 3600 * 1000, ttl = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z');
  const makeToctouApi = (gh, actor, onBeforePatch) => {
    const base = gh.makeGhApi(actor);
    let fired = false;
    return async req => {
      if (req.method === 'PATCH' && !fired) { fired = true; await onBeforePatch(); }
      return base(req);
    };
  };

  // A1 / S2 / S3: 2nd shorter (6h -> 5h) AND equal (5h -> 5h) stall + zombie HB (both Layer-1 refusal AND millisecond TOCTOU)
  for (const [s1, s2] of [[6, 5], [5, 5]]) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + s1 * H; // Stall #1: uncontested self-recovery appends gap #1
    const hb1 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(hb1.updated, true);
    assert.equal(hb1.claimRecord.staleGaps.length, 1);

    // Stall #2 + millisecond TOCTOU: A reads live claim 1ms before B takes over, A's PATCH lands 1ms after!
    const tTake = t0 + (s1 + s2) * H;
    let cB;
    clk = tTake + 5 * 60_000;
    const hbToctou = await heartbeatClaim({
      owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: hb1.claimRecord, now: () => clk,
      ghApi: makeToctouApi(gh, 'bot-a', async () => {
        const saved = clk; clk = tTake;
        cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
        clk = saved;
      }),
    });
    assert.equal(cB.claimed, true);
    assert.equal(hbToctou.updated, true);
    assert.equal(hbToctou.claimRecord.staleGaps.length, 2); // gap #2 appended, NOT discarded!

    // Subsequent zombie heartbeat refused by Layer 1 (0 PATCHes); coord-b stays owner!
    const muts = gh.mutations.length;
    clk = tTake + 10 * 60_000;
    const zNext = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: hbToctou.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(zNext.updated, false);
    assert.equal(zNext.reason, 'not-owner');
    assert.equal(zNext.owner, 'coord-b');
    assert.equal(gh.mutations.length, muts);
    const relB = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(relB.released, true);
  }

  // B7b: Zombie's 2nd wider stall hours after coord-b takeover (normal Layer-1 refusal AND double-TOCTOU append-only proof)
  {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    let cB;
    clk = t0 + 5 * H + 5 * 60_000;
    const toctou1 = await heartbeatClaim({
      owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk,
      ghApi: makeToctouApi(gh, 'bot-a', async () => {
        const saved = clk; clk = t0 + 5 * H;
        cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
        clk = saved;
      }),
    });
    assert.equal(cB.claimed, true);
    assert.equal(toctou1.claimRecord.staleGaps.length, 1);
    // B stays healthy across 7h, 10h; zombie wakes up at 11h 05m (6h wider stall) -> Layer-1 refuses with 0 PATCHes!
    clk = t0 + 7 * H;
    await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cB.commentId, claimRecord: cB.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    clk = t0 + 10 * H;
    await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cB.commentId, claimRecord: cB.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    clk = t0 + 11 * H + 5 * 60_000;
    const muts = gh.mutations.length;
    const zWide = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: toctou1.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(zWide.updated, false);
    assert.equal(zWide.reason, 'not-owner');
    assert.equal(gh.mutations.length, muts);
    // Even if a 2nd wider gap were appended directly to A's server comment (double-TOCTOU), gap #1 stays preserved -> B stays owner!
    const aServer = gh.comments.find(c => c.id === cA.commentId);
    const aRec = JSON.parse(aServer.body.slice(aServer.body.indexOf('<!-- pdd:claim ') + 15, aServer.body.indexOf(' -->')));
    aRec.lastSeen = new Date(clk).toISOString();
    aRec.staleGaps.push([new Date(t0 + 5 * H + 5 * 60_000).toISOString(), aRec.lastSeen]);
    aServer.body = `<!-- pdd:claim ${JSON.stringify(aRec)} -->`;
    const relB = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(relB.released, true);
  }

  // R1-F4 slow-clock (7m behind) AND A2 static claimRecord (omitting lastSeen) under explicit TOCTOU race
  for (const mode of ['slow-clock', 'static-no-lastSeen']) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    let cB;
    const hbTime = mode === 'slow-clock' ? t0 + 4 * H + 53 * 60_000 : t0 + 5 * H + 5 * 60_000;
    const inputRec = mode === 'static-no-lastSeen'
      ? { issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: new Date(t0).toISOString(), labelEventId: cA.labelEventId, takeoverCount: 0 }
      : cA.claimRecord;
    clk = hbTime;
    await heartbeatClaim({
      owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: inputRec, now: () => clk,
      ghApi: makeToctouApi(gh, 'bot-a', async () => {
        const saved = clk; clk = t0 + 5 * H;
        cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
        clk = saved;
      }),
    });
    assert.equal(cB.claimed, true);
    clk = t0 + 5 * H + 10 * 60_000;
    const relB = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(relB.released, true);
    assert.equal(relB.owner, 'coord-b');
  }

  // A3: Non-chained cA.claimRecord hourly HB loop (both normal & omitUpdatedAt mock) produces 0 staleGaps & defeats rogue takeover
  for (const omitUpdatedAt of [false, true]) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-rogue': 'write' }, now: () => clk, omitUpdatedAt });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    for (const h of [1, 2, 3, 4, 5]) {
      clk = t0 + h * H;
      const hb = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
      assert.equal(hb.updated, true);
      assert.deepEqual(hb.claimRecord.staleGaps, []);
    }
    const rogue = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'rogue', machine: 'r', claimedAt: new Date(t0 + 4.5 * H).toISOString(), lastSeen: new Date(t0 + 4.5 * H).toISOString(), labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: false };
    gh.comments.push({ id: '1800', user: { login: 'bot-rogue' }, created_at: new Date(t0 + 5 * H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(rogue)} -->` });
    const relA = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', leaseTtlMs: ttl, now: () => t0 + 5 * H + 60_000, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(relA.released, true);
    assert.equal(relA.owner, 'coord-a');
  }
});

test('R3 Track 1: A4/S1 replay, A5/S4 orphanGen1 time-bomb, A6/S5 expiry sniper & third-order regressions', async () => {
  const H = 3600 * 1000, ttl = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z');

  // A4 / S1: Backdated claimedAt replay 5h–15h after recovery into visible staleGaps rejected forever via srvC!
  {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-evil': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + 4.5 * H;
    let rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-a') })).claimRecord;
    assert.equal(rec.staleGaps.length, 1);
    for (const h of [5.5, 7.5, 9.5, 13.5, 17.5, 19.5]) {
      clk = t0 + h * H;
      rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => clk, ghApi: gh.makeGhApi('bot-a') })).claimRecord;
    }
    for (const replayH of [9.5, 19.5]) {
      const replay = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-evil', machine: 'e', claimedAt: new Date(t0 + 4.25 * H).toISOString(), lastSeen: new Date(t0 + 4.25 * H).toISOString(), labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: false };
      gh.comments.push({ id: String(1900 + replayH * 10), user: { login: 'bot-evil' }, created_at: new Date(t0 + replayH * H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(replay)} -->` });
    }
    const stillA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0 + 19.5 * H + 60_000, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(stillA.claimed, true);
    assert.equal(stillA.reason, 'already-owned');
  }

  // A5 / S4: Pre-staged future orphanGen1 time-bomb at t=1m (BOTH with and without bomb.created_at) rejected via gen0.created_at upper bound!
  for (const omitBombCreatedAt of [false, true]) {
    const bombRec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-bomb', machine: 'e', claimedAt: new Date(t0 + 4 * H + 60_000).toISOString(), lastSeen: new Date(t0 + 4 * H + 60_000).toISOString(), labelEventId: '500', takeoverCount: 1, supersedesCommentId: null, released: false };
    const gen0Rec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: new Date(t0 + 2 * 60_000).toISOString(), lastSeen: new Date(t0 + 4 * H).toISOString(), staleGaps: [], leaseTtlMs: ttl, labelEventId: '500', takeoverCount: 0, supersedesCommentId: null, released: false };
    const gh = createFakeGithubIssue({
      permissions: { 'bot-a': 'write', 'bot-evil': 'write' },
      initialTimeline: [{ id: '500', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }],
      initialComments: [
        { id: '999', user: { login: 'bot-evil' }, ...(omitBombCreatedAt ? {} : { created_at: new Date(t0 + 60_000).toISOString() }), body: `<!-- pdd:claim ${JSON.stringify(bombRec)} -->` },
        { id: '1000', user: { login: 'bot-a' }, created_at: new Date(t0 + 2 * 60_000).toISOString(), updated_at: new Date(t0 + 4 * H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(gen0Rec)} -->` },
      ],
    });
    const chk = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0 + 4 * H + 10 * 60_000, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(chk.claimed, true);
    assert.equal(chk.reason, 'already-owned');
    assert.equal(chk.commentId, '1000');
  }

  // A6 / S5: Pre-staged expiry sniper at t=1h with claimedAt=8h 05m rejected forever; legitimate coord-b takes over cleanly!
  {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write', 'bot-sniper': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    const sniperRec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-sniper', machine: 's', claimedAt: new Date(t0 + 8 * H + 5 * 60_000).toISOString(), lastSeen: new Date(t0 + 8 * H + 5 * 60_000).toISOString(), labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: false };
    gh.comments.push({ id: '1050', user: { login: 'bot-sniper' }, created_at: new Date(t0 + H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(sniperRec)} -->` });
    clk = t0 + 8 * H + 5 * 60_000;
    const cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(cB.claimed, true);
    assert.equal(cB.reason, 'takeover');
    assert.equal(cB.owner, 'coord-b');
  }

  // Third-order 1: Custom 60s TTL inherited by 6-arg heartbeatClaim (chained & static) AND releaseClaim (with & without commentId)
  {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: 60_000, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + 120_000;
    const cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: 60_000, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(cB.claimed, true);
    const staticA = { issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: new Date(t0).toISOString(), labelEventId: cA.labelEventId, takeoverCount: 0 };
    const muts = gh.mutations.length;
    clk = t0 + 150_000;
    assert.equal((await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: staticA, now: () => clk, ghApi: gh.makeGhApi('bot-a') })).reason, 'not-owner');
    assert.equal((await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', now: () => clk, ghApi: gh.makeGhApi('bot-a') })).reason, 'not-owner');
    assert.equal(gh.mutations.length, muts);
    assert.equal((await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', now: () => clk, ghApi: gh.makeGhApi('bot-b') })).released, true);
  }

  // Third-order 2: 1000-entry staleGaps DoS rejected + 20 consecutive stalls capped to last 16 + backward clock monotonicity + slow-clock reader
  {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    const dosRec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'dos', machine: 'e', claimedAt: new Date(t0 + 5 * H).toISOString(), lastSeen: new Date(t0 + 5 * H).toISOString(), staleGaps: Array.from({ length: 1000 }, () => [new Date(t0).toISOString(), new Date(t0 + H).toISOString()]), labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: false };
    gh.comments.push({ id: '9999', user: { login: 'bot-b' }, created_at: new Date(t0 + 5 * H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(dosRec)} -->` });
    let rec = cA.claimRecord;
    for (let i = 1; i <= 20; i += 1) {
      clk = t0 + i * 5 * H;
      rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => clk, ghApi: gh.makeGhApi('bot-a') })).claimRecord;
    }
    assert.equal(rec.staleGaps.length, 16);
    assert.equal(rec.staleGaps[0][0], new Date(t0 + 4 * 5 * H).toISOString());
    assert.equal(rec.staleGaps[15][1], new Date(t0 + 20 * 5 * H).toISOString());

    // Backward clock step (nowMs = prev - 1h) NEVER rewinds lastSeen (both with updated_at AND omitUpdatedAt), and slow-clock reader sees healthy claim!
    const lastIso = rec.lastSeen;
    clk = t0 + 20 * 5 * H - H;
    const bw = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    assert.equal(bw.updated, true);
    assert.equal(bw.lastSeen, lastIso);
    const slowRead = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(slowRead.claimed, false);
    assert.equal(slowRead.reason, 'already-claimed');
    const ghNoU = createFakeGithubIssue({ permissions: { 'bot-a': 'write' }, now: () => t0, omitUpdatedAt: true });
    const cNoU = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0, ghApi: ghNoU.makeGhApi('bot-a') });
    const hbNoU1 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cNoU.commentId, claimRecord: cNoU.claimRecord, now: () => t0 + 2 * H, ghApi: ghNoU.makeGhApi('bot-a') });
    const hbNoU2 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cNoU.commentId, claimRecord: hbNoU1.claimRecord, now: () => t0 + H, ghApi: ghNoU.makeGhApi('bot-a') });
    assert.equal(hbNoU2.lastSeen, hbNoU1.lastSeen);
  }

  // Third-order 3: heartbeatClaim on released-with-label / unlabeled / superseded+released; pre-release sniper; PATCH-only mock fail-closed
  {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write', 'bot-sniper': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    // Pre-stage sniper at t=1h targeting future release at t=2h 05m
    const preRelSniper = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'sniper', machine: 's', claimedAt: new Date(t0 + 2 * H + 10 * 60_000).toISOString(), lastSeen: new Date(t0 + 2 * H + 10 * 60_000).toISOString(), labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: false };
    gh.comments.push({ id: '1050', user: { login: 'bot-sniper' }, created_at: new Date(t0 + H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify(preRelSniper)} -->` });
    // Mark A released while label still present -> sniper rejected, heartbeatClaim refuses not-owner (0 PATCHes), legitimate B can take over!
    clk = t0 + 2 * H + 5 * 60_000;
    const aSrv = gh.comments.find(c => c.id === cA.commentId);
    aSrv.body = `<!-- pdd:claim ${JSON.stringify({ ...cA.claimRecord, lastSeen: new Date(clk).toISOString(), released: true })} -->`;
    aSrv.updated_at = new Date(clk).toISOString();
    const muts = gh.mutations.length;
    assert.equal((await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk, ghApi: gh.makeGhApi('bot-a') })).reason, 'not-owner');
    assert.equal(gh.mutations.length, muts);
    clk = t0 + 2 * H + 10 * 60_000;
    const cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(cB.claimed, true);
    assert.equal(cB.owner, 'coord-b');
    // After B releases (unlabeled), both A and B heartbeats return not-claimed with 0 PATCHes
    await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', now: () => clk + 1000, ghApi: gh.makeGhApi('bot-b') });
    const mutsAfterRel = gh.mutations.length;
    assert.equal((await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk + 2000, ghApi: gh.makeGhApi('bot-a') })).reason, 'not-claimed');
    assert.equal((await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cB.commentId, claimRecord: cB.claimRecord, now: () => clk + 2000, ghApi: gh.makeGhApi('bot-b') })).reason, 'not-claimed');
    assert.equal(gh.mutations.length, mutsAfterRel);
    // PATCH-only mock fails closed (invalid_response, 0 PATCHes) instead of blind PATCH
    let patches = 0;
    const patchOnlyApi = async ({ method }) => { if (method === 'PATCH') patches += 1; return { id: 1000 }; };
    await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk, ghApi: patchOnlyApi }), { code: 'invalid_response' });
    assert.equal(patches, 0);
  }
});

// ---------------------------------------------------------------------------
// Suite 12: R3 Track 2 Finding 3 — Truncated 1xx & 1xx+JSON Smuggling Fail-Closed
// ---------------------------------------------------------------------------
test('R3 Track 2 Finding 3: truncated 1xx, HTTP/2 100, chained 100+103, and 100+JSON smuggling fail closed', async (t) => {
  const dir = makeTempDir(t, 'pdd-v2-f3-');
  const binDir = join(dir, 'bin');
  mkdirSync(binDir, { recursive: true });
  const fakeGh = join(binDir, 'gh');
  writeFileSync(fakeGh, `#!/usr/bin/env node
process.stdout.write(process.env.FAKE_GH_OUT || '');
`, 'utf8');
  chmodSync(fakeGh, 0o755);

  const prevPath = process.env.PATH;
  process.env.PATH = `${binDir}${delimiter}${prevPath}`;
  t.after(() => { process.env.PATH = prevPath; delete process.env.FAKE_GH_OUT; });

  const badPayloads = [
    'HTTP/1.1 100 Continue\r\n\r\n',
    'HTTP/2 100\n\n',
    'HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\n\r\n',
    'HTTP/1.1 100 Continue\r\n\r\n{"permission":"write","user":{"login":"alice"}}',
  ];
  const rec = { issueNumber: 42, coordinatorId: 'c', machine: 'm', claimedAt: '2026-11-26T00:00:00.000Z', labelEventId: '500', takeoverCount: 0, supersedesCommentId: null };
  for (const raw of badPayloads) {
    process.env.FAKE_GH_OUT = raw;
    assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice' }), { trusted: false, permission: null, reason: 'api_error' });
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 42 })).blocked, true);
    await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: rec }), err => err.status === 100 || err.status === 103);
    await assert.rejects(() => releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c' }), err => err.status === 100 || err.status === 103);
  }

  // Valid chained HTTP/2 100 + 200 AND raw JSON without HTTP status line still succeed
  process.env.FAKE_GH_OUT = 'HTTP/2 100\n\nHTTP/2 200\n\n{"permission":"write","user":{"login":"alice"}}';
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice' }), { trusted: true, permission: 'write', reason: 'collaborator' });
  process.env.FAKE_GH_OUT = '{"permission":"admin","user":{"login":"alice"}}';
  assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice' }), { trusted: true, permission: 'admin', reason: 'collaborator' });
});

// ---------------------------------------------------------------------------
// Suite 13: R3 Track 2 Finding 4 — Full-File Object.prototype Pollution Immunity
// ---------------------------------------------------------------------------
test('R3 Track 2 Finding 4: full-file Object.prototype pollution immunity across transport, claims, locks, GraphQL, and bundles', async (t) => {
  const sparseArray = len => { const a = []; a.length = len; return a; };
  const withProto = async (props, fn) => {
    for (const [k, v] of Object.entries(props)) Object.defineProperty(Object.prototype, k, { value: v, configurable: true, writable: true, enumerable: true });
    try { return await fn(); } finally { for (const k of Object.keys(props)) delete Object.prototype[k]; }
  };

  // 1. unwrapEnvelope auth escalation + opts.trustedUsers + sparse trustedUsers + e.status=404
  await withProto({ status: 200, data: { permission: 'admin', user: { login: 'mallory' } }, trustedUsers: ['mallory'], 0: 'mallory' }, async () => {
    const r1 = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'mallory', ghApi: async () => ({ permission: 'read', user: { login: 'mallory' } }) });
    assert.deepEqual(r1, { trusted: false, permission: 'read', reason: 'untrusted_permission' });
    const r2 = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'mallory', trustedUsers: sparseArray(2), ghApi: async () => ({ permission: 'read', user: { login: 'mallory' } }) });
    assert.deepEqual(r2, { trusted: false, permission: 'read', reason: 'untrusted_permission' });
  });
  await withProto({ status: 404 }, async () => {
    const r = await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'bob', ghApi: async () => { throw new Error('500 boom'); } });
    assert.deepEqual(r, { trusted: false, permission: null, reason: 'api_error' });
  });

  // 2. findCurrentEpoch wipeout, activeOf missing created_at, isValidClaim sup, sparse comments, POST comment missing id
  const t0 = Date.parse('2026-11-26T00:00:00.000Z');
  await withProto({ label: { name: 'pdd:working' }, event: 'unlabeled', created_at: '2020-01-01T00:00:00.000Z', supersedesCommentId: '1000', id: '9999', 0: { id: '777', user: { login: 'bot-a' }, body: 'injected' } }, async () => {
    const ghEpoch = createFakeGithubIssue({
      permissions: { 'bot-a': 'write' },
      initialTimeline: [
        { id: '500', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' } },
        { id: '501' },
      ],
    });
    const res = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm', now: () => t0 + 5 * 3600 * 1000, ghApi: ghEpoch.makeGhApi('bot-a') });
    assert.equal(res.claimed, false);
    assert.equal(res.reason, 'already-claimed');
    assert.equal(ghEpoch.mutations.length, 0);

    const fc = await filterTrustedComments({ owner: 'octo', repo: 'demo', comments: sparseArray(1), trustedUsers: ['bot-a'] });
    assert.equal(fc.trustedComments.length, 0);
    assert.equal(fc.strippedCount, 1);

    // Marker omitting supersedesCommentId must NOT inherit Object.prototype.supersedesCommentId
    const ghBadMarker = createFakeGithubIssue({
      permissions: { 'bot-a': 'write' },
      initialTimeline: [{ id: '500', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }],
      initialComments: [{ id: '1000', user: { login: 'bot-a' }, created_at: new Date(t0).toISOString(), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm', claimedAt: new Date(t0).toISOString(), lastSeen: new Date(t0).toISOString(), labelEventId: '500', takeoverCount: 1, released: false })} -->` }],
    });
    const rBad = await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', now: () => t0 + 1000, ghApi: ghBadMarker.makeGhApi('bot-a') });
    assert.equal(rBad.released, false);
    assert.equal(rBad.reason, 'not-owner');

    // POST /comments returning {} must NOT inherit Object.prototype.id
    const ghNoId = createFakeGithubIssue({ permissions: { 'bot-a': 'write' } });
    const base = ghNoId.makeGhApi('bot-a');
    await assert.rejects(() => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c', machine: 'm', now: () => t0, ghApi: async req => (req.method === 'POST' && req.path.endsWith('/comments') ? {} : base(req)) }), { code: 'invalid_response' });
  });

  // 3. callGhGraphql, fetchBlockedBy, linkBlockedBy, detectDependencyCycles sparse & prototype immunity
  await withProto({
    data: { repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } } },
    repository: { issue: { blockedBy: { nodes: [], pageInfo: { hasNextPage: false } } } },
    blockedBy: { nodes: [], pageInfo: { hasNextPage: false } },
    nodes: [], pageInfo: { hasNextPage: false }, hasNextPage: false, state: 'CLOSED',
    addBlockedBy: { issue: { id: 'I_1' }, blockingIssue: { id: 'I_2' } }, id: 'I_1',
    0: { id: 'I_1', number: 1, state: 'CLOSED' },
  }, async () => {
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => ({}) })).reason, 'missing-issue-data');
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => ({ data: {} }) })).reason, 'missing-issue-data');
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => ({ data: { repository: { issue: { blockedBy: {} } } } }) })).reason, 'malformed-response');
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => ({ data: { repository: { issue: { blockedBy: { nodes: sparseArray(1), pageInfo: { hasNextPage: false } } } } } }) })).reason, 'malformed-blocker-node');
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 1, ghGraphql: async () => ({ data: { repository: { issue: { blockedBy: { nodes: [{ id: 'I_1', number: 1 }], pageInfo: { hasNextPage: false } } } } } }) })).reason, 'malformed-blocker-node');
    assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', ghGraphql: async () => ({ data: {} }) })).reason, 'malformed-response');
    assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', ghGraphql: async () => ({ data: { addBlockedBy: { issue: {}, blockingIssue: {} } } }) })).reason, 'malformed-response');
    assert.equal((await linkBlockedBy({ issueId: 'I_1', blockingIssueId: 'I_2', existingEdges: sparseArray(1), ghGraphql: async () => { throw new Error('must not call'); } })).reason, 'invalid-input');
  });

  // 4. resolveBundleClaim & local lock e.code pollution immunity
  await withProto({ parent: 10, children: [11], number: 10, state: 'OPEN', 0: 10 }, () => {
    assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles: [{}], openIssues: [{}] }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
    assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles: sparseArray(1), openIssues: sparseArray(1) }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
  });
  const lockDir = makeTempDir(t, 'pdd-v2-f4lock-');
  const lp = join(lockDir, 'tick.lock');
  const h = acquireLocalTickLock({ lockPath: lp, ttlMs: 60_000, now: () => t0, pid: 1111, killFn: () => {} });
  assert.equal(h.acquired, true);
  await withProto({ code: 'ESRCH' }, () => {
    const busy = acquireLocalTickLock({ lockPath: lp, ttlMs: 60_000, now: () => t0 + 1000, pid: 2222, killFn: () => { throw new Error('generic'); } });
    assert.equal(busy.acquired, false);
    assert.equal(busy.reason, 'locked');
  });
  await withProto({ code: 'ENOENT' }, () => {
    const relErr = releaseLocalTickLock(h, { now: () => { throw new Error('clock crash'); }, killFn: () => {} });
    assert.deepEqual(relErr, { released: false, reason: 'release_error' });
  });
  assert.equal(releaseLocalTickLock(h, { now: () => t0 + 2000, killFn: () => {} }).released, true);
});

// ---------------------------------------------------------------------------
// Suite 14: R3 Track 2 Finding 5 — A7a, A7b, R2-G2, and A8 Linear Recovery
// ---------------------------------------------------------------------------
test('R3 Track 2 Finding 5: A7a epoch fallback, A7b tc>1 non-null sup, R2-G2 undefined dual-key edges, and A8 O(N) recovery', async () => {
  const H = 3600 * 1000, ttl = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z');

  // A7a: Trusted 2099 comment omitting BOTH created_at and updated_at clamps to epoch.created_at and expires at t0+5h!
  const ghA7a = createFakeGithubIssue({
    permissions: { 'bot-a': 'write', 'bot-b': 'write' },
    initialTimeline: [{ id: '900', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }],
    initialComments: [{
      id: '1000', user: { login: 'bot-a' },
      body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-2099', machine: 'm', claimedAt: '2099-01-01T00:00:00.000Z', lastSeen: '2099-01-01T00:00:00.000Z', labelEventId: '900', takeoverCount: 0, supersedesCommentId: null, released: false })} -->`,
    }],
  });
  const rescueA7a = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => t0 + 5 * H, ghApi: ghA7a.makeGhApi('bot-b') });
  assert.equal(rescueA7a.claimed, true);
  assert.equal(rescueA7a.reason, 'takeover');

  // A7b: Marker with takeoverCount: 2 and supersedesCommentId: null is rejected by isValidClaim (ignored in claim resolution)
  const ghA7b = createFakeGithubIssue({
    permissions: { 'bot-a': 'write', 'bot-b': 'write' },
    initialTimeline: [{ id: '901', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }],
    initialComments: [
      { id: '1000', user: { login: 'bot-a' }, created_at: new Date(t0).toISOString(), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm', claimedAt: new Date(t0).toISOString(), lastSeen: new Date(t0).toISOString(), labelEventId: '901', takeoverCount: 0, supersedesCommentId: null, released: false })} -->` },
      { id: '1001', user: { login: 'bot-b' }, created_at: new Date(t0 + 5 * H).toISOString(), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm', claimedAt: new Date(t0 + 5 * H).toISOString(), lastSeen: new Date(t0 + 5 * H).toISOString(), labelEventId: '901', takeoverCount: 2, supersedesCommentId: null, released: false })} -->` },
    ],
  });
  const a7bRes = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm', leaseTtlMs: ttl, now: () => t0 + H, ghApi: ghA7b.makeGhApi('bot-a') });
  assert.equal(a7bRes.claimed, true);
  assert.equal(a7bRes.reason, 'already-owned');

  // R2-G2: Explicit undefined optional fields in dual-key existingEdges work cleanly while partial/null still throw TypeError!
  assert.deepEqual(
    detectDependencyCycles([
      { issueId: 'I_2', blockingIssueId: 'I_1', issueNumber: undefined, blockingIssueNumber: undefined },
      ['I_1', 'I_2'],
    ]),
    { hasCycle: true, cycles: [['I_1', 'I_2', 'I_1']] },
  );
  const g2Link = await linkBlockedBy({
    owner: 'octo', repo: 'demo', issueId: 'I_1', blockingIssueId: 'I_2',
    existingEdges: [{ issueId: 'I_2', blockingIssueId: 'I_1', issueNumber: undefined, blockingIssueNumber: undefined }],
    ghGraphql: async () => { throw new Error('must not be called'); },
  });
  assert.equal(g2Link.linked, false);
  assert.equal(g2Link.reason, 'cycle-detected');
  assert.throws(() => detectDependencyCycles([{ issueId: 'I_1', blockingIssueId: 'I_2', issueNumber: 1, blockingIssueNumber: undefined }]), TypeError);
  assert.throws(() => detectDependencyCycles([{ issueId: 'I_1', blockingIssueId: 'I_2', issueNumber: null, blockingIssueNumber: null }]), TypeError);
  assert.throws(() => detectDependencyCycles([{ issueNumber: undefined, blockingIssueNumber: undefined }]), TypeError);

  // A8: Unclosed prose prefix + raw unescaped '<!-- pdd:claim ' inside JSON string recovers cleanly AND 210k adversarial ReDoS stays linear!
  const rawRec = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'x <!-- pdd:claim y', machine: 'm', claimedAt: new Date(t0).toISOString(), lastSeen: new Date(t0).toISOString(), labelEventId: '902', takeoverCount: 0, supersedesCommentId: null, released: false };
  const ghA8 = createFakeGithubIssue({
    permissions: { 'bot-a': 'write' },
    initialTimeline: [{ id: '902', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: new Date(t0).toISOString() }],
    initialComments: [{ id: '1000', user: { login: 'bot-a' }, created_at: new Date(t0).toISOString(), body: `unclosed <!-- pdd:claim prose\n\n<!-- pdd:claim ${JSON.stringify(rawRec)} -->` }],
  });
  const a8Own = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'x <!-- pdd:claim y', machine: 'm', leaseTtlMs: ttl, now: () => t0 + 1000, ghApi: ghA8.makeGhApi('bot-a') });
  assert.equal(a8Own.claimed, true);
  assert.equal(a8Own.reason, 'already-owned');

  // 210,000-char nested adversarial input completes in < 500ms (guaranteed O(N) linear time)
  ghA8.comments[0].body = `${'<!-- pdd:claim {"a":"'.repeat(10_000)}"} -->`;
  const tStart = Date.now();
  const a8Dos = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm', leaseTtlMs: ttl, now: () => t0 + 1000, ghApi: ghA8.makeGhApi('bot-a') });
  assert.equal(a8Dos.claimed, false);
  assert.ok(Date.now() - tStart < 500, 'parseClaimMarker must stay strictly linear on 210k adversarial prefix spam');
});

// Suite 15: R4 Remediation — Per-Link TTL (E1a–E3b, P7), Slow-Clock A4, E4 & Fix 5
test('R4 Fix 1: per-active-link persisted leaseTtlMs blocks E1a–E1f, E2a–E2b and fixes E3a–E3b & P7', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write', 'bot-c': 'write', 'bot-r': 'write', 'bot-x': 'write' };
  const mkRec = ov => ({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-r', machine: 'm-r', claimedAt: iso(t0), lastSeen: iso(t0), staleGaps: [], leaseTtlMs: 1000, labelEventId: '500', takeoverCount: 1, supersedesCommentId: null, released: false, ...ov });
  const postRec = (gh, actor, rec) => gh.makeGhApi(actor)({ method: 'POST', path: 'repos/octo/demo/issues/42/comments', body: { body: `<!-- pdd:claim ${JSON.stringify(rec)} -->` } });
  // E1a & E1f: rogue Gen-1 (leaseTtlMs: 1/1000) or explicit releaseClaim({ leaseTtlMs: 1 }) at 2s/6s vs live 4h gen0 -> not-owner, 0 label deletes
  for (const [delay, rogueTtl, explicitRelTtl] of [[2 * S, 1000, undefined], [6 * S, 1, undefined], [6 * S, TTL, 1]]) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), cA = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: TTL, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + delay - S;
    const rPost = await postRec(gh, 'bot-r', mkRec({ claimedAt: iso(clk), lastSeen: iso(clk), leaseTtlMs: rogueTtl, labelEventId: String(cA.labelEventId), supersedesCommentId: String(cA.commentId) }));
    clk = t0 + delay;
    const relR = await releaseClaim({ ...base, coordinatorId: 'coord-r', commentId: rPost.id, ...(explicitRelTtl !== undefined ? { leaseTtlMs: explicitRelTtl } : {}), now: () => clk, ghApi: gh.makeGhApi('bot-r') });
    assert.deepEqual([relR.released, relR.reason, relR.owner, gh.hasLabel(), gh.mutations.filter(m => m.method === 'DELETE' && m.path.includes('/labels/')).length], [false, 'not-owner', 'coord-a', true, 0]);
  }
  // E1b: rogue Gen-1 (leaseTtlMs: 1000) calling releaseClaim({ commentId }) at 2s vs brand-new orphan -> not-owner, label intact
  let clk = t0 + S;
  const gh1b = createFakeGithubIssue({ permissions: perms, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }], now: () => clk });
  const r1b = await postRec(gh1b, 'bot-r', mkRec({ claimedAt: iso(clk), lastSeen: iso(clk), labelEventId: '800' }));
  clk = t0 + 2 * S;
  const rel1b = await releaseClaim({ ...base, coordinatorId: 'coord-r', commentId: r1b.id, now: () => clk, ghApi: gh1b.makeGhApi('bot-r') });
  assert.deepEqual([rel1b.released, rel1b.reason, gh1b.hasLabel()], [false, 'not-owner', true]);
  // E1c: rogue Gen-1 heartbeatClaim (with & without claimRecord.leaseTtlMs: 1000) at 6s vs live 4h gen0 -> not-owner, 0 PATCHes
  for (const includeRecTtl of [true, false]) {
    clk = t0;
    const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), cA = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: TTL, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + 2 * S;
    const rRec = mkRec({ claimedAt: iso(clk), lastSeen: iso(clk), labelEventId: String(cA.labelEventId), supersedesCommentId: String(cA.commentId) });
    const rPost = await postRec(gh, 'bot-r', rRec), patches = gh.mutations.filter(m => m.method === 'PATCH').length;
    clk = t0 + 6 * S;
    const hbR = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: rPost.id, claimRecord: includeRecTtl ? rRec : { ...rRec, leaseTtlMs: undefined }, now: () => clk, ghApi: gh.makeGhApi('bot-r') });
    assert.deepEqual([hbR.updated, hbR.reason, hbR.owner, gh.mutations.filter(m => m.method === 'PATCH').length], [false, 'not-owner', 'coord-a', patches]);
  }
  // E1d, P7 & E3b: 60s vs live 4h -> already-claimed; default 4h vs crashed 60s -> takeover + gen1 HB & release succeed
  clk = t0; const gh1d = createFakeGithubIssue({ permissions: perms, now: () => clk });
  await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: TTL, now: () => clk, ghApi: gh1d.makeGhApi('bot-a') });
  clk = t0 + 2 * M; const blk = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: 60_000, now: () => clk, ghApi: gh1d.makeGhApi('bot-b') });
  assert.deepEqual([blk.claimed, blk.reason, blk.owner], [false, 'already-claimed', 'coord-a']);
  clk = t0; const ghP7 = createFakeGithubIssue({ permissions: perms, now: () => clk });
  await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: 60_000, now: () => clk, ghApi: ghP7.makeGhApi('bot-a') });
  clk = t0 + 2 * M; const bTake = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', now: () => clk, ghApi: ghP7.makeGhApi('bot-b') });
  assert.deepEqual([bTake.claimed, bTake.reason, bTake.claimRecord.leaseTtlMs], [true, 'takeover', TTL]);
  clk = t0 + 3 * M; const hbB = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: bTake.commentId, claimRecord: bTake.claimRecord, now: () => clk, ghApi: ghP7.makeGhApi('bot-b') });
  assert.deepEqual([hbB.updated, hbB.owner, hbB.claimRecord.leaseTtlMs], [true, 'coord-b', TTL]);
  assert.equal((await releaseClaim({ ...base, coordinatorId: 'coord-b', commentId: bTake.commentId, now: () => clk + S, ghApi: ghP7.makeGhApi('bot-b') })).released, true);
  // E1e / E3a: honest mixed-TTL chain (4h -> 60s -> 60s) releaseClaim without commentId/leaseTtlMs succeeds
  clk = t0; const gh3a = createFakeGithubIssue({ permissions: perms, now: () => clk });
  await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: TTL, now: () => clk, ghApi: gh3a.makeGhApi('bot-a') });
  clk = t0 + 5 * H; assert.equal((await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: 60_000, now: () => clk, ghApi: gh3a.makeGhApi('bot-b') })).claimed, true);
  clk = t0 + 5 * H + 2 * M; assert.equal((await claimIssue({ ...base, coordinatorId: 'coord-c', machine: 'm-c', leaseTtlMs: 60_000, now: () => clk, ghApi: gh3a.makeGhApi('bot-c') })).claimed, true);
  const relC = await releaseClaim({ ...base, coordinatorId: 'coord-c', now: () => clk + 5 * S, ghApi: gh3a.makeGhApi('bot-c') });
  assert.deepEqual([relC.released, relC.owner], [true, 'coord-c']);
  // E2a & E2b: rejected non-actor/junk matched[0] (leaseTtlMs: 1e15 or 1) is ignored
  clk = t0 + 5 * H; const gh2a = createFakeGithubIssue({ permissions: perms, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }], initialComments: [{ id: '900', user: { login: 'bot-x' }, created_at: iso(t0), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ coordinatorId: 'junk', takeoverCount: 0, leaseTtlMs: 1e15, labelEventId: '800' }))} -->` }], now: () => clk });
  assert.equal((await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', now: () => clk, ghApi: gh2a.makeGhApi('bot-b') })).claimed, true);
  assert.equal((await releaseClaim({ ...base, coordinatorId: 'coord-b', now: () => clk + S, ghApi: gh2a.makeGhApi('bot-b') })).released, true);
  const gh2b = createFakeGithubIssue({ permissions: perms, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }], initialComments: [{ id: '900', user: { login: 'bot-x' }, created_at: iso(t0), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ coordinatorId: 'junk', takeoverCount: 0, leaseTtlMs: 1, labelEventId: '800' }))} -->` }, { id: '901', user: { login: 'bot-r' }, created_at: iso(t0 + S), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ claimedAt: iso(t0 + S), lastSeen: iso(t0 + S), leaseTtlMs: 1, labelEventId: '800' }))} -->` }], now: () => t0 + 2 * S });
  const rel2b = await releaseClaim({ ...base, coordinatorId: 'coord-r', now: () => t0 + 2 * S, ghApi: gh2b.makeGhApi('bot-r') });
  assert.deepEqual([rel2b.released, rel2b.reason, gh2b.hasLabel()], [false, 'not-owner', true]);
});
test('R4 Fix 2 & Fix 3: slow-clock A4 replay defense (5m01s, 5m10s double-claim, 7m, 2h, dual-20m) and E4 adaptive fSkewOf', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  for (const [lagA, lagB, replayRel] of [[0, 5 * M + S, false], [0, 5 * M + 10 * S, true], [0, 7 * M, false], [0, 2 * H, true], [0, 2 * H, false], [20 * M, 20 * M, true]]) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write', 'bot-r': 'write' }, now: () => clk });
    const cA = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: TTL, now: () => clk - lagA, ghApi: gh.makeGhApi('bot-a') });
    let rec = cA.claimRecord;
    for (const h of [4.5, 5.5, 7.5, 9.5]) { clk = t0 + h * H; rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => clk - lagA, ghApi: gh.makeGhApi('bot-a') })).claimRecord; }
    await gh.makeGhApi('bot-r')({ method: 'POST', path: 'repos/octo/demo/issues/42/comments', body: { body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'thief', machine: 'm-t', claimedAt: iso(t0 + 4.2 * H - lagA), lastSeen: iso(clk), staleGaps: [], leaseTtlMs: TTL, labelEventId: String(cA.labelEventId), takeoverCount: 1, supersedesCommentId: String(cA.commentId), released: replayRel })} -->` } });
    clk = t0 + 9.5 * H + 5 * S;
    const bPoll = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: TTL, now: () => clk - lagB, ghApi: gh.makeGhApi('bot-b') });
    assert.deepEqual([bPoll.claimed, bPoll.owner, bPoll.reason], [false, 'coord-a', 'already-claimed']);
    clk = t0 + 9.5 * H + 15 * S;
    assert.equal((await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: rec, now: () => clk - lagB, ghApi: gh.makeGhApi('bot-a') })).updated, true);
    assert.equal((await releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-a', now: () => clk - lagB, ghApi: gh.makeGhApi('bot-a') })).released, true);
  }
  const inflated = { v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: iso(t0), lastSeen: iso(t0 + 4 * M + 59 * S), staleGaps: [], leaseTtlMs: 60_000, labelEventId: '500', takeoverCount: 0, supersedesCommentId: null, released: false };
  let clk = t0 + 30 * S;
  const gh4 = createFakeGithubIssue({ permissions: { 'bot-a': 'write', 'bot-b': 'write' }, initialTimeline: [{ id: '500', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }], initialComments: [{ id: '1000', user: { login: 'bot-a' }, created_at: iso(t0), updated_at: iso(t0), body: `<!-- pdd:claim ${JSON.stringify(inflated)} -->` }], now: () => clk });
  const hbA = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: { issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: iso(t0), labelEventId: '500', takeoverCount: 0, supersedesCommentId: null }, now: () => clk, ghApi: gh4.makeGhApi('bot-a') });
  assert.deepEqual([hbA.updated, hbA.lastSeen], [true, iso(t0 + 30 * S)]);
  gh4.comments[0].body = `<!-- pdd:claim ${JSON.stringify(inflated)} -->`; gh4.comments[0].updated_at = iso(t0); clk = t0 + 3 * M;
  const cB = await claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: 60_000, now: () => clk, ghApi: gh4.makeGhApi('bot-b') });
  assert.deepEqual([cB.claimed, cB.reason, cB.owner], [true, 'takeover', 'coord-b']);
});
test('R4 Fix 4 & Fix 5: shell:false in resolvePinnedRepo, resolveBundleClaim iterator guard, truncated HTTP headers & resolveNow bounds', async (t) => {
  const gitDir = makeTempDir(t, 'pdd-v2-shell-'); gitRun(gitDir, ['init']); gitRun(gitDir, ['remote', 'add', 'origin', 'https://github.com/octo/demo.git']);
  Object.defineProperty(Object.prototype, 'shell', { value: true, configurable: true, writable: true });
  try { assert.deepEqual(resolvePinnedRepo({ cwd: gitDir }), { owner: 'octo', repo: 'demo', fullName: 'octo/demo' }); } finally { delete Object.prototype.shell; }
  Object.defineProperty(Object.prototype, Symbol.iterator, { value: function* () { yield 10; yield 11; }, configurable: true, writable: true });
  try {
    assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles: [{ parent: 10, children: [11] }], openIssues: new Date() }), { skipAsBundledChild: false, parentIssue: null, bundledChildren: [] });
    assert.deepEqual(resolveBundleClaim({ issueNumber: 11, bundles: [{ parent: 10, children: [11] }], openIssues: new Set([10, 11]) }), { skipAsBundledChild: true, parentIssue: 10, bundledChildren: [] });
  } finally { delete Object.prototype[Symbol.iterator]; }
  const shimDir = makeTempDir(t, 'pdd-v2-trunc-hdr-'), binDir = join(shimDir, 'bin'), fakeGh = join(binDir, 'gh'), prevPath = process.env.PATH;
  mkdirSync(binDir, { recursive: true }); writeFileSync(fakeGh, '#!/usr/bin/env node\nprocess.stdout.write(process.env.FAKE_GH_OUT || "");\n', 'utf8'); chmodSync(fakeGh, 0o755);
  process.env.PATH = `${binDir}${delimiter}${prevPath}`; t.after(() => { process.env.PATH = prevPath; delete process.env.FAKE_GH_OUT; });
  const rec = { issueNumber: 42, coordinatorId: 'c', machine: 'm', claimedAt: '2026-11-26T00:00:00.000Z', labelEventId: '500', takeoverCount: 0, supersedesCommentId: null }, neverApi = async () => { throw new Error('no'); };
  for (const trunc of ['HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nX-Foo: 1', 'HTTP/1.1 200 OK\r\nX-Foo: 1']) {
    process.env.FAKE_GH_OUT = trunc;
    assert.deepEqual(await isTrustedCollaborator({ owner: 'octo', repo: 'demo', login: 'alice' }), { trusted: false, permission: null, reason: 'api_error' });
    assert.equal((await fetchBlockedBy({ owner: 'octo', repo: 'demo', issueNumber: 42 })).blocked, true);
    await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: rec }), { code: 'invalid_response' });
    await assert.rejects(() => releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c' }), { code: 'invalid_response' });
  }
  for (const badNow of [8.64e15 + 1, -8.64e15 - 1]) {
    await assert.rejects(() => claimIssue({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c', machine: 'm', now: () => badNow, ghApi: neverApi }), { code: 'invalid_time' });
    await assert.rejects(() => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: '1000', claimRecord: rec, now: () => badNow, ghApi: neverApi }), { code: 'invalid_time' });
    await assert.rejects(() => releaseClaim({ owner: 'octo', repo: 'demo', issueNumber: 42, coordinatorId: 'c', now: () => badNow, ghApi: neverApi }), { code: 'invalid_time' });
    assert.throws(() => acquireLocalTickLock({ lockPath: join(shimDir, 't.lock'), now: () => badNow }), { code: 'invalid_time' });
  }
});

// Suite 16: R5 Remediation — activeOf/clampTs Skew (CASE_A1–A4), orphanGen1 TTL (F1a–F1c), Proto released (F2), staleGaps Clamp (2.6_G1–G3)
test('R5 Fix 1: activeOf server consistency & clampTs zSkew prevent CASE_A1, CASE_A2, CASE_A4 (4h & 60s), and CASE_A3 split-brain', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z');
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write', 'bot-c': 'write' };
  // CASE_A1 (4h, +5m01s vs -5m10s), CASE_A2 (60s, +16s vs -5m01s), CASE_A3 (4h omitUpdatedAt, 0ms vs -7m)
  for (const [ttl, sA, sB, steps, pollOff, omitUpdatedAt] of [
    [TTL, 5 * M + S, -(5 * M + 10 * S), [60 * M, 120 * M, 180 * M, 240 * M, 250 * M], 250 * M + 5 * S, false],
    [60 * S, 16 * S, -(5 * M + S), [30 * S, 90 * S, 150 * S, 210 * S, 270 * S, 330 * S, 390 * S], 390 * S, false],
    [TTL, 0, -(7 * M), [60 * M, 120 * M, 180 * M, 240 * M, 250 * M], 250 * M + 5 * S, true],
  ]) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: perms, now: () => clk, omitUpdatedAt });
    const a = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk + sA, ghApi: gh.makeGhApi('bot-a') });
    let rec = a.claimRecord;
    for (const off of steps) { clk = t0 + off; rec = (await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: a.commentId, claimRecord: rec, now: () => clk + sA, ghApi: gh.makeGhApi('bot-a') })).claimRecord; }
    clk = t0 + pollOff;
    const b = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk + sB, ghApi: gh.makeGhApi('bot-b') });
    assert.deepEqual([b.claimed, b.owner, b.reason, gh.hasLabel()], [false, 'coord-a', 'already-claimed', true]);
    clk += 5 * S;
    assert.equal((await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: a.commentId, claimRecord: rec, now: () => clk + sA, ghApi: gh.makeGhApi('bot-a') })).updated, true);
  }
  // CASE_A4 (4h & 60s): brand-new Gen-1 takeover with 0 heartbeats protected 5s later against 5m10s-slow reader
  for (const [ttl, sB, tTake] of [[TTL, 5 * M + S, 4 * H + 10 * M], [60 * S, 16 * S, 6 * M + 10 * S]]) {
    let clk = t0;
    const gh = createFakeGithubIssue({ permissions: perms, now: () => clk });
    await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + tTake;
    const b = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk + sB, ghApi: gh.makeGhApi('bot-b') });
    assert.equal(b.claimed, true);
    clk += 5 * S;
    const c = await claimIssue({ ...base, coordinatorId: 'coord-c', machine: 'm-c', leaseTtlMs: ttl, now: () => clk - (5 * M + 10 * S), ghApi: gh.makeGhApi('bot-c') });
    assert.deepEqual([c.claimed, c.owner, c.reason], [false, 'coord-b', 'already-claimed']);
  }
});
test('R5 Fix 2 & Fix 3: orphanGen1 inherits actor gen0 leaseTtlMs (F1a/F1b/F1c + actorless guard) & makeClaimRecord blocks proto released (F2)', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write', 'bot-r': 'write' };
  const mkRec = ov => ({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-r', machine: 'm-r', claimedAt: iso(t0 + S), lastSeen: iso(t0 + S), staleGaps: [], leaseTtlMs: 500, labelEventId: '800', takeoverCount: 1, supersedesCommentId: null, released: false, ...ov });
  // F1a & F1c: live 4h gen0 (902) + earlier raced 901 (tc:1, sup:null) blocks short-TTL releaseClaim & split-brain claimIssue
  for (const r901Rel of [false, true]) {
    const gh = createFakeGithubIssue({
      permissions: perms, now: () => t0 + 2 * S,
      initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }],
      initialComments: [
        { id: '901', user: { login: 'bot-r' }, created_at: iso(t0 + S), updated_at: iso(t0 + S), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ released: r901Rel }))} -->` },
        { id: '902', user: { login: 'bot-a' }, created_at: iso(t0 + 1500), updated_at: iso(t0 + 1500), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ coordinatorId: 'coord-a', claimedAt: iso(t0 + 1500), lastSeen: iso(t0 + 1500), leaseTtlMs: TTL, takeoverCount: 0 }))} -->` },
      ],
    });
    if (!r901Rel) {
      const rel = await releaseClaim({ ...base, coordinatorId: 'coord-r', leaseTtlMs: 500, now: () => t0 + 2 * S, ghApi: gh.makeGhApi('bot-r') });
      assert.deepEqual([rel.released, rel.reason, rel.owner, gh.hasLabel(), gh.mutations.filter(m => m.method === 'DELETE').length], [false, 'not-owner', 'coord-a', true, 0]);
    } else {
      const cB = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: 500, now: () => t0 + 2 * S, ghApi: gh.makeGhApi('bot-b') });
      assert.deepEqual([cB.claimed, cB.reason, cB.owner], [false, 'already-claimed', 'coord-a']);
    }
  }
  // F1b: honest 60s delayed-gen0 rescue succeeds on heartbeatClaim & releaseClaim omitting leaseTtlMs
  let clk = t0 + 2 * M;
  const gh1b = createFakeGithubIssue({ permissions: perms, now: () => clk, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }] });
  const cB1b = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: 60 * S, now: () => clk, ghApi: gh1b.makeGhApi('bot-b') });
  assert.equal(cB1b.claimed, true);
  gh1b.comments.push({ id: '9999', user: { login: 'bot-a' }, created_at: iso(t0 + 130 * S), updated_at: iso(t0 + 130 * S), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ coordinatorId: 'coord-a', claimedAt: iso(t0), lastSeen: iso(t0), leaseTtlMs: 60 * S, takeoverCount: 0 }))} -->` });
  clk = t0 + 140 * S;
  assert.deepEqual([(await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cB1b.commentId, claimRecord: cB1b.claimRecord, now: () => clk, ghApi: gh1b.makeGhApi('bot-b') })).updated, (await releaseClaim({ ...base, coordinatorId: 'coord-b', now: () => clk + S, ghApi: gh1b.makeGhApi('bot-b') })).released], [true, true]);
  // Actorless-epoch guard: late rogue tc:0 (leaseTtlMs: 1e15) cannot revoke honest rescuer when epoch.actor is null
  clk = t0 + 5 * H;
  const ghNoAct = createFakeGithubIssue({ permissions: perms, now: () => clk, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: null, created_at: iso(t0) }] });
  const cNoAct = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: TTL, now: () => clk, ghApi: ghNoAct.makeGhApi('bot-b') });
  ghNoAct.comments.push({ id: '9999', user: { login: 'bot-r' }, created_at: iso(clk + 5 * S), updated_at: iso(clk + 5 * S), body: `<!-- pdd:claim ${JSON.stringify(mkRec({ claimedAt: iso(t0), lastSeen: iso(t0), leaseTtlMs: 1e15, takeoverCount: 0 }))} -->` });
  const hbNoAct = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cNoAct.commentId, claimRecord: cNoAct.claimRecord, now: () => clk + 10 * S, ghApi: ghNoAct.makeGhApi('bot-b') });
  assert.deepEqual([hbNoAct.updated, hbNoAct.owner], [true, 'coord-b']);
  // Fix 3 (F2_proto_released): Object.prototype.released = true & staleGaps must not corrupt claimIssue or heartbeatClaim
  Object.defineProperty(Object.prototype, 'released', { value: true, configurable: true, writable: true });
  Object.defineProperty(Object.prototype, 'staleGaps', { value: [[iso(t0), iso(t0 + H)]], configurable: true, writable: true });
  try {
    const ghP = createFakeGithubIssue({ permissions: perms, now: () => t0 });
    const cP = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', now: () => t0, ghApi: ghP.makeGhApi('bot-a') });
    const hbP = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cP.commentId, claimRecord: cP.claimRecord, now: () => t0 + 10 * S, ghApi: ghP.makeGhApi('bot-a') });
    assert.deepEqual([cP.claimRecord.released, cP.claimRecord.staleGaps, hbP.updated, hbP.claimRecord.released], [false, [], true, false]);
  } finally { delete Object.prototype.released; delete Object.prototype.staleGaps; }
});
test('R5 Fix 4: activeOf normalizes staleGaps against srvU (2.6_G1/G2/G3) while rejecting forged [0h, 2099] & omitted-updated_at >zSkew', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write' };
  for (const [ttl, sA, sB, tTake] of [[60 * S, 35 * S, 0, 65 * S], [TTL, 16 * M, 0, 4 * H + 5 * M], [TTL, 0, -16 * M, 4 * H + 21 * M]]) {
    let clk = t0, cB, fired = false;
    const gh = createFakeGithubIssue({ permissions: perms, now: () => clk });
    const cA = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => clk + sA, ghApi: gh.makeGhApi('bot-a') });
    clk = t0 + tTake + S;
    const baseA = gh.makeGhApi('bot-a');
    const hbA = await heartbeatClaim({
      owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk + sA,
      ghApi: async req => { if (req.method === 'PATCH' && !fired) { fired = true; const sv = clk; clk = t0 + tTake; cB = await claimIssue({ ...base, coordinatorId: 'coord-b', machine: 'm-b', leaseTtlMs: ttl, now: () => clk + sB, ghApi: gh.makeGhApi('bot-b') }); clk = sv; } return baseA(req); },
    });
    assert.deepEqual([cB.claimed, hbA.updated], [true, true]);
    clk = t0 + tTake + 2 * S;
    const hbB = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cB.commentId, claimRecord: cB.claimRecord, now: () => clk + sB, ghApi: gh.makeGhApi('bot-b') });
    clk = t0 + tTake + 3 * S;
    const hbA2 = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: hbA.claimRecord, now: () => clk + sA, ghApi: gh.makeGhApi('bot-a') });
    assert.deepEqual([hbB.updated, hbB.owner, hbA2.updated, hbA2.owner], [true, 'coord-b', false, 'coord-b']);
  }
  // Forged [0h, 2099] gap at cU = 1h (with updated_at) AND future gap > zSkew (omitUpdatedAt) are both rejected
  for (const [ttl, cU, lastOff, gapEnd, nowOff, omitU] of [[TTL, t0 + H, H, '2099-01-01T00:00:00.000Z', 4 * H + 30 * M, false], [60 * S, null, 50 * S, iso(t0 + 100 * S), 65 * S, true]]) {
    const ghF = createFakeGithubIssue({
      permissions: perms, now: () => t0 + nowOff, omitUpdatedAt: omitU,
      initialTimeline: [{ id: '500', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }],
      initialComments: [
        { id: '1000', user: { login: 'bot-a' }, created_at: iso(t0), ...(cU ? { updated_at: iso(cU) } : {}), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: iso(t0), lastSeen: iso(t0 + lastOff), staleGaps: [[iso(t0), gapEnd]], leaseTtlMs: ttl, labelEventId: '500', takeoverCount: 0, supersedesCommentId: null, released: false })} -->` },
        { id: '1001', user: { login: 'bot-b' }, created_at: iso(t0 + nowOff), ...(cU ? { updated_at: iso(t0 + nowOff) } : {}), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-b', machine: 'm-b', claimedAt: iso(t0 + nowOff), lastSeen: iso(t0 + nowOff), staleGaps: [], leaseTtlMs: ttl, labelEventId: '500', takeoverCount: 1, supersedesCommentId: '1000', released: false })} -->` },
      ],
    });
    const chk = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: ttl, now: () => t0 + nowOff, ghApi: ghF.makeGhApi('bot-a') });
    assert.deepEqual([chk.claimed, chk.owner, chk.reason], [true, 'coord-a', 'already-owned']);
  }
});
test('R6 Fix: cGe/cap staleGaps bounds & heartbeatClaim gap sealing/pruning cover H2a/H2b/H2_temp_5h/V7/F0b/H1a-c/B2a-e/Subcase14b/B1a-e/F0c', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), y99 = Date.parse('2099-01-01T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write', 'bot-r': 'write' };
  const clm = (gh, c, m, ttl, fn, who) => claimIssue({ ...base, coordinatorId: c, machine: m, leaseTtlMs: ttl, now: fn, ghApi: gh.makeGhApi(who) });
  const hb = (gh, id, r, fn, who = 'bot-a') => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: id, claimRecord: r, now: fn, ghApi: gh.makeGhApi(who) });
  const relOf = (gh, c, fn, who = 'bot-r') => releaseClaim({ ...base, coordinatorId: c, now: fn, ghApi: gh.makeGhApi(who) });
  const mkG = (gh, a, t, ttl, cAt = t) => gh.makeGhApi('bot-r')({ method: 'POST', path: 'repos/octo/demo/issues/42/comments', body: { body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-r', machine: 'm-r', claimedAt: iso(cAt), lastSeen: iso(cAt), staleGaps: [], leaseTtlMs: ttl, labelEventId: String(a.labelEventId), takeoverCount: 1, supersedesCommentId: String(a.commentId), released: false })} -->` } });
  const seedGh = (cU, lastOff, gapEnd, clkFn) => createFakeGithubIssue({ permissions: perms, now: clkFn, initialTimeline: [{ id: '800', event: 'labeled', label: { name: 'pdd:working' }, actor: { login: 'bot-a' }, created_at: iso(t0) }], initialComments: [{ id: '900', user: { login: 'bot-a' }, created_at: iso(t0), updated_at: iso(cU), body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: iso(t0), lastSeen: iso(t0 + lastOff), staleGaps: [[iso(t0), iso(gapEnd)]], leaseTtlMs: TTL, labelEventId: '800', takeoverCount: 0, supersedesCommentId: null, released: false })} -->` }] });
  // A: H2a (4h 2099 heal), H2b (60s 2099 heal), H2_temp_5h (+5h jump), V7 (stuck 2099 hourly + 8h10m crash rescue)
  for (const [ttl, hbs, tAtk, expGaps, rescueOff] of [[TTL, [[H, y99], [2 * H, t0 + 2 * H], [4 * H, t0 + 4 * H], [7 * H, t0 + 7 * H], [10 * H, t0 + 10 * H]], 10 * H + M, 0, null], [60 * S, [[10 * S, y99], [20 * S, t0 + 20 * S], [40 * S, t0 + 40 * S], [65 * S, t0 + 65 * S]], 66 * S, 0, null], [TTL, [[H, t0 + 6 * H], [2 * H, t0 + 2 * H], [4 * H, t0 + 4 * H], [6 * H, t0 + 6 * H]], 6 * H + M, 0, null], [TTL, [[H, y99], [2 * H, y99], [3 * H, y99], [4 * H + 5 * M, y99]], 4 * H + 6 * M, 1, 8 * H + 10 * M]]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', ttl, () => clk, 'bot-a');
    let r = a.claimRecord; for (const [so, ln] of hbs) { clk = t0 + so; r = (await hb(gh, a.commentId, r, () => ln)).claimRecord; }
    clk = t0 + tAtk; await mkG(gh, a, clk, ttl); clk += S; const rel = await relOf(gh, 'coord-r', () => clk);
    assert.deepEqual([r.staleGaps.length, rel.released, rel.owner, gh.hasLabel()], [expGaps, false, 'coord-a', true]);
    if (rescueOff) { clk = t0 + rescueOff; const b = await clm(gh, 'coord-b', 'm-b', ttl, () => clk, 'bot-b'); assert.deepEqual([b.claimed, b.reason], [true, 'takeover']); }
  }
  // B: F0b (forged [0h, 2099]@cU=1h pruned across HBs) & forged [0h, 4h]@cU=3h55m (blocked pre-HB2 & pruned on HB2)
  for (const [cU, lastOff, gapEnd, preAtk, hbs, postAtk] of [[t0 + H, H, y99, null, [2 * H, 3 * H, 4 * H, 4 * H + 5 * M], 4 * H + 6 * M], [t0 + 3 * H + 55 * M, 3 * H + 55 * M, t0 + 4 * H, 4 * H, [4 * H + M], 4 * H + 2 * M]]) {
    let clk = t0 + (preAtk ?? hbs[0]); const gh = seedGh(cU, lastOff, gapEnd, () => clk);
    if (preAtk) { await mkG(gh, { labelEventId: '800', commentId: '900' }, clk, TTL); assert.equal((await relOf(gh, 'coord-r', () => clk + S)).released, false); }
    let r = { repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-a', machine: 'm-a', claimedAt: iso(t0), lastSeen: iso(t0 + lastOff), labelEventId: '800', takeoverCount: 0, supersedesCommentId: null };
    for (const off of hbs) { clk = t0 + off; r = (await hb(gh, '900', r, () => clk)).claimRecord; }
    clk = t0 + postAtk; await mkG(gh, { labelEventId: '800', commentId: '900' }, clk, TTL);
    assert.deepEqual([r.staleGaps, (await relOf(gh, 'coord-r', () => clk + M)).released, gh.hasLabel()], [[], false, true]);
  }
  // C: H1a, H1b, B2d, Subcase 14b (0ms->+5m00s), B2c (before & after HB2, incl 46s/+14s, 60s, 61s), plus B2a (+31s B at 90s)
  for (const [ttl, sA0, sA1, h1, preAtks, h2, postAtk, expG] of [[TTL, 5 * M + S, 5 * M + S, 3 * H + 55 * M, [[4 * H, 4 * H]], 4 * H + M, 4 * H + 2 * M, 0], [60 * S, 16 * S, 16 * S, 45 * S, [[60 * S, 60 * S]], 62 * S, 63 * S, 0], [TTL, 6 * M, 6 * M, 3 * H + 55 * M, [[4 * H, 4 * H]], 4 * H + 5 * M, 4 * H + 6 * M, 0], [TTL, 0, 5 * M, 3 * H + 55 * M, [[4 * H, 4 * H]], 4 * H + M, 4 * H + 2 * M, 0], [60 * S, 16 * S, 16 * S, 45 * S, [[46 * S, 60 * S], [60 * S, 60 * S], [61 * S, 61 * S]], 90 * S, 91 * S, 1]]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', ttl, () => clk + sA0, 'bot-a');
    clk = t0 + h1; const hb1 = await hb(gh, a.commentId, a.claimRecord, () => clk + sA1);
    for (const [pt, pc] of preAtks) { clk = t0 + pt; await mkG(gh, a, clk, ttl, t0 + pc); assert.equal((await relOf(gh, 'coord-r', () => clk + S)).released, false); }
    clk = t0 + h2; const hb2 = await hb(gh, a.commentId, hb1.claimRecord, () => clk + sA1); clk = t0 + postAtk; await mkG(gh, a, clk, ttl);
    assert.deepEqual([hb2.updated, hb2.claimRecord.staleGaps.length, hb2.claimRecord.staleGaps.every(([s]) => s !== iso(t0)), (await relOf(gh, 'coord-r', () => clk + S)).released, gh.hasLabel()], [true, expG, true, false, true]);
  }
  { let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', 60 * S, () => clk + 35 * S, 'bot-a');
    let r = a.claimRecord; for (const off of [30 * S, 60 * S]) { clk = t0 + off; r = (await hb(gh, a.commentId, r, () => clk + 35 * S)).claimRecord; }
    clk = t0 + 90 * S; const b = await clm(gh, 'coord-b', 'm-b', 60 * S, () => clk + 31 * S, 'bot-b');
    assert.deepEqual([b.claimed, b.owner, gh.hasLabel(), r.staleGaps.length], [false, 'coord-a', true, 1]);
  }
  // D: B2e (sealed [0h, 4h05m], sniper rejected at 4h21m pre/post HB2 & 4h35m, + 4h06m monotonicity across HB2 at 4h30m)
  for (const [atkOff, expPreOwner, expHb2, expPostRel] of [[4 * H + 21 * M, 'coord-a', true, false], [4 * H + 6 * M, 'coord-r', false, true]]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', TTL, () => clk + 20 * M, 'bot-a');
    clk = t0 + 4 * H + 5 * M; const hb1 = await hb(gh, a.commentId, a.claimRecord, () => clk + 20 * M); clk = t0 + atkOff; await mkG(gh, a, clk, TTL);
    assert.equal((await clm(gh, 'coord-a', 'm-a', TTL, () => clk + S, 'bot-a')).owner, expPreOwner);
    clk = t0 + 4 * H + 30 * M; const hb2 = await hb(gh, a.commentId, hb1.claimRecord, () => clk + 20 * M); assert.equal(hb2.updated, expHb2);
    if (expHb2) { assert.deepEqual([hb2.claimRecord.staleGaps, (await relOf(gh, 'coord-r', () => clk + S)).released], [[[iso(t0), iso(t0 + 4 * H + 5 * M)]], false]); clk = t0 + 4 * H + 35 * M; await mkG(gh, a, clk, TTL); }
    assert.equal((await relOf(gh, 'coord-r', () => clk + S)).released, expPostRel);
  }
  // E: B1a–B1e, H1c (4h & 60s), and F0c (1m..210m persistence, relA: false, hasLabel: true)
  for (const [ttl, sA0, sA1, sB, tTake, tPatch, f0c] of [[60 * S, 16 * S, 16 * S, 15 * S, 46 * S, 47 * S, false], [TTL, 5 * M + S, 5 * M + S, 5 * M, 3 * H + 56 * M, 3 * H + 56 * M + 10 * S, true], [60 * S, 35 * S, 35 * S, 10 * S, 52 * S, 53 * S, false], [60 * S, 14 * S, 16 * S, 15 * S, 59 * S, 59500, false], [TTL, 4 * M + 55 * S, 5 * M + 5 * S, 5 * M, 4 * H, 4 * H + 5 * S, false], [TTL, 5 * M + S, 5 * M + S, 5 * M, 3 * H + 55 * M, 3 * H + 55 * M + S, false], [60 * S, 16 * S, 16 * S, 15 * S, 45 * S, 45500, false]]) {
    let clk = t0, cB, fired = false; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), cA = await clm(gh, 'coord-a', 'm-a', ttl, () => clk + sA0, 'bot-a');
    clk = t0 + tPatch; const baseA = gh.makeGhApi('bot-a');
    const hbA = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: cA.commentId, claimRecord: cA.claimRecord, now: () => clk + sA1, ghApi: async req => { if (req.method === 'PATCH' && !fired) { fired = true; const sv = clk; clk = t0 + tTake; cB = await clm(gh, 'coord-b', 'm-b', ttl, () => clk + sB, 'bot-b'); clk = sv; } return baseA(req); } });
    assert.deepEqual([cB.claimed, hbA.updated], [true, true]);
    clk = t0 + tPatch + (ttl > M ? 60 * S : 5 * S); const rB = await hb(gh, cB.commentId, cB.claimRecord, () => clk + sB, 'bot-b');
    clk += S; const hbA2 = await hb(gh, cA.commentId, hbA.claimRecord, () => clk + sA1);
    assert.deepEqual([rB.updated, rB.owner, hbA2.updated, hbA2.owner, (await relOf(gh, 'coord-a', () => clk + 2 * S + sA1, 'bot-a')).released, gh.hasLabel()], [true, 'coord-b', false, 'coord-b', false, true]);
    if (f0c) { let recB = rB.claimRecord; for (const m of [30 * M, 60 * M, 120 * M, 210 * M]) { clk = t0 + tPatch + m; const h = await hb(gh, cB.commentId, recB, () => clk + sB, 'bot-b'); assert.deepEqual([h.updated, h.owner], [true, 'coord-b']); recB = h.claimRecord; }
      assert.deepEqual([(await relOf(gh, 'coord-a', () => clk + S + sA1, 'bot-a')).released, gh.hasLabel()], [false, true]); }
  }
});
test('R7 Fix: heartbeatClaim L211 anchors >fSkew/2099 prevMs to verified srvU on backward clock steps', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), y99 = Date.parse('2099-01-01T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write', 'bot-r': 'write' };
  const clm = (gh, c, m, ttl, fn, who) => claimIssue({ ...base, coordinatorId: c, machine: m, leaseTtlMs: ttl, now: fn, ghApi: gh.makeGhApi(who) });
  const hb = (gh, id, r, fn) => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: id, claimRecord: r, now: fn, ghApi: gh.makeGhApi('bot-a') });
  const relOf = (gh, c, fn, who = 'bot-r') => releaseClaim({ ...base, coordinatorId: c, now: fn, ghApi: gh.makeGhApi(who) });
  const mkG = (gh, a, t, ttl, cAt = t) => gh.makeGhApi('bot-r')({ method: 'POST', path: 'repos/octo/demo/issues/42/comments', body: { body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-r', machine: 'm-r', claimedAt: iso(cAt), lastSeen: iso(cAt), staleGaps: [], leaseTtlMs: ttl, labelEventId: String(a.labelEventId), takeoverCount: 1, supersedesCommentId: String(a.commentId), released: false })} -->` } });
  // 1. R6_L211_4h_phantom_gap (+5m01s & 2099 HB1 at 2h -> backward step +10m at 2h30m -> healed HBs 4h10m/4h20m -> 0ms sniper at 4h21m)
  for (const hb1Now of [t0 + 2 * H + 5 * M + S, y99]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', TTL, () => clk, 'bot-a');
    clk = t0 + 2 * H; const hb1 = await hb(gh, a.commentId, a.claimRecord, () => hb1Now);
    clk = t0 + 2 * H + 30 * M; const hb2 = await hb(gh, a.commentId, hb1.claimRecord, () => t0 + 10 * M);
    clk = t0 + 4 * H + 10 * M; const hb3 = await hb(gh, a.commentId, hb2.claimRecord, () => clk);
    clk = t0 + 4 * H + 20 * M; const hb4 = await hb(gh, a.commentId, hb3.claimRecord, () => clk);
    clk = t0 + 4 * H + 21 * M; await mkG(gh, a, clk, TTL);
    const relR = await relOf(gh, 'coord-r', () => clk + S);
    assert.equal(hb2.lastSeen, iso(t0 + 2 * H));
    assert.deepEqual([hb3.claimRecord.staleGaps.length, hb4.claimRecord.staleGaps.length, relR.released, relR.owner, gh.hasLabel()], [0, 0, false, 'coord-a', true]);
  }
  // 2. R6_L211_60s_zero_attacker (+16s & 2099 HB1 at 60s -> -60s step to 5s at 65s -> 0ms coord-b at 66s)
  for (const hb1Now of [t0 + 76 * S, y99]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', 60 * S, () => clk, 'bot-a');
    clk = t0 + 30 * S; const hb0 = await hb(gh, a.commentId, a.claimRecord, () => clk);
    clk = t0 + 60 * S; const hb1 = await hb(gh, a.commentId, hb0.claimRecord, () => hb1Now);
    clk = t0 + 65 * S; const hb2 = await hb(gh, a.commentId, hb1.claimRecord, () => t0 + 5 * S);
    clk = t0 + 66 * S; const b = await clm(gh, 'coord-b', 'm-b', 60 * S, () => clk, 'bot-b');
    assert.equal(hb2.lastSeen, iso(t0 + 60 * S));
    assert.deepEqual([b.claimed, b.owner, gh.hasLabel()], [false, 'coord-a', true]);
  }
  // 3. R6_L211_10m_monotonicity (+2m30.001s HB1 at 9m -> pre-staged coord-r rejected before & after backward-step HB2)
  { let clk = t0; const ttl = 10 * M, gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', ttl, () => clk, 'bot-a');
    clk = t0 + 9 * M; const hb1 = await hb(gh, a.commentId, a.claimRecord, () => t0 + 9 * M + 2 * M + 30 * S + 1);
    clk = t0 + 15 * M + 30 * S; await mkG(gh, a, clk, ttl, t0 + 18 * M);
    const pre = await relOf(gh, 'coord-r', () => t0 + 15 * M + 32 * S);
    clk = t0 + 15 * M + 31 * S; const hb2 = await hb(gh, a.commentId, hb1.claimRecord, () => t0 + 5 * M + 29 * S);
    clk = t0 + 15 * M + 32 * S; const post = await relOf(gh, 'coord-r', () => clk);
    assert.equal(hb2.lastSeen, iso(t0 + 9 * M));
    assert.deepEqual([pre.released, hb2.updated, post.released, post.owner, gh.hasLabel()], [false, true, false, 'coord-a', true]);
  }
  // 4. 4h_small_ntp_step (+5m01s & 2099 HB1 at 3h50m -> -10m NTP step at 3h55m -> not stolen at 7h46m, expires at 7h50m)
  for (const hb1Now of [t0 + 3 * H + 50 * M + 5 * M + S, y99]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', TTL, () => clk, 'bot-a');
    clk = t0 + 3 * H + 50 * M; const hb1 = await hb(gh, a.commentId, a.claimRecord, () => hb1Now);
    clk = t0 + 3 * H + 55 * M; const hb2 = await hb(gh, a.commentId, hb1.claimRecord, () => t0 + 3 * H + 45 * M);
    clk = t0 + 7 * H + 46 * M; const bEarly = await clm(gh, 'coord-b', 'm-b', TTL, () => clk, 'bot-b');
    clk = t0 + 7 * H + 50 * M; const bExp = await clm(gh, 'coord-b', 'm-b', TTL, () => clk, 'bot-b');
    assert.equal(hb2.lastSeen, iso(t0 + 3 * H + 50 * M));
    assert.deepEqual([bEarly.claimed, bEarly.owner, bExp.claimed, bExp.reason, gh.hasLabel()], [false, 'coord-a', true, 'takeover', true]);
  }
});
test('R8 Fix: canTakeover server-anchored consensus fixes L153 rollbacks/wipes/orphan-split-brain while preserving Attack-6 guard', async () => {
  const H = 3600 * 1000, M = 60 * 1000, S = 1000, TTL = 4 * H, t0 = Date.parse('2026-11-26T00:00:00.000Z'), y99 = Date.parse('2099-01-01T00:00:00.000Z'), iso = ms => new Date(ms).toISOString();
  const base = { owner: 'octo', repo: 'demo', issueNumber: 42 }, perms = { 'bot-a': 'write', 'bot-b': 'write', 'bot-c': 'write', 'bot-r': 'write' };
  const clm = (gh, c, m, ttl, fn, who) => claimIssue({ ...base, coordinatorId: c, machine: m, leaseTtlMs: ttl, now: fn, ghApi: gh.makeGhApi(who) });
  const hb = (gh, id, r, fn, who = 'bot-a') => heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: id, claimRecord: r, now: fn, ghApi: gh.makeGhApi(who) });
  const relOf = (gh, c, fn, who = 'bot-a') => releaseClaim({ ...base, coordinatorId: c, now: fn, ghApi: gh.makeGhApi(who) });
  // 1. Mode 1 (R7_L153_1s_skew_seq_rollback: 4h 0ms vs +1s, 60s 0ms vs +5s) & Mode 3 (SEQ_4h_genuine_4h10s_stall_coordA_-30s_ntp)
  for (const [ttl, tTake, sB, aHbNow, aRelNow] of [[TTL, 4 * H - 500, S, 4 * H - 300, 4 * H + 5500], [60 * S, 57 * S, 5 * S, 57200, 58 * S], [TTL, 4 * H + 10 * S, 0, 3 * H + 59 * M + 50 * S, 3 * H + 59 * M + 55 * S]]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', ttl, () => clk, 'bot-a');
    clk = t0 + tTake; const b = await clm(gh, 'coord-b', 'm-b', ttl, () => clk + sB, 'bot-b');
    clk = t0 + tTake + 200; const zHb = await hb(gh, a.commentId, a.claimRecord, () => t0 + aHbNow, 'bot-a');
    clk = t0 + tTake + 5 * S; const hbB = await hb(gh, b.commentId, b.claimRecord, () => clk + sB, 'bot-b');
    clk = t0 + tTake + 6 * S; const relA = await relOf(gh, 'coord-a', () => t0 + aRelNow, 'bot-a');
    assert.deepEqual([b.claimed, zHb.updated, zHb.owner], [true, false, 'coord-b']);
    assert.deepEqual([hbB.updated, hbB.owner, relA.released, relA.owner, gh.hasLabel()], [true, 'coord-b', false, 'coord-b', true]);
  }
  // 2. Mode 2: R7_L153_gen2_8h35m_zombie_wipe (A->B->C) & SUSPENDED_VM_ZOMBIE_30m_AFTER_TAKEOVER (all 0ms skew)
  { let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', TTL, () => clk, 'bot-a');
    clk = t0 + 4 * H + 5 * M; const b = await clm(gh, 'coord-b', 'm-b', TTL, () => clk, 'bot-b');
    clk = t0 + 4 * H + 15 * M; const hbB1 = await hb(gh, b.commentId, b.claimRecord, () => clk, 'bot-b');
    clk = t0 + 4 * H + 25 * M; const hbB2 = await hb(gh, b.commentId, hbB1.claimRecord, () => clk, 'bot-b');
    clk = t0 + 4 * H + 30 * M; const z30 = await hb(gh, a.commentId, a.claimRecord, () => t0 + 3 * H + 50 * M, 'bot-a');
    clk = t0 + 4 * H + 35 * M; const hbB3 = await hb(gh, b.commentId, hbB2.claimRecord, () => clk, 'bot-b');
    assert.deepEqual([b.claimed, z30.updated, z30.owner, hbB3.updated, hbB3.owner], [true, false, 'coord-b', true, 'coord-b']);
    clk = t0 + 8 * H + 40 * M; const c = await clm(gh, 'coord-c', 'm-c', TTL, () => clk, 'bot-c');
    clk = t0 + 9 * H + 5 * M; const zGen2 = await hb(gh, a.commentId, a.claimRecord, () => t0 + 3 * H + 50 * M, 'bot-a');
    clk = t0 + 9 * H + 10 * M; const hbC = await hb(gh, c.commentId, c.claimRecord, () => clk, 'bot-c');
    clk = t0 + 9 * H + 11 * M; const relA = await relOf(gh, 'coord-a', () => t0 + 3 * H + 50 * M, 'bot-a');
    assert.deepEqual([c.claimed, zGen2.updated, zGen2.owner], [true, false, 'coord-c']);
    assert.deepEqual([hbC.updated, hbC.owner, relA.released, relA.owner, gh.hasLabel()], [true, 'coord-c', false, 'coord-c', true]);
  }
  // 3. Mode 4: R7_L153_orphan_1s_split_brain & V5_ORPHAN_DELAYED_GEN0_SPLIT_BRAIN (frozen clocks 3h50m & 1m)
  for (const [tTake, sB, aSrvPost, aClock] of [[4 * H - 500, S, 4 * H - 300, 4 * H - 300], [4 * H + 5 * M, 0, 4 * H + 10 * M, 3 * H + 50 * M], [4 * H + 5 * M, 0, 4 * H + 10 * M, M]]) {
    let clk = t0, b, raced = false; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), baseA = gh.makeGhApi('bot-a');
    const a = await claimIssue({ ...base, coordinatorId: 'coord-a', machine: 'm-a', leaseTtlMs: TTL, now: () => t0 + aClock, ghApi: async req => { if (req.method === 'POST' && req.path.endsWith('/comments') && !raced) { raced = true; clk = t0 + tTake; b = await clm(gh, 'coord-b', 'm-b', TTL, () => clk + sB, 'bot-b'); clk = t0 + aSrvPost; } return baseA(req); } });
    clk = t0 + aSrvPost + S; const relA = await relOf(gh, 'coord-a', () => t0 + aClock, 'bot-a');
    assert.deepEqual([b.claimed, a.claimed, a.reason, a.owner], [true, false, 'lost-race', 'coord-b']);
    assert.deepEqual([relA.released, relA.owner, gh.hasLabel()], [false, 'coord-b', true]);
  }
  // 4. Mode 5: R7_L153_post_toctou_zombie_release (backward clock 3h55m after valid TOCTOU staleGaps [[0h, 4h02m]])
  { let clk = t0, b, fired = false; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', TTL, () => clk, 'bot-a');
    clk = t0 + 4 * H + 2 * M; const baseA = gh.makeGhApi('bot-a');
    const hbA = await heartbeatClaim({ owner: 'octo', repo: 'demo', commentId: a.commentId, claimRecord: a.claimRecord, now: () => clk, ghApi: async req => { if (req.method === 'PATCH' && !fired) { fired = true; const sv = clk; clk = t0 + 4 * H + M; b = await clm(gh, 'coord-b', 'm-b', TTL, () => clk, 'bot-b'); clk = sv; } return baseA(req); } });
    clk = t0 + 4 * H + 10 * M; const relA = await relOf(gh, 'coord-a', () => t0 + 3 * H + 55 * M, 'bot-a');
    assert.deepEqual([b.claimed, hbA.claimRecord.staleGaps.length, relA.released, relA.owner, gh.hasLabel()], [true, 1, false, 'coord-b', true]);
  }
  // 5. Attack-6 slow-reader live-incumbent guard (nowMs=1h, live coord-a lastSeen=2h/2099, rogue at 5h05m/3h55m rejected)
  for (const [hb1Now, rSrv, rClaimed] of [[t0 + 2 * H, t0 + 5 * H + 5 * M, t0 + 5 * H + 5 * M], [t0 + 2 * H, t0 + 5 * H + 5 * M, y99], [y99, t0 + 5 * H + 5 * M, t0 + 5 * H + 5 * M], [t0 + 2 * H, t0 + 3 * H + 55 * M, y99]]) {
    let clk = t0; const gh = createFakeGithubIssue({ permissions: perms, now: () => clk }), a = await clm(gh, 'coord-a', 'm-a', TTL, () => clk, 'bot-a');
    clk = t0 + 2 * H; await hb(gh, a.commentId, a.claimRecord, () => hb1Now, 'bot-a');
    clk = rSrv; await gh.makeGhApi('bot-r')({ method: 'POST', path: 'repos/octo/demo/issues/42/comments', body: { body: `<!-- pdd:claim ${JSON.stringify({ v: 1, repository: 'octo/demo', issueNumber: 42, coordinatorId: 'coord-r', machine: 'm-r', claimedAt: iso(rClaimed), lastSeen: iso(rClaimed), staleGaps: [], leaseTtlMs: TTL, labelEventId: String(a.labelEventId), takeoverCount: 1, supersedesCommentId: String(a.commentId), released: false })} -->` } });
    clk = rSrv + S; const relR = await relOf(gh, 'coord-r', () => t0 + H, 'bot-r'), chkA = await clm(gh, 'coord-a', 'm-a', TTL, () => t0 + H, 'bot-a');
    assert.deepEqual([relR.released, relR.owner, gh.hasLabel()], [false, 'coord-a', true]);
    assert.deepEqual([chkA.claimed, chkA.reason, chkA.owner], [true, 'already-owned', 'coord-a']);
  }
});

test('Compaction Option A: exported createGhApi & unwrapEnvelope preserve HTTP 1xx stripping, truncated-header fail-closed, endpoint/path, and ledger attribution', async t => {
  assert.deepEqual(unwrapEnvelope({ status: 200, data: { ok: 1 } }), { ok: 1 });
  assert.deepEqual(unwrapEnvelope({ ok: true, body: '{"a":2}' }), { a: 2 });
  assert.equal(unwrapEnvelope({ status: 204, data: '' }), null);
  assert.deepEqual(unwrapEnvelope({ direct: true }), { direct: true });
  assert.throws(() => unwrapEnvelope({ status: 404, data: { message: 'nope' } }), err => err.status === 404);
  assert.throws(() => unwrapEnvelope({ ok: false, status: 500, body: 'boom' }), err => err.status === 500);

  const root = makeTempDir(t, 'pdd-v2-ghapi-');
  const binDir = join(root, 'bin');
  const stateRoot = join(root, 'state');
  mkdirSync(binDir, { recursive: true });
  mkdirSync(stateRoot, { recursive: true });
  const fakeGh = join(binDir, 'gh');
  writeFileSync(fakeGh, [
    '#!/bin/sh',
    'if [ "$1" = "api" ]; then',
    '  case "$*" in',
    '    *truncated-hdr*) printf "HTTP/1.1 200 OK\\r\\nX-Test: 1"; exit 0 ;;',
    '    *) printf "HTTP/1.1 100 Continue\\r\\n\\r\\nHTTP/1.1 200 OK\\r\\nContent-Type: application/json\\r\\n\\r\\n{\\"args\\":\\"$*\\"}\\n"; exit 0 ;;',
    '  esac',
    'fi',
    'exit 1',
  ].join('\n'));
  chmodSync(fakeGh, 0o755);

  const env = { ...process.env, PATH: `${binDir}${delimiter}${process.env.PATH ?? ''}`, PDD_STATE_DIR: stateRoot };
  const ledger = githubLedger({ root: stateRoot, repository: 'octo/demo' });
  mkdirSync(join(ledger.file, '..'), { recursive: true });
  writeFileSync(ledger.file, '', 'utf8');
  const api = createGhApi({ purpose: 'custom-v2', env, stateRoot, timeout: 5000, repository: 'octo/demo' });
  const okRes = unwrapEnvelope(await api({ method: 'GET', endpoint: '/repos/octo/demo/pulls/1' }));
  assert.equal(typeof okRes.args, 'string');
  assert.ok(okRes.args.includes('repos/octo/demo/pulls/1'));
  assert.equal(okRes.args.includes('/repos/octo/demo/pulls/1'), false);

  await assert.rejects(
    () => api({ method: 'GET', path: 'repos/octo/demo/truncated-hdr' }),
    err => err && err.code === 'invalid_response',
  );
  const entries = ledger.read();
  assert.ok(entries.length >= 2);
  assert.equal(entries[0].repo, 'octo/demo');
  assert.equal(entries[0].api, 'rest');
});
