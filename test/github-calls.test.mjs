import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
import { countGithubCalls, githubBudget, githubEtagCache, githubFloorGuard, githubFullLastPage, githubLedger, githubPurpose, githubReply, githubStateRoot, githubStatusLine, githubUsage, nativeGithubCounter } from '../src/github-calls.mjs';

// Issue #3046: Autopilot counts its GitHub calls, keeps a budget and reads less.
const repo = 'owner/repo', minute = 60 * 1000, hour = 60 * minute;
const NOW = Date.parse('2026-11-06T12:00:00.000Z');
const reset = () => Math.floor(NOW / 1000) + 3600;
// A REST reply as `gh api --include` prints it, with GitHub's rate-limit headers.
const reply = (status, body, { etag, remaining = 4000, resource = 'core', link } = {}) => [
  `HTTP/2.0 ${status} ${status === 304 ? 'Not Modified' : 'OK'}`, ...(etag ? [`Etag: ${etag}`] : []), ...(link ? [`Link: ${link}`] : []),
  'X-Ratelimit-Limit: 5000', `X-Ratelimit-Remaining: ${remaining}`, `X-Ratelimit-Reset: ${reset()}`, `X-Ratelimit-Resource: ${resource}`, `X-Ratelimit-Used: ${5000 - remaining}`,
  '', status === 304 ? '' : JSON.stringify(body)].join('\r\n');

test('ETag cache persists saved ETags, reuses bodies on 304 replies, and counts zero REST calls on 304', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-github-etags-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const endpoint = `repos/${repo}/issues?state=open&per_page=100`;
  const payload = [{ id: 1007, number: 7, title: 'Issue 7' }];
  const tag = `"${createHash('sha256').update(JSON.stringify(payload)).digest('hex').slice(0, 12)}"`;
  const entries = [];
  const exec = countGithubCalls(async (_file, args) => {
    const sent = args.find(word => /^If-None-Match: /.test(word))?.slice(15);
    if (sent === tag) return { code: 1, stdout: reply(304), stderr: 'gh: HTTP 304\n' };
    return { code: 0, stdout: reply(200, payload, { etag: tag }) };
  }, { ledger: { record: entry => entries.push(entry) }, purpose: 'issues', now: () => NOW });

  const firstCache = githubEtagCache({ root: dir, repository: repo, now: () => NOW });
  assert.equal(firstCache.get(endpoint), undefined);
  const firstRaw = await exec('gh', ['api', '--include', '--method', 'GET', endpoint]);
  const firstParsed = githubReply(firstRaw.stdout);
  assert.equal(firstParsed.status, 200);
  firstCache.set(endpoint, { etag: firstParsed.etag, body: firstParsed.body, next: '' });
  firstCache.save();
  assert.ok(Object.keys(JSON.parse(readFileSync(firstCache.file, 'utf8'))).includes(endpoint));

  const secondCache = githubEtagCache({ root: dir, repository: repo, now: () => NOW + minute });
  const saved = secondCache.get(endpoint);
  assert.equal(saved.etag, tag);
  assert.deepEqual(JSON.parse(saved.body), payload);
  const before = entries.length;
  const secondRaw = await exec('gh', ['api', '--include', '--method', 'GET', endpoint, '-H', `If-None-Match: ${saved.etag}`]);
  const secondParsed = githubReply(secondRaw.stdout);
  assert.equal(secondParsed.status, 304);
  secondCache.save();

  const usage = githubUsage(entries.slice(before), NOW);
  assert.equal(usage.counted, 0, '304 reply does not count against the REST limit');
  assert.equal(usage.notModified, 1);
  assert.equal(usage.conditional, 1);
});

test('githubFullLastPage and githubFloorGuard enforce full-page bypass and rate-limit floors', () => {
  const full100 = Array.from({ length: 100 }, (_, i) => i);
  const partial99 = Array.from({ length: 99 }, (_, i) => i);
  assert.equal(githubFullLastPage(`repos/${repo}/issues/7/comments?per_page=100`, full100, ''), true);
  assert.equal(githubFullLastPage(`repos/${repo}/issues/7/comments?per_page=100`, full100, 'page=2'), false);
  assert.equal(githubFullLastPage(`repos/${repo}/issues/7/comments?per_page=100`, partial99, ''), false);
  assert.equal(githubFullLastPage(`repos/${repo}/issues/7/comments`, Array.from({ length: 30 }), ''), true);

  const guard = githubFloorGuard({ floor: 500, now: () => NOW });
  assert.equal(guard.blocked('core'), false);
  guard.observe(githubReply(reply(200, [], { remaining: 250, resource: 'core' })));
  assert.equal(guard.blocked('core'), true);
  assert.equal(guard.stopped, true);
});

test('one call: purposes, the reply headers of a real 304, the budget states and the status line', () => {
  const api = (method, endpoint, ...rest) => ['api', '--include', '--method', method, endpoint, '-H', 'Accept: application/vnd.github+json', ...rest];
  assert.equal(githubPurpose(api('GET', `repos/${repo}/issues/7/timeline?per_page=100`)), 'dependencies');
  assert.equal(githubPurpose(api('GET', `repos/${repo}/issues/7/dependencies/blocked_by?per_page=100`)), 'dependencies');
  assert.equal(githubPurpose(api('PATCH', `repos/${repo}/issues/comments/901`)), 'writes');
  assert.equal(githubPurpose(api('GET', `repos/${repo}/issues/comments/901`)), 'claims');
  assert.equal(githubPurpose(api('GET', `repos/${repo}/pulls/9/reviews?per_page=100`)), 'pulls');
  assert.equal(githubPurpose(['pr', 'view', 'https://github.com/owner/repo/pull/9', '--json', 'state']), 'pulls');
  assert.equal(githubPurpose(['pr', 'create', '--repo', repo]), 'writes');
  assert.equal(githubPurpose(api('GET', `repos/${repo}/issues?state=open&per_page=100`)), 'issues');
  assert.equal(githubPurpose(['api', `repos/${repo}/issues/7/comments`, '-f', 'body=hi']), 'writes', 'a field makes gh send a POST');
  assert.equal(githubPurpose(['auth', 'status']), 'setup');
  // The headers of a real `gh api -i` 304 reply (2026-11-06), shortened.
  const real = 'HTTP/2.0 304 Not Modified\r\nCache-Control: private, max-age=60, s-maxage=60\r\nEtag: "29f5400c"\r\nX-Ratelimit-Limit: 5000\r\nX-Ratelimit-Remaining: 4993\r\nX-Ratelimit-Reset: 1794036132\r\nX-Ratelimit-Resource: core\r\nX-Ratelimit-Used: 7\r\n\r\n';
  assert.deepEqual(githubReply(real), { status: 304, etag: '"29f5400c"', link: undefined, rate: { resource: 'core', remaining: 4993, limit: 5000, resetAt: 1794036132000 }, body: '' });
  const entries = [{ at: NOW - 10 * minute, api: 'rest', purpose: 'issues', status: 304, conditional: true, resource: 'core', remaining: 4993, limit: 5000, resetAt: NOW + 20 * minute },
    { at: NOW - 5 * minute, api: 'rest', purpose: 'claims', status: 200 }, { at: NOW - 2 * hour, api: 'rest', purpose: 'claims', status: 200 },
    { at: NOW - minute, api: 'graphql', purpose: 'dependencies', status: 200, resource: 'graphql', remaining: 4800, limit: 5000, resetAt: NOW + 30 * minute }];
  const usage = githubUsage(entries, NOW);
  assert.deepEqual({ calls: usage.calls, counted: usage.counted, conditional: usage.conditional, notModified: usage.notModified }, { calls: 3, counted: 1, conditional: 1, notModified: 1 });
  assert.deepEqual(githubBudget({ usage, share: 30, floor: 500 }), { state: 'normal', allowed: 1500, used: 1, share: 30, floor: 500 });
  assert.equal(githubBudget({ usage: { ...usage, counted: 1500 }, share: 30, floor: 500 }).state, 'low');
  assert.deepEqual(githubBudget({ usage, share: 30, floor: 4900 }), { state: 'reserve', allowed: 1500, used: 1, share: 30, floor: 4900, resource: 'graphql', remaining: 4800, resetAt: NOW + 30 * minute },
    'the GraphQL limit is below the floor');
  assert.equal(githubBudget({ usage, share: 30, floor: 4995 }).state, 'reserve');
  assert.equal(githubBudget({ usage, share: 30, floor: 4995 }).resource, 'core', 'the REST limit comes first');
  assert.equal(githubStatusLine({ usage, budget: githubBudget({ usage }) }),
    'GitHub calls in the last hour: 3 (dependencies 1, claims 1, issues 1); 1 of 1 conditional reads were 304 (100%); REST limit 4993 of 5000 left until 12:20Z; budget normal: Autopilot on this machine used 1 of 1500 (30%).');
});

test('native counter: a pdd command records each gh call in the ledger of its repository, keeps the result and the error, and runs other programs unchanged', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-github-native-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const seen = [];
  const exec = async (file, args, options) => {
    seen.push([file, options]);
    if (args.includes('fail')) throw Object.assign(Error('gh failed'), { code: 1, stdout: '', stderr: 'gh: Not Found (HTTP 404)\n' });
    return { stdout: file === 'gh' ? reply(200, { ok: true }) : 'x', stderr: '' };
  };
  const counted = nativeGithubCounter(exec, { stateRoot: dir, purpose: 'dependencies', now: () => NOW });
  await counted('gh', ['api', 'repos/owner/repo/issues/6']);
  assert.equal(existsSync(join(dir, 'github')), false, 'without an Autopilot ledger for the repository nothing is written');
  mkdirSync(join(dir, 'github')); writeFileSync(githubLedger({ root: dir, repository: 'owner/repo' }).file, '');
  seen.length = 0;
  assert.equal((await counted('git', ['status'], { cwd: dir, purpose: 'claims' })).stdout, 'x');
  assert.deepEqual(seen[0], ['git', { cwd: dir }], 'the purpose option never reaches the program');
  assert.match((await counted('gh', ['api', '--include', 'repos/Owner/Repo/issues/7'], { cwd: dir })).stdout, /^HTTP\/2.0 200/);
  await counted('gh', ['api', '--include', '--method', 'POST', 'graphql', '--input', '-'], { input: '{}', repository: 'Owner/Repo' });
  await assert.rejects(counted('gh', ['api', 'repos/owner/repo/issues/8', 'fail']), /gh failed/);
  await counted('gh', ['api', 'user']);
  assert.deepEqual(seen.slice(1).map(([, options]) => options), [{ cwd: dir }, { input: '{}' }, {}, {}]);
  const entries = githubLedger({ root: dir, repository: 'owner/repo' }).read();
  assert.deepEqual(entries.map(entry => [entry.api, entry.purpose, entry.status, entry.repo]),
    [['rest', 'dependencies', 200, 'owner/repo'], ['graphql', 'dependencies', 200, 'owner/repo'], ['rest', 'dependencies', 404, 'owner/repo']]);
  assert.deepEqual(readdirSync(join(dir, 'github')), [`${createHash('sha256').update('owner/repo').digest('hex').slice(0, 20)}.jsonl`],
    'gh api user names no repository and is not recorded');
});

test('status line: in reserve the budget part names the calls left and the floor', () => {
  const usage = githubUsage([{ at: NOW - minute, api: 'rest', purpose: 'claims', status: 200, resource: 'core', remaining: 120, limit: 5000, resetAt: NOW + 20 * minute }], NOW);
  assert.equal(githubStatusLine({ usage, budget: githubBudget({ usage }) }),
    'GitHub calls in the last hour: 1 (claims 1); no conditional reads; REST limit 120 of 5000 left until 12:20Z; budget reserve (120 REST calls left, below the floor of 1000): Autopilot on this machine used 1 of 1500 (30%).');
});

test('githubStateRoot honors PDD_STATE_DIR, XDG_STATE_HOME, HOME default, and explicit stateRoot override', () => {
  assert.equal(githubStateRoot({ HOME: '/u/a', PDD_STATE_DIR: '/custom/pdd-state', XDG_STATE_HOME: '/xdg/state' }), '/custom/pdd-state/autopilot');
  assert.equal(githubStateRoot({ HOME: '/u/a', XDG_STATE_HOME: '/xdg/state' }), '/xdg/state/pdd/autopilot');
  assert.equal(githubStateRoot({ HOME: '/u/a' }), '/u/a/.local/state/pdd/autopilot');
  assert.equal(githubStateRoot({ HOME: '/u/a', PDD_STATE_DIR: '/custom/pdd-state' }, '/override/root'), '/override/root');
});
