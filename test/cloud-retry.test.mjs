import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  cloudAccountsRequest,
  cloudRetryDelayMs,
  listCloudAccounts,
  shouldRetryCloudFailure,
} from '../src/accounts/cloud-client.mjs';
import { leaseCloudAccount } from '../src/accounts/cloud-leases.mjs';
import { runAccountsCli } from '../src/accounts/cli-dispatch.mjs';

const { cases } = JSON.parse(readFileSync(new URL('./fixtures/cloud-retry-cases.json', import.meta.url), 'utf8'));

function sandbox(t) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-cloud-retry-')));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const dir of ['home', 'state', 'work']) mkdirSync(join(root, dir), { recursive: true });
  return {
    cwd: join(root, 'work'),
    env: { HOME: join(root, 'home'), PDD_STATE_DIR: join(root, 'state'), PDD_CLOUD_URL: 'https://cloud.example.com', GH_TOKEN: 'ghu_retryTestToken123456', PATH: process.env.PATH },
  };
}

function reply(status, body = null, headers = {}) {
  return new Response(body === null ? '' : JSON.stringify(body), { status, headers: { 'content-type': 'application/json', ...headers } });
}

function scripted(replies) {
  const calls = [];
  return {
    calls,
    fetch: async (url, init) => {
      calls.push({ url, method: init.method });
      const next = typeof replies === 'function' ? replies(url) : replies[Math.min(calls.length - 1, replies.length - 1)];
      if (next instanceof Error) throw next;
      return next;
    },
  };
}

test('shared retry table: decision and wait before jitter', () => {
  assert.ok(cases.length >= 20);
  for (const c of cases) {
    const input = { method: c.method, path: c.path, status: c.status ?? null, body: c.body ?? null, failure: c.failure ?? null };
    assert.equal(shouldRetryCloudFailure(input), c.retry, c.name);
    if (c.retry) assert.equal(cloudRetryDelayMs({ retryAfter: c.retry_after ?? null, failure: c.failure ?? null }, () => 0), c.delay_ms, c.name);
  }
  assert.equal(cloudRetryDelayMs({ retryAfter: '1' }, () => 0.9999), 1250, 'jitter adds at most 250 ms');
});

test('GET retries a 503 store_busy once after Retry-After, then succeeds', async t => {
  const sb = sandbox(t);
  const sleeps = [];
  const srv = scripted([
    reply(503, { error: 'store_busy', retryable: true }, { 'retry-after': '1' }),
    reply(200, { accounts: [{ account_id: 'acc_1', label: 'cx-1', provider: 'codex' }], pending_invites: [] }),
  ]);
  const res = await listCloudAccounts({ refresh: true, cwd: sb.cwd, env: sb.env }, { fetch: srv.fetch, sleep: async ms => { sleeps.push(ms); } });
  assert.equal(srv.calls.length, 2);
  assert.equal(res.accounts[0].label, 'cx-1');
  assert.equal(sleeps.length, 1);
  assert.ok(sleeps[0] >= 1000 && sleeps[0] <= 1250, `waited ${sleeps[0]} ms`);
});

test('cousins: 502 and network error retry for GET; unknown 500, lease 502 and enroll 503 do not', async t => {
  const sb = sandbox(t);
  const noSleep = { sleep: async () => {} };
  const ok = () => reply(200, { accounts: [], pending_invites: [] });

  const bad502 = scripted([reply(502), ok()]);
  await listCloudAccounts({ cwd: sb.cwd, env: sb.env }, { fetch: bad502.fetch, ...noSleep });
  assert.equal(bad502.calls.length, 2);

  const reset = scripted([Object.assign(new TypeError('fetch failed'), { cause: { code: 'ECONNRESET' } }), ok()]);
  await listCloudAccounts({ cwd: sb.cwd, env: sb.env }, { fetch: reset.fetch, ...noSleep });
  assert.equal(reset.calls.length, 2);

  const unknown500 = scripted([reply(500, { error: 'cloud_account_error', message: 'Cloud account operation failed.' }), ok()]);
  await assert.rejects(() => listCloudAccounts({ cwd: sb.cwd, env: sb.env }, { fetch: unknown500.fetch, ...noSleep }), err => err.status === 500);
  assert.equal(unknown500.calls.length, 1);

  const lease502 = scripted([reply(502), ok()]);
  await assert.rejects(() => leaseCloudAccount({ provider: 'codex', updateState: false }, { cwd: sb.cwd, env: sb.env }, { fetch: lease502.fetch, ...noSleep }), err => err.status === 502);
  assert.equal(lease502.calls.length, 1, 'a 502 may come after the server issued a lease');

  const lease503 = scripted([reply(503, { error: 'store_busy', retryable: true }), reply(200, { state: 'all_cooling', wake_at: null, lease: null })]);
  const leased = await leaseCloudAccount({ provider: 'codex', updateState: false }, { cwd: sb.cwd, env: sb.env }, { fetch: lease503.fetch, ...noSleep });
  assert.equal(lease503.calls.length, 2);
  assert.equal(leased.state, 'all_cooling');

  const enroll503 = scripted([reply(503, { retryable: true }), ok()]);
  await assert.rejects(() => cloudAccountsRequest('POST', '/v1/accounts', { body: { provider: 'codex' }, cwd: sb.cwd, env: sb.env }, { fetch: enroll503.fetch, ...noSleep }), err => err.status === 503);
  assert.equal(enroll503.calls.length, 1);
});

test('retries stop at one and never wait past the deadline', async t => {
  const sb = sandbox(t);
  const busy = () => reply(503, { error: 'store_busy', retryable: true }, { 'retry-after': '1' });
  const twice = scripted(busy);
  await assert.rejects(() => listCloudAccounts({ cwd: sb.cwd, env: sb.env }, { fetch: twice.fetch, sleep: async () => {} }), err => err.status === 503);
  assert.equal(twice.calls.length, 2);

  const short = scripted(busy);
  const sleeps = [];
  await assert.rejects(() => listCloudAccounts({ cwd: sb.cwd, env: sb.env, timeoutMs: 500 }, { fetch: short.fetch, sleep: async ms => { sleeps.push(ms); } }), err => err.status === 503);
  assert.equal(short.calls.length, 1, 'a 1 s wait does not fit in a 500 ms budget');
  assert.deepEqual(sleeps, []);

  const off = scripted(busy);
  await assert.rejects(() => listCloudAccounts({ cwd: sb.cwd, env: sb.env, maxRetries: 0 }, { fetch: off.fetch, sleep: async () => {} }));
  assert.equal(off.calls.length, 1);
});

test('pdd accounts shows the saved list with a note when the live refresh keeps failing', async t => {
  const sb = sandbox(t);
  const account = { account_id: 'acc_1', label: 'cx-1', provider: 'codex', state: 'ready', five_hour_used_percent: 10, weekly_used_percent: 20 };
  const ports = (refreshReply) => {
    const srv = scripted(url => (String(url).includes('refresh=true') ? refreshReply() : reply(200, { accounts: [account], pending_invites: [] })));
    return { srv, ports: { fetch: srv.fetch, sleep: async () => {} } };
  };

  const busy = ports(() => reply(503, { error: 'store_busy', retryable: true }));
  const human = await runAccountsCli({ commandId: 'accounts', cwd: sb.cwd, env: sb.env, stdout: {} }, busy.ports);
  assert.equal(human.exitCode, 0);
  assert.match(human.message, /cx-1/);
  assert.match(human.message, /numbers may be old/);
  assert.deepEqual(busy.srv.calls.map(c => new URL(c.url).search), ['?refresh=true', '?refresh=true', '']);

  const stderr = [];
  const jsonBusy = ports(() => reply(500, { error: 'store_busy', retryable: true }));
  const json = await runAccountsCli({ commandId: 'accounts', options: { '--json': true }, cwd: sb.cwd, env: sb.env, stdout: {} }, { ...jsonBusy.ports, stderr: { write: s => stderr.push(s) } });
  assert.equal(json.exitCode, 0);
  assert.equal(JSON.parse(json.message).accounts[0].label, 'cx-1', 'stdout stays plain JSON');
  assert.match(stderr.join(''), /numbers may be old/);

  const denied = ports(() => reply(401, { error: 'unauthorized' }));
  const refused = await runAccountsCli({ commandId: 'accounts', cwd: sb.cwd, env: sb.env, stdout: {} }, denied.ports);
  assert.notEqual(refused.exitCode, 0);
  assert.equal(denied.srv.calls.length, 1, 'a 401 is not a short server problem');
});
