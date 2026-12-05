import assert from 'node:assert/strict';
import test from 'node:test';
import { runRequestAccess } from '../src/accounts/request-access.mjs';

test('only an explicit submission sends consent and status remains read-only', async () => {
  const messages = [];
  const calls = [];
  const states = ['not_requested', 'pending', 'approved'];
  const request = async (method, path, { body }) => {
    calls.push({ method, path, body });
    return {
      status: method === 'POST' ? 'pending' : states.shift(),
      current_terms_version: 'v1',
      github_login: 'fixture-user',
    };
  };
  const io = {
    stdin: { isTTY: false },
    stdout: { write: (text) => messages.push(text) },
    stderr: { write: (text) => messages.push(text) },
    request,
    pause: async () => {},
  };
  assert.equal(await runRequestAccess({ '--use-case': 'business' }, io), 2);
  assert.equal(await runRequestAccess({ '--status': true, '--wait': true }, io), 2);
  assert.equal(calls.length, 0);
  assert.equal(await runRequestAccess({ '--use-case': 'business', '--accept-terms': true }, io), 0);
  assert.deepEqual(calls[1].body, {
    accept_terms: true,
    terms_version: 'v1',
    use_case: 'business',
  });
  assert.equal(await runRequestAccess({ '--wait': true }, io), 0);
  assert.deepEqual(calls.map(({ method }) => method), ['GET', 'POST', 'GET', 'GET']);
  assert.ok(messages.some((line) => line.includes('approved')));
});

test('the last wait poll is bounded by the remaining deadline', async () => {
  let clock = 0;
  const timeouts = [];
  const io = {
    stdin: { isTTY: false }, stdout: { write() {} }, stderr: { write() {} },
    now: () => clock,
    pause: async () => { clock = 599_500; },
    request: async (method, path, options) => {
      assert.equal(method, 'GET');
      timeouts.push(options.timeoutMs);
      return { status: timeouts.length === 1 ? 'pending' : 'approved', current_terms_version: 'v1' };
    },
  };
  assert.equal(await runRequestAccess({ '--wait': true }, io), 0);
  assert.deepEqual(timeouts, [65_000, 500]);
});

async function offer(status, answers, { error } = {}) {
  const { offerAccessFromSetup } = await import('../src/accounts/request-access.mjs');
  const { PassThrough } = await import('node:stream');
  const stdin = new PassThrough();
  stdin.isTTY = true;
  let out = '';
  const stdout = new PassThrough();
  stdout.isTTY = true;
  stdout.on('data', (chunk) => { out += chunk; });
  const calls = [];
  const request = async (method, path, { body, timeoutMs }) => {
    calls.push({ method, body, timeoutMs });
    if (error) throw error;
    return { status: method === 'POST' ? 'pending' : status, current_terms_version: 'v1', github_login: 'fixture-user', rejection_reason: 'Add detail' };
  };
  const done = offerAccessFromSetup({ cwd: '.', env: {}, stdin, stdout, request });
  for (const answer of answers) {
    await new Promise((resolve) => setTimeout(resolve, 10));
    stdin.write(answer + '\n');
  }
  await done;
  stdin.end();
  return { out, calls };
}

test('setup offer joins the waitlist only after a yes and shows the Discord link', async () => {
  const joined = await offer('not_requested', ['y', '']);
  assert.deepEqual(joined.calls.map(({ method }) => method), ['GET', 'POST']);
  assert.equal(joined.calls[0].timeoutMs, 30_000);
  assert.deepEqual(joined.calls[1].body, { accept_terms: true, terms_version: 'v1', use_case: 'personal' });
  assert.match(joined.out, /You're on the PDD Cloud waitlist\./);
  assert.match(joined.out, /https:\/\/discord\.gg\/Yp4RTh8bG7/);

  const business = await offer('not_requested', ['yes', 'Business']);
  assert.equal(business.calls[1].body.use_case, 'business');

  for (const answer of ['', 'n', 'maybe']) {
    const skipped = await offer('not_requested', [answer]);
    assert.deepEqual(skipped.calls.map(({ method }) => method), ['GET']);
    assert.match(skipped.out, /Skipped\. Join later with pdd request-access\./);
  }
});

test('setup offer shows an existing status and asks nothing', async () => {
  for (const [status, expected] of [
    ['approved', /PDD Cloud access: approved\./],
    ['pending', /pending review/],
    ['rejected', /not approved\.\nReason: Add detail\nUpdate your request/],
  ]) {
    const { out, calls } = await offer(status, []);
    assert.equal(calls.length, 1);
    assert.match(out, expected);
    assert.doesNotMatch(out, /\[y\/N\]/);
  }
});

test('setup offer never throws and points to gh auth login without a credential', async () => {
  const missing = await offer('not_requested', [], { error: Object.assign(new Error('no token'), { code: 'missing_auth_token' }) });
  assert.match(missing.out, /sign in with gh auth login, then run pdd request-access/);
  const down = await offer('not_requested', [], { error: new Error('down') });
  assert.match(down.out, /Could not reach PDD Cloud/);
});
