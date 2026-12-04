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
  assert.deepEqual(timeouts, [20_000, 500]);
});
