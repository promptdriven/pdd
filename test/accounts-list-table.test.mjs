import assert from 'node:assert/strict';
import { execFile } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:http';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';
import test from 'node:test';

const run = promisify(execFile);
const entry = fileURLToPath(new URL('../bin/pdd.mjs', import.meta.url));
const ansi = /\x1b\[[0-9;]*m/;
const iso = /\d{4}-\d{2}-\d{2}T\d{2}:\d{2}/;

function seat(label, fields = {}) {
  return { account_id: label, label, provider: 'codex', state: 'ready', is_owner: true, ...fields };
}

async function fixture(t, records = [
    seat('extra', { provider: 'extra' }),
    seat('paused-cx', { state: 'paused' }),
    seat('sign-in-cx', { state: 'reauth_required', five_hour_used_percent: 23, weekly_used_percent: 29,
      weekly_reset_at: '2026-12-11T20:21:00Z', reset_credits_available: 17,
      last_refresh_at: '2001-01-01T12:34:56Z', access_token_expires_at: '2001-01-02T12:34:56Z' }),
    seat('fast-cx', { is_owner: false, owner_login: 'teammate', five_hour_used_percent: 50, weekly_used_percent: 2,
      weekly_reset_at: '2026-12-10T20:19:00Z', five_hour_reset_at: '2026-12-09T16:15:48Z',
      last_refresh_at: '2026-12-08T20:12:34Z', access_token_expires_at: '2026-12-15T20:11:22Z',
      reset_credits: [
        { id: 'later', expires_at: '2099-12-14T22:14:00Z' },
        { id: 'expired', expires_at: '2001-01-01T00:00:00Z' },
        { id: 'earlier', expires_at: '2099-12-12T22:14:00Z' },
      ] }),
    seat('claude-cx', { provider: 'claude' }),
    seat('cool-late', { state: 'cooling', weekly_used_percent: 100,
      weekly_reset_at: '2026-12-11T20:00:00Z', cooling_until: '2026-12-08' }),
    seat('default-cx', { five_hour_used_percent: 80, weekly_used_percent: 81, reset_credits_available: 0 }),
    seat('agy-cx', { provider: 'agy' }),
    seat('cool-soon', { state: 'cooling', five_hour_used_percent: 100,
      five_hour_reset_at: '2026-12-12T20:00:00Z', weekly_reset_at: '2026-12-12T20:00:00Z',
      cooling_until: '2026-12-09T20:00:00Z' }),
    seat('mid-cx', { five_hour_used_percent: 51, weekly_used_percent: 25 }),
    seat('cool-no-date', { state: 'cooling', weekly_used_percent: 100 }),
    seat('agy-sign-in', { provider: 'agy', state: 'reauth_required', is_owner: false, owner_login: 'teammate' }),
    seat('legacy+label', { provider: 'agy', state: 'reauth_required' }),
    seat('missing-label', { label: null, provider: 'agy', state: 'reauth_required' }),
    seat('malformed-seat', { label: 9, provider: 42 }),
  ]) {
  const pendingInvites = [
    { account_id: 'other', invite_id: 'new-invite', label: 'guest', provider: 'claude' },
    { account_id: 'fast-cx', invite_id: 'listed-invite' },
  ];
  const requests = [];
  const server = createServer((req, res) => {
    requests.push([req.method, req.url]);
    if (req.method === 'GET' && req.url === '/v1/accounts?refresh=true') {
      res.setHeader('Content-Type', 'application/json');
      res.end(JSON.stringify({ accounts: records, pending_invites: pendingInvites }));
    } else {
      res.writeHead(501).end();
    }
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const root = mkdtempSync(join(tmpdir(), 'pdd-list-'));
  t.after(() => {
    server.close();
    rmSync(root, { recursive: true, force: true });
  });
  const state = join(root, 'state');
  mkdirSync(state);
  writeFileSync(join(state, 'accounts-state.json'), JSON.stringify({
    version: 1, enrolled: true, providers: ['codex', 'claude', 'agy'],
    active: { codex: { account_id: 'default-cx', label: 'default-cx', provider: 'codex' } },
  }));
  const env = {
    PATH: process.env.PATH, HOME: root, PDD_STATE_DIR: state, PDD_USE_JS: '1',
    PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR,
    PDD_CLOUD_URL: `http://127.0.0.1:${server.address().port}`, TZ: 'America/Los_Angeles',
    GH_TOKEN: 'fixture-bearer', NO_COLOR: '',
  };
  const invoke = async (argv, { pty = false, env: extraEnv = {}, binary } = {}) => {
    const command = binary ?? process.execPath;
    const args = binary ? argv : [entry, ...argv];
    const [file, fileArgs] = pty
      ? ['python3', ['-c', 'import os, pty, sys; sys.exit(os.waitstatus_to_exitcode(pty.spawn(sys.argv[1:])))', command, ...args]]
      : [command, args];
    const result = await run(file, fileArgs, { cwd: root, env: { ...env, ...extraEnv }, timeout: 15000 });
    return result.stdout.replaceAll('\r\n', '\n');
  };
  return { records, pendingInvites, invoke, requests };
}

const implementations = [[undefined, 'JS']];
if (process.env.PDD_ACCOUNTS_TEST_BINARY) {
  implementations.push([process.env.PDD_ACCOUNTS_TEST_BINARY, 'Rust']);
}

for (const [binary, implementation] of implementations) {
  test(`accounts table groups, sorts, masks stale values, and uses local time (${implementation})`, async t => {
    const { invoke, requests } = await fixture(t);
    const output = await invoke(['accounts'], { binary });
    const lines = output.trimEnd().split('\n');
    const labels = lines.flatMap(line => {
      const match = /^(?:\* |  )([a-z][\w+-]*)\s+/.exec(line);
      return match && match[1] !== 'new-invite' ? [match[1]] : [];
    });
    assert.deepEqual(labels, [
      'default-cx', 'fast-cx', 'mid-cx', 'cool-soon', 'cool-late', 'cool-no-date',
      'paused-cx', 'sign-in-cx', 'claude-cx', 'agy-cx', 'agy-sign-in', 'legacy+label', 'missing-label', 'malformed-seat', 'extra',
    ]);
    const headings = lines.filter(line => /^(CODEX|CLAUDE|ANTIGRAVITY|EXTRA)\b|^-$/.test(line));
    assert.deepEqual(headings.map(line => line.split(/\s+/)[0]), ['CODEX', 'CLAUDE', 'ANTIGRAVITY', '-', 'EXTRA']);
    assert.match(lines[lines.indexOf('-') + 1], /^  malformed-seat\s+you\s+/);
    const row = label => lines.find(line => line.trimStart().startsWith(label));
    assert.match(row('fast-cx'), /teammate\s+50%\s+98%\s+Thu 12\/10 12:19\s+ready\s+2\s+Sat 12\/12 14:14$/);
    assert.match(row('sign-in-cx'), /you\s+—\s+—\s+—\s+\S+\s+\S+\s+\(1\)\s+—\s+—$/);
    assert.match(output, /^\(1\) .*\bpdd accounts add --provider codex --label sign-in-cx --replace$/m);
    assert.match(output, /^\(2\) .*teammate.*native pdd.*\bpdd accounts add --provider agy --label agy-sign-in --replace$/m);
    assert.doesNotMatch(output, /--label (?:legacy[-+]label|missing-label)/);
    assert.equal(lines.filter(line => /^\([34]\) /.test(line)).length, 2);
    const summary = lines.find(line => line.startsWith('Codex:'));
    const [counts, ...returnInfo] = summary.split('.');
    assert.deepEqual(counts.match(/\b\d+\b/g)?.map(Number), [3, 3, 1, 1]);
    const next = returnInfo.join('.');
    assert.match(next, /\bcool-soon\b/);
    assert.match(next, /Wed 12\/09 12:00/);
    assert.match(output, /\* default-cx\s+you\s+20%\s+19%.*\s0\s+—/);
    assert.match(row('claude-cx'), /ready$/);
    assert.equal(row('fast-cx').indexOf('%'), row('mid-cx').indexOf('%'));
    assert.match(output, /new-invite/);
    assert.doesNotMatch(output, /listed-invite/);
    assert.doesNotMatch(output, iso);
    assert.doesNotMatch(output, ansi);
    const utc = await invoke(['accounts', 'list'], { binary, env: { TZ: 'UTC' } });
    assert.match(utc, /Thu 12\/10 20:19/);
    assert.deepEqual(requests, Array(2).fill(['GET', '/v1/accounts?refresh=true']));
  });

  test(`accounts distinguishes unknown and observed quota (${implementation})`, async t => {
    const observed = '2026-12-08T20:12:34Z';
    const { invoke, requests } = await fixture(t, [
      seat('untimed', { provider: 'agy', five_hour_used_percent: 0, weekly_used_percent: 0 }),
      seat('reset-only', { provider: 'agy', five_hour_used_percent: null, weekly_used_percent: 0,
        weekly_reset_at: '2026-12-10T20:19:00Z' }),
      seat('observed', { provider: 'agy', five_hour_used_percent: 0, weekly_used_percent: null, quota_as_of: observed }),
      seat('refreshed', { provider: 'agy', five_hour_used_percent: 0, weekly_used_percent: 0, refreshed_at: '2016-12-31T23:59:60Z' }),
      seat('other-window', { provider: 'agy', five_hour_used_percent: 0, weekly_used_percent: 25,
        weekly_reset_at: '2026-12-10T20:19:00Z', quota_as_of: '2026-12-08T24:00:00Z' }),
      seat('masked', { provider: 'agy', state: 'reauth_required', quota_as_of: observed }),
    ]);
    const rows = output => Object.fromEntries(output.split('\n').filter(line => /^  [a-z][\w-]*\s+you\s+/.test(line))
      .map(line => { const [label, ...fields] = line.trim().split(/\s+/); return [label, fields]; }));
    const compact = await invoke(['accounts'], { binary });
    const quotas = rows(compact);
    assert.deepEqual(Object.keys(quotas).slice(0, 5), ['untimed', 'reset-only', 'refreshed', 'other-window', 'observed']);
    assert.deepEqual(quotas.untimed.slice(1, 3), ['100%', '100%']);
    assert.deepEqual(quotas['reset-only'].slice(1, 3), ['—', '100%']);
    assert.deepEqual(quotas.observed.slice(1, 3), ['100%', '—']);
    assert.deepEqual(quotas.refreshed.slice(1, 3), ['100%', '100%']);
    assert.deepEqual(quotas['other-window'].slice(1, 3), ['100%', '75%']);
    assert.doesNotMatch(compact, iso);
    const wide = await invoke(['accounts', '--wide'], { binary });
    assert.match(wide, /QUOTA AS OF/);
    assert.equal(rows(wide).observed.at(-1), '2026-12-08T20:12:34.000Z');
    assert.equal(rows(wide).refreshed.at(-3), '2017-01-01T00:00:00.000Z');
    for (const label of ['untimed', 'refreshed', 'other-window', 'masked']) {
      assert.equal(rows(wide)[label].at(-1), '—');
    }
    const json = JSON.parse(await invoke(['accounts', '--json'], { binary }));
    assert.equal(json.accounts[0].weekly_left_percent, 100);
    assert.equal(json.accounts[2].quota_as_of, observed);
    assert.deepEqual(requests, Array(3).fill(['GET', '/v1/accounts?refresh=true']));
  });

  test(`accounts wide timing, original JSON contract and terminal color (${implementation})`, async t => {
    const { invoke, records, pendingInvites, requests } = await fixture(t);
    const wide = await invoke(['accounts', 'list', '--wide'], { binary });
    const wideRow = wide.split('\n').find(line => line.trimStart().startsWith('fast-cx'));
    assert.match(wideRow, /2026-12-10T20:19:00.*2026-12-09T16:15:48.*2026-12-08T20:12:34.*2026-12-15T20:11:22/);
    assert.doesNotMatch(wide, /2001-01-0[12]T12:34:56/);
    const json = await invoke(['accounts', '--json'], { binary });
    const payload = JSON.parse(json);
    assert.deepEqual(Object.keys(payload).sort(), ['accounts', 'active', 'pending_invites']);
    const remaining = [[null, null], [null, null], [77, 71], [50, 98], [null, null],
      [null, 0], [20, 19], [null, null], [0, null], [49, 75], [null, 0], [null, null], [null, null], [null, null], [null, null]];
    assert.deepEqual(payload.accounts, records.map((record, index) => ({
      ...record,
      ...(binary && record.access_token_expires_at ? { access_token_expires_at: '[redacted]' } : {}),
      five_hour_left_percent: remaining[index][0],
      weekly_left_percent: remaining[index][1],
    })));
    assert.deepEqual(payload.pending_invites, pendingInvites);
    assert.equal(payload.active.codex.account_id, 'default-cx');
    assert.equal(json, await invoke(['accounts', 'list', '--json'], { binary }));
    assert.equal(json, await invoke(['accounts', '--wide', '--json'], { binary }));
    const colored = await invoke(['accounts'], { binary, pty: true });
    for (const [value, color] of [['50%', 32], ['49%', 33], ['20%', 33], ['19%', 31], ['ready', 32], ['cooling', 33], ['sign in', 31]]) {
      assert.ok(colored.includes(`\x1b[${color}m${value}\x1b[0m`), `expected color for ${value}`);
    }
    const noColor = await invoke(['accounts'], { binary, pty: true, env: { NO_COLOR: '1' } });
    assert.doesNotMatch(noColor, ansi);
    assert.equal(colored.replace(/\x1b\[[0-9;]*m/g, ''), noColor);
    assert.deepEqual(requests, Array(6).fill(['GET', '/v1/accounts?refresh=true']));
  });
}
