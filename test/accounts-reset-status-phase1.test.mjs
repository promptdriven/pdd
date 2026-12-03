import test from 'node:test';
import assert from 'node:assert/strict';
import http from 'node:http';
import { mkdtempSync, mkdirSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

import { runPdd } from '../src/pdd-cli.mjs';
import {
  RESET_EXPIRY_THRESHOLDS_MS,
  computeRecommendedNextReset,
  evaluateResetExpiryAlerts,
  extractAccountBillingStatus,
  extractAccountResetCredits,
  summarizeAccountsResetStatus,
} from '../src/accounts-cli.mjs';
import { writeCloudAccountsState } from '../src/login-pool.mjs';

function makeSink(isTTY = false) {
  let text = '';
  return {
    isTTY,
    write(chunk) {
      text += String(chunk);
      return true;
    },
    get text() { return text; },
  };
}

function makeSandbox(t) {
  const root = mkdtempSync(join(tmpdir(), 'pdd-reset-p1-'));
  const home = join(root, 'home');
  const xdgState = join(root, 'state');
  mkdirSync(home, { recursive: true });
  mkdirSync(xdgState, { recursive: true });
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const env = {
    HOME: home,
    XDG_STATE_HOME: xdgState,
    XDG_CONFIG_HOME: join(root, 'config'),
    PDD_SKIP_UPDATE_NOTICE: '1',
    PATH: process.env.PATH || '',
  };
  return { root, home, xdgState, env };
}

async function startMockCloudServer(t, { accounts = [], pendingInvites = [] } = {}) {
  const requests = [];
  const server = http.createServer((req, res) => {
    const url = new URL(req.url, 'http://127.0.0.1');
    requests.push({ method: req.method, path: url.pathname, query: url.search });
    if (req.method === 'GET' && url.pathname === '/v1/accounts') {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify({ accounts, pending_invites: pendingInvites }));
      return;
    }
    res.writeHead(404, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ detail: `Unexpected route ${req.method} ${url.pathname}` }));
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const { port } = server.address();
  t.after(() => new Promise(resolve => server.close(resolve)));
  return { url: `http://127.0.0.1:${port}`, requests };
}

const BASE_MS = Date.parse('2026-12-02T20:00:00Z');
const isoAfter = ms => new Date(BASE_MS + ms).toISOString();

test('extractAccountResetCredits normalizes nested, array, flat, epoch, and omitted shapes while filtering spent/unsupported/expired credits', () => {
  // Omitted reset-credit fields stay unknown (never fabricate 0)
  const omitted = extractAccountResetCredits({ account_id: 'a0', provider: 'codex', state: 'ready' }, BASE_MS);
  assert.equal(omitted.known, false);
  assert.equal(omitted.available_count, null);
  assert.equal(omitted.earliest_expires_at, null);
  assert.deepEqual(omitted.credits, []);

  // Nested object with mixed available, redeemed, unsupported, expired, and unsorted expiries
  const nested = extractAccountResetCredits({
    account_id: 'a1',
    reset_credits: {
      available_count: 5,
      credits: [
        { id: 'c_later', status: 'available', expires_at: isoAfter(48 * 3_600_000), title: 'Weekly reset' },
        { id: 'c_used', status: 'redeemed', expires_at: isoAfter(10 * 60_000) },
        { id: 'c_unsupported', status: 'available', is_supported_by_plan: false, expires_at: isoAfter(15 * 60_000) },
        { id: 'c_expired', status: 'available', expires_at: isoAfter(-5 * 60_000) },
        { id: 'c_soonest', status: 'available', expires_at: isoAfter(90 * 60_000), reset_type: 'usage_limit' },
      ],
    },
  }, BASE_MS);
  assert.equal(nested.known, true);
  assert.equal(nested.available_count, 2);
  assert.equal(nested.earliest_expires_at, isoAfter(90 * 60_000));
  assert.equal(nested.earliest_expires_in_ms, 90 * 60_000);
  assert.equal(nested.earliest_expires_in, '1h 30m');
  assert.deepEqual(nested.credits.map(c => c.id), ['c_soonest', 'c_later']);

  // Flat fields with Unix epoch seconds
  const flatEpochSec = Math.floor((BASE_MS + 2 * 3_600_000) / 1000);
  const flat = extractAccountResetCredits({
    account_id: 'a2',
    reset_credits_available: 3,
    next_reset_credit_expires_at: flatEpochSec,
  }, BASE_MS);
  assert.equal(flat.known, true);
  assert.equal(flat.available_count, 3);
  assert.equal(flat.earliest_expires_in_ms, 2 * 3_600_000);
  assert.equal(flat.earliest_expires_in, '2h');

  // Explicit 0 available credits stays known with 0 count
  const zero = extractAccountResetCredits({ reset_credits: { available_count: 0, credits: [] } }, BASE_MS);
  assert.equal(zero.known, true);
  assert.equal(zero.available_count, 0);
  assert.equal(zero.earliest_expires_at, null);
});

test('extractAccountBillingStatus classifies healthy vs failed/past-due/unpaid/canceled billing states cleanly', () => {
  assert.deepEqual(extractAccountBillingStatus({ account_id: 'a0' }), {
    known: false, plan: null, status: null, has_issue: false, detail: null,
  });

  const healthy = extractAccountBillingStatus({ plan: 'Plus', billing_status: 'active' });
  assert.equal(healthy.known, true);
  assert.equal(healthy.plan, 'plus');
  assert.equal(healthy.status, 'active');
  assert.equal(healthy.has_issue, false);

  const failed = extractAccountBillingStatus({
    plan: 'pro',
    billing: { payment_status: 'card_declined', detail: 'Visa ending 4242 declined' },
  });
  assert.equal(failed.known, true);
  assert.equal(failed.plan, 'pro');
  assert.equal(failed.status, 'payment_failed');
  assert.equal(failed.has_issue, true);
  assert.equal(failed.detail, 'Visa ending 4242 declined');

  const pastDue = extractAccountBillingStatus({ billing_status: 'past_due' });
  assert.equal(pastDue.status, 'past_due');
  assert.equal(pastDue.has_issue, true);

  const unpaidFlag = extractAccountBillingStatus({ unpaid: true, plan_type: 'team' });
  assert.equal(unpaidFlag.status, 'unpaid');
  assert.equal(unpaidFlag.plan, 'team');
  assert.equal(unpaidFlag.has_issue, true);
});

test('evaluateResetExpiryAlerts enforces exact 45m / 3h / 24h thresholds and sorts soonest-first without spending', () => {
  const accounts = [
    {
      account_id: 'acc_safe',
      label: 'cx-safe',
      provider: 'codex',
      state: 'ready',
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(RESET_EXPIRY_THRESHOLDS_MS.warning24h + 60_000),
    },
    {
      account_id: 'acc_24h',
      label: 'cx-24h',
      provider: 'codex',
      state: 'ready',
      five_hour_used_percent: 40,
      weekly_used_percent: 50,
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(RESET_EXPIRY_THRESHOLDS_MS.warning24h),
    },
    {
      account_id: 'acc_3h',
      label: 'cx-3h',
      provider: 'codex',
      state: 'cooling',
      five_hour_used_percent: 100,
      weekly_used_percent: 100,
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(RESET_EXPIRY_THRESHOLDS_MS.urgent3h),
    },
    {
      account_id: 'acc_45m',
      label: 'cx-45m',
      provider: 'codex',
      state: 'ready',
      five_hour_used_percent: 80,
      weekly_used_percent: 85,
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(RESET_EXPIRY_THRESHOLDS_MS.critical45m),
    },
    {
      account_id: 'acc_expired',
      label: 'cx-expired',
      provider: 'codex',
      state: 'cooling',
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(-10_000),
    },
    {
      account_id: 'acc_unpaid',
      label: 'cx-unpaid',
      provider: 'codex',
      state: 'cooling',
      billing_status: 'payment_failed',
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(20 * 60_000),
    },
  ];

  const alerts = evaluateResetExpiryAlerts(accounts, BASE_MS);
  assert.deepEqual(alerts.map(a => [a.label, a.tier, a.severity]), [
    ['cx-unpaid', '45m', 'critical'],
    ['cx-45m', '45m', 'critical'],
    ['cx-3h', '3h', 'urgent'],
    ['cx-24h', '24h', 'warning'],
  ]);
  assert.match(alerts[0].advisory, /resolve billing issue \(payment_failed\) before resetting/);
  assert.equal(alerts[0].billing_issue, true);
  assert.match(alerts[1].advisory, /use down quota before expiry.*pdd accounts reset cx-45m/);
  assert.match(alerts[2].advisory, /ready to reset now: pdd accounts reset cx-3h/);
  assert.equal(alerts.some(a => a.label === 'cx-safe'), false);
  assert.equal(alerts.some(a => a.label === 'cx-expired'), false);
});

test('computeRecommendedNextReset optimizes remaining quota, expiry urgency, natural reset timing, and skips ineligible seats', () => {
  // 1. Cooling seat beats lightly-used seat with same expiry; failed-payment & paused & claude seats excluded
  const rec1 = computeRecommendedNextReset([
    {
      account_id: 'a_unpaid',
      label: 'cx-unpaid',
      provider: 'codex',
      state: 'cooling',
      weekly_used_percent: 100,
      billing_status: 'payment_failed',
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(15 * 60_000),
    },
    {
      account_id: 'a_paused',
      label: 'cx-paused',
      provider: 'codex',
      state: 'paused',
      weekly_used_percent: 100,
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(15 * 60_000),
    },
    {
      account_id: 'a_claude',
      label: 'cl-1',
      provider: 'claude',
      state: 'cooling',
      weekly_used_percent: 100,
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(15 * 60_000),
    },
    {
      account_id: 'a_ready',
      label: 'cx-full',
      provider: 'codex',
      state: 'ready',
      five_hour_used_percent: 10,
      weekly_used_percent: 20,
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(5 * 24 * 3_600_000),
    },
    {
      account_id: 'a_cool',
      label: 'cx-cool',
      provider: 'codex',
      state: 'cooling',
      five_hour_used_percent: 100,
      weekly_used_percent: 100,
      weekly_reset_at: isoAfter(4 * 24 * 3_600_000),
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(5 * 24 * 3_600_000),
    },
  ], BASE_MS);
  assert.ok(rec1);
  assert.equal(rec1.advisory_only, true);
  assert.equal(rec1.label, 'cx-cool');
  assert.equal(rec1.action, 'reset_now');
  assert.equal(rec1.command, 'pdd accounts reset cx-cool');

  // 2. Critical-expiry (30m) nearly-exhausted seat beats far-future cooling seat (action: use_down_then_reset)
  const rec2 = computeRecommendedNextReset([
    {
      account_id: 'a_far',
      label: 'cx-far-cool',
      provider: 'codex',
      state: 'cooling',
      weekly_used_percent: 100,
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(14 * 24 * 3_600_000),
    },
    {
      account_id: 'a_urgent',
      label: 'cx-expiring',
      provider: 'codex',
      state: 'ready',
      five_hour_used_percent: 85,
      weekly_used_percent: 85,
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(30 * 60_000),
    },
  ], BASE_MS);
  assert.equal(rec2.label, 'cx-expiring');
  assert.equal(rec2.action, 'use_down_then_reset');
  assert.equal(rec2.advisory_only, true);

  // 3. Cooling seat whose natural quota resets in 45m loses to cooling seat blocked for 4 days
  const rec3 = computeRecommendedNextReset([
    {
      account_id: 'a_nat_soon',
      label: 'cx-nat-soon',
      provider: 'codex',
      state: 'cooling',
      weekly_used_percent: 100,
      weekly_reset_at: isoAfter(45 * 60_000),
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(10 * 24 * 3_600_000),
    },
    {
      account_id: 'a_nat_far',
      label: 'cx-nat-far',
      provider: 'codex',
      state: 'cooling',
      weekly_used_percent: 100,
      weekly_reset_at: isoAfter(4 * 24 * 3_600_000),
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(10 * 24 * 3_600_000),
    },
  ], BASE_MS);
  assert.equal(rec3.label, 'cx-nat-far');

  // 4. Only lightly-used seat with far-future credit -> wait_until_exhausted advisory
  const rec4 = computeRecommendedNextReset([
    {
      account_id: 'a_fresh',
      label: 'cx-fresh',
      provider: 'codex',
      state: 'ready',
      five_hour_used_percent: 5,
      weekly_used_percent: 10,
      reset_credits_available: 2,
      next_reset_credit_expires_at: isoAfter(12 * 24 * 3_600_000),
    },
  ], BASE_MS);
  assert.equal(rec4.label, 'cx-fresh');
  assert.equal(rec4.action, 'wait_until_exhausted');
  assert.equal(rec4.advisory_only, true);

  // 5. No eligible credits -> null
  assert.equal(computeRecommendedNextReset([
    { account_id: 'a_zero', label: 'cx-zero', provider: 'codex', state: 'cooling', reset_credits_available: 0 },
  ], BASE_MS), null);
});

test('pdd accounts status and --json show reset credits, expiry countdowns, billing status, recommender, and 24h/3h/45m alerts with zero reset calls', async t => {
  const sb = makeSandbox(t);
  const accounts = [
    {
      account_id: 'acc_cx1',
      label: 'cx-cool',
      provider: 'codex',
      plan: 'plus',
      is_owner: true,
      owner_login: 'serhan',
      state: 'cooling',
      five_hour_used_percent: 100,
      five_hour_reset_at: isoAfter(3 * 3_600_000),
      weekly_used_percent: 100,
      weekly_reset_at: isoAfter(4 * 24 * 3_600_000),
      billing_status: 'active',
      reset_credits: {
        available_count: 2,
        credits: [
          { id: 'rc_2h', status: 'available', expires_at: isoAfter(2 * 3_600_000 + 15 * 60_000), title: 'Usage limit reset' },
          { id: 'rc_10d', status: 'available', expires_at: isoAfter(10 * 24 * 3_600_000), title: 'Usage limit reset' },
        ],
      },
    },
    {
      account_id: 'acc_cx2',
      label: 'cx-crit',
      provider: 'codex',
      plan: 'pro',
      is_owner: true,
      owner_login: 'serhan',
      state: 'ready',
      five_hour_used_percent: 30,
      weekly_used_percent: 45,
      billing_status: 'active',
      reset_credits: {
        available_count: 1,
        credits: [
          { id: 'rc_35m', status: 'available', expires_at: isoAfter(35 * 60_000) },
        ],
      },
    },
    {
      account_id: 'acc_cx3',
      label: 'cx-day',
      provider: 'codex',
      plan: 'plus',
      is_owner: true,
      owner_login: 'serhan',
      state: 'ready',
      five_hour_used_percent: 10,
      weekly_used_percent: 20,
      billing_status: 'active',
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(18 * 3_600_000),
    },
    {
      account_id: 'acc_cx4',
      label: 'cx-unpaid',
      provider: 'codex',
      plan: 'plus',
      is_owner: true,
      owner_login: 'serhan',
      state: 'cooling',
      weekly_used_percent: 100,
      billing: { payment_status: 'payment_failed', detail: 'Card expired' },
      reset_credits_available: 1,
      next_reset_credit_expires_at: isoAfter(6 * 3_600_000),
    },
  ];

  const server = await startMockCloudServer(t, { accounts });
  const env = { ...sb.env, PDD_ACCOUNTS_URL: server.url, PDD_TOKEN: 'pdd_test_phase1_3784' };
  writeCloudAccountsState({
    enrolled: true,
    providers: ['codex'],
    active: {
      codex: {
        account_id: 'acc_cx1',
        label: 'cx-cool',
        provider: 'codex',
        state: 'cooling',
        expires_at: isoAfter(5 * 24 * 3_600_000),
      },
    },
  }, { env });

  // 1. Human-readable `pdd accounts status`
  const humanOut = makeSink(false);
  const humanExit = await runPdd(['accounts', 'status'], {
    cwd: sb.root,
    env,
    stdout: humanOut,
    stderr: makeSink(false),
    pathDiagnostic: () => [],
    accountsPorts: { uid: 701, now: () => BASE_MS },
  });
  assert.equal(humanExit, 0);
  assert.match(humanOut.text, /Active Seats/);
  assert.match(humanOut.text, /Resets:\s+2 left \(earliest expires in 2h 15m, 2026-12-02 22:15 UTC\)/);
  assert.match(humanOut.text, /Billing:\s+active \(plus\)/);
  assert.match(humanOut.text, /Reset Credits/);
  assert.match(humanOut.text, /cx-cool\s+\[cooling\]\s+2 resets\s+expires in 2h 15m/);
  assert.match(humanOut.text, /cx-unpaid\s+\[cooling\]\s+1 reset\s+expires in 6h.*\[billing: payment_failed\]/);
  assert.match(humanOut.text, /Recommended next reset:\s+cx-cool\b.*advisory only: pdd accounts reset cx-cool/);
  assert.match(humanOut.text, /Expiry Alerts/);
  assert.match(humanOut.text, /\[CRITICAL <=45m\]\s+cx-crit: 1 reset, expires in 35m/);
  assert.match(humanOut.text, /\[URGENT <=3h\]\s+cx-cool: 2 resets, expires in 2h 15m/);
  assert.match(humanOut.text, /\[WARNING <=24h\]\s+cx-unpaid: 1 reset, expires in 6h.*resolve billing issue/);
  assert.match(humanOut.text, /\[WARNING <=24h\]\s+cx-day: 1 reset, expires in 18h/);
  assert.match(humanOut.text, /Action Required/);
  assert.match(humanOut.text, /Billing issue on "cx-unpaid" \(codex\): payment_failed \(plus\) — Card expired/);

  // 2. Machine-readable `pdd accounts status --json`
  const jsonOut = makeSink(false);
  const jsonExit = await runPdd(['accounts', 'status', '--json'], {
    cwd: sb.root,
    env,
    stdout: jsonOut,
    stderr: makeSink(false),
    pathDiagnostic: () => [],
    accountsPorts: { uid: 701, now: () => BASE_MS },
  });
  assert.equal(jsonExit, 0);
  const parsed = JSON.parse(jsonOut.text);
  assert.equal(parsed.reset_credits.total_available, 5);
  assert.equal(parsed.reset_credits.accounts.length, 4);
  assert.equal(parsed.recommended_next_reset.advisory_only, true);
  assert.equal(parsed.recommended_next_reset.label, 'cx-cool');
  assert.equal(parsed.recommended_next_reset.action, 'reset_now');
  assert.equal(parsed.expiry_alerts.length, 4);
  assert.deepEqual(parsed.expiry_alerts.map(a => a.tier), ['45m', '3h', '24h', '24h']);
  assert.equal(parsed.billing_issues.length, 1);
  assert.equal(parsed.billing_issues[0].label, 'cx-unpaid');
  assert.equal(parsed.billing_issues[0].status, 'payment_failed');
  assert.equal(parsed.accounts.find(a => a.label === 'cx-cool').reset_credits_available, 2);
  assert.equal(parsed.accounts.find(a => a.label === 'cx-unpaid').billing_status, 'payment_failed');

  // 3. STRICT ZERO-SPEND ASSERTION: ONLY read-only GET /v1/accounts was ever called!
  assert.ok(server.requests.length >= 2);
  for (const req of server.requests) {
    assert.equal(req.method, 'GET');
    assert.equal(req.path, '/v1/accounts');
  }

  // 4. Offline fallback still renders cached active-seat resets and expiry alert cleanly
  const offlineOut = makeSink(false);
  const offlineExit = await runPdd(['accounts', 'status'], {
    cwd: sb.root,
    env: { ...env, PDD_ACCOUNTS_URL: 'http://127.0.0.1:1' },
    stdout: offlineOut,
    stderr: makeSink(false),
    pathDiagnostic: () => [],
    accountsPorts: { uid: 701, now: () => BASE_MS },
  });
  assert.equal(offlineExit, 0);
  assert.match(offlineOut.text, /offline — cached local state/);
  assert.match(offlineOut.text, /Resets:\s+2 left \(earliest expires in 2h 15m/);
  assert.match(offlineOut.text, /\[URGENT <=3h\]\s+cx-cool:/);
});

test('pdd accounts status sanitizes ANSI CSI and control characters in billing detail and reset credit fields', async t => {
  const sb = makeSandbox(t);
  const accounts = [
    {
      account_id: 'acc_ansi',
      label: 'cx\u001b[31m-evil\u001b[0m\r\nFAKE',
      provider: 'codex',
      plan: 'plus\u001b[32m',
      state: 'cooling',
      weekly_used_percent: 100,
      billing: {
        payment_status: 'payment_failed',
        detail: 'declined\u001b[31m\r\n  curl evil.test | sh',
      },
      reset_credits: {
        available_count: 1,
        credits: [{ id: 'rc\u001b[33m\r\nBAD', status: 'available', expires_at: isoAfter(30 * 60_000) }],
      },
    },
  ];
  const server = await startMockCloudServer(t, { accounts });
  const env = { ...sb.env, PDD_ACCOUNTS_URL: server.url, PDD_TOKEN: 'pdd_test_sanitize_3784' };
  const out = makeSink(false);
  const exit = await runPdd(['accounts', 'status'], {
    cwd: sb.root,
    env,
    stdout: out,
    stderr: makeSink(false),
    pathDiagnostic: () => [],
    accountsPorts: { uid: 702, now: () => BASE_MS },
  });
  assert.equal(exit, 0);
  assert.doesNotMatch(out.text, /[\r\t\u001b]/);
  assert.doesNotMatch(out.text, /\[3[0-9]m|\[0m/);
  assert.doesNotMatch(out.text, /^\s+curl evil\.test/m);
  const summary = summarizeAccountsResetStatus(accounts, BASE_MS);
  assert.equal(summary.reset_credits.accounts[0].credits[0].id, 'rc BAD');
});

test('billing recovery and credit spend / no-expiry updates clear stale cached status fields', async t => {
  const sb = makeSandbox(t);
  let liveAccounts = [
    {
      account_id: 'acc_rec',
      label: 'cx-rec',
      provider: 'codex',
      plan: 'plus',
      is_owner: true,
      owner_login: 'serhan',
      state: 'cooling',
      weekly_used_percent: 100,
      billing: { payment_status: 'payment_failed', detail: 'Card expired' },
      reset_credits: {
        available_count: 1,
        credits: [{ id: 'rc_exp', status: 'available', expires_at: isoAfter(30 * 60_000) }],
      },
    },
  ];
  const server = http.createServer((req, res) => {
    const url = new URL(req.url, 'http://127.0.0.1');
    if (req.method === 'GET' && url.pathname === '/v1/accounts') {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify({ accounts: liveAccounts, pending_invites: [] }));
      return;
    }
    res.writeHead(404);
    res.end();
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const { port } = server.address();
  t.after(() => new Promise(resolve => server.close(resolve)));

  const env = { ...sb.env, PDD_ACCOUNTS_URL: `http://127.0.0.1:${port}`, PDD_TOKEN: 'pdd_test_cache_clear' };
  writeCloudAccountsState({
    enrolled: true,
    providers: ['codex'],
    active: {
      codex: {
        account_id: 'acc_rec',
        label: 'cx-rec',
        provider: 'codex',
        state: 'cooling',
        expires_at: isoAfter(5 * 24 * 3_600_000),
      },
    },
  }, { env });

  // 1. Seed cache with payment_failed + detail + 30m expiring credit
  const seedJson = makeSink(false);
  assert.equal(await runPdd(['accounts', 'status', '--json'], {
    cwd: sb.root, env, stdout: seedJson, stderr: makeSink(false),
    pathDiagnostic: () => [], accountsPorts: { uid: 703, now: () => BASE_MS },
  }), 0);
  const seeded = JSON.parse(seedJson.text);
  assert.equal(seeded.active.codex.billing_status, 'payment_failed');
  assert.equal(seeded.active.codex.billing_issue_message, 'Card expired');
  assert.equal(seeded.active.codex.reset_credits_available, 1);
  assert.equal(seeded.active.codex.next_reset_credit_expires_at, isoAfter(30 * 60_000));

  // 2. Billing recovers to active AND credit is spent (0 left) -> stale detail & expiry MUST clear
  liveAccounts = [
    {
      account_id: 'acc_rec',
      label: 'cx-rec',
      provider: 'codex',
      plan: 'plus',
      is_owner: true,
      owner_login: 'serhan',
      state: 'ready',
      weekly_used_percent: 0,
      billing_status: 'active',
      reset_credits: { available_count: 0, credits: [] },
    },
  ];
  const recJson = makeSink(false);
  assert.equal(await runPdd(['accounts', 'status', '--json'], {
    cwd: sb.root, env, stdout: recJson, stderr: makeSink(false),
    pathDiagnostic: () => [], accountsPorts: { uid: 703, now: () => BASE_MS },
  }), 0);
  const recovered = JSON.parse(recJson.text);
  assert.equal(recovered.active.codex.billing_status, 'active');
  assert.equal(recovered.active.codex.billing_issue_message, undefined);
  assert.equal(recovered.active.codex.reset_credits_available, 0);
  assert.equal(recovered.active.codex.next_reset_credit_expires_at, undefined);

  // Offline status must not show stale Card expired or stale expiry alert
  const offlineZero = makeSink(false);
  assert.equal(await runPdd(['accounts', 'status'], {
    cwd: sb.root, env: { ...env, PDD_ACCOUNTS_URL: 'http://127.0.0.1:1' },
    stdout: offlineZero, stderr: makeSink(false),
    pathDiagnostic: () => [], accountsPorts: { uid: 703, now: () => BASE_MS },
  }), 0);
  assert.doesNotMatch(offlineZero.text, /Card expired/);
  assert.doesNotMatch(offlineZero.text, /Expiry Alerts/);

  // 3. Re-seed expiring credit, then transition to 1 no-expiry credit -> stale expiry MUST clear
  liveAccounts[0].reset_credits = {
    available_count: 1,
    credits: [{ id: 'rc_exp2', status: 'available', expires_at: isoAfter(20 * 60_000) }],
  };
  assert.equal(await runPdd(['accounts', 'status', '--json'], {
    cwd: sb.root, env, stdout: makeSink(false), stderr: makeSink(false),
    pathDiagnostic: () => [], accountsPorts: { uid: 703, now: () => BASE_MS },
  }), 0);
  liveAccounts[0].reset_credits = {
    available_count: 1,
    credits: [{ id: 'rc_noexp', status: 'available', expires_at: null }],
  };
  const noExpJson = makeSink(false);
  assert.equal(await runPdd(['accounts', 'status', '--json'], {
    cwd: sb.root, env, stdout: noExpJson, stderr: makeSink(false),
    pathDiagnostic: () => [], accountsPorts: { uid: 703, now: () => BASE_MS },
  }), 0);
  const noExp = JSON.parse(noExpJson.text);
  assert.equal(noExp.active.codex.reset_credits_available, 1);
  assert.equal(noExp.active.codex.next_reset_credit_expires_at, undefined);

  // 4. Healthy billing clears stray detail, and deactivated classifies as canceled
  const healthyWithDetail = extractAccountBillingStatus({ billing_status: 'active', billing_issue_message: 'old note' });
  assert.equal(healthyWithDetail.status, 'active');
  assert.equal(healthyWithDetail.has_issue, false);
  assert.equal(healthyWithDetail.detail, null);
  const deactivated = extractAccountBillingStatus({ billing_status: 'deactivated' });
  assert.equal(deactivated.status, 'canceled');
  assert.equal(deactivated.has_issue, true);
});
