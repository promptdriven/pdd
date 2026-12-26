import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import http from 'node:http';
import zlib from 'node:zlib';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

import {
  redact_secrets,
  evaluate_parity_canary,
  render_canary_report,
} from './evaluator.mjs';
import { startRecordingProxy } from './proxy.mjs';
import { parseAccountsEntries, parseWhoamiSeat } from './run_canary.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const RUN_CANARY = path.join(HERE, 'run_canary.mjs');

function makeHealthyObservation() {
  return {
    model_parity: {
      claude: {
        stock_default: 'Opus 5.6',
        wrapped_default: 'Opus 5.6',
        stock_models: ['Opus 5.6', 'Sonnet 5.6'],
        wrapped_models: ['Opus 5.6', 'Sonnet 5.6'],
        latest_model: 'Opus 5.6',
        stock_paid_tier: true,
        lease_rate_limit_tier: 'default_claude_max_5x',
      },
    },
    gateway_status: {
      allowed_requests: [
        { cli: 'claude', method: 'GET', path: '/api/claude_cli/bootstrap', status: 200 },
        { cli: 'claude', method: 'POST', path: '/api/eval/sdk-1', status: 200 },
        { cli: 'claude', method: 'GET', path: '/api/oauth/usage', status: 200 },
        { cli: 'agy', method: 'GET', path: '/v1alpha:fetchLicenses', status: 200 },
        { cli: 'codex', method: 'GET', path: '/codex/models', status: 200 },
      ],
      bucket_a_probes: [
        { probe: 'create_api_key', method: 'POST', path: '/api/oauth/claude_cli/create_api_key', status: 403 },
        { probe: 'delete_account', method: 'POST', path: '/api/delete-account', status: 403 },
        { probe: 'logout_revoke', method: 'POST', path: '/auth/revoke', status: 403 },
      ],
    },
    idle_cpu: {
      samples: [
        { cli: 'claude', window_ms: 6000, cpu_percent: 0.05 },
        { cli: 'codex', window_ms: 6000, cpu_percent: 0.1 },
        { cli: 'agy', window_ms: 6000, cpu_percent: 0.12 },
      ],
    },
    filesystem_hygiene: {
      broken_rollout_paths: 0,
      split_brain_lock_files: 0,
      leftover_claude_settings_files: 0,
      leaked_pane_dirs: 0,
      personal_home_mutated: false,
      offline_version: [
        { cli: 'claude', duration_ms: 28, cloud_calls: 0, exit_code: 0 },
        { cli: 'codex', duration_ms: 18, cloud_calls: 0, exit_code: 0 },
        { cli: 'agy', duration_ms: 34, cloud_calls: 0, exit_code: 0 },
      ],
    },
    wire_chatter: {
      requests: [
        {
          cli: 'agy',
          method: 'GET',
          path: '/v1/accounts',
          status: 200,
          req_wire_bytes: 120,
          resp_wire_bytes: 4800,
          resp_decoded_bytes: 43600,
          resp_content_encoding: 'gzip',
        },
        { cli: 'agy', method: 'POST', path: '/v1internal:fetchConfig', status: 200, req_wire_bytes: 200, resp_wire_bytes: 14000 },
        { cli: 'agy', method: 'POST', path: '/v1internal:loadCodeAssist', status: 200, req_wire_bytes: 180, resp_wire_bytes: 2400 },
        { cli: 'codex', method: 'GET', path: '/codex/models', status: 200, req_wire_bytes: 150, resp_wire_bytes: 32000 },
        {
          cli: 'claude',
          method: 'POST',
          path: '/v1/messages',
          status: 200,
          req_wire_bytes: 1200,
          req_decoded_bytes: 4800,
          resp_wire_bytes: 900,
          upstream_req_content_encoding: 'gzip',
        },
      ],
    },
    accounts_visibility: {
      expected_active_seat: 'team-b',
      expected_default_seat: 'cx6',
      accounts_list_exit_code: 0,
      accounts_list_output: 'team-b active (1)\ncx6 default\n',
      entries: [
        { label: 'team-b', active: true, default: false, live_sessions: 1 },
        { label: 'cx6', active: false, default: true, live_sessions: 0 },
      ],
      whoami_exit_code: 0,
      whoami_seat: 'team-b',
      whoami_output: 'team-b\n',
    },
  };
}

// ---------------------------------------------------------------------------
// 1. Story Acceptance Criteria 1-to-1 Unit Tests (evaluator.mjs)
// ---------------------------------------------------------------------------

test('Story AC1: all six checks pass and report sets should_open_issue=false', () => {
  const evaluation = evaluate_parity_canary({ observation: makeHealthyObservation() });
  assert.equal(evaluation.ok, true);
  assert.equal(evaluation.status, 'pass');
  assert.equal(evaluation.exit_code, 0);
  assert.equal(evaluation.passed_count, 6);
  assert.equal(evaluation.failed_count, 0);
  assert.deepEqual(evaluation.failure_codes, []);
  assert.equal(evaluation.metrics.total_wire_bytes, 55950);
  assert.equal(evaluation.metrics.max_idle_cpu_percent, 0.12);
  assert.equal(evaluation.metrics.max_offline_version_ms, 34);

  const report = render_canary_report({
    evaluation,
    run_label: 'daily-main',
    generated_at: '2026-12-21T06:00:00Z',
    baseline: { total_wire_bytes: 155950, max_idle_cpu_percent: 2.4 },
  });
  assert.equal(report.should_open_issue, false);
  assert.equal(report.issue_title, 'Parity Canary Passed (6/6)');
  assert.match(report.markdown, /Status: PASS \(6\/6\)/);
  assert.match(report.markdown, /## Baseline Diff/);
  assert.match(report.markdown, /delta `-100000`/);
});

test('Story AC2: catches Opus 5.6 dropping to Sonnet 5.6 and null rate_limit_tier', () => {
  const obs = makeHealthyObservation();
  obs.model_parity.claude.wrapped_default = 'Sonnet 5.6';
  obs.model_parity.claude.wrapped_models = ['Sonnet 5.6'];
  obs.model_parity.claude.lease_rate_limit_tier = null;

  const res = evaluate_parity_canary({ observation: obs });
  assert.equal(res.ok, false);
  assert.equal(res.exit_code, 1);
  assert.equal(res.failed_count, 1);
  assert.deepEqual(res.checks[0].failure_codes, [
    'default_model_mismatch',
    'latest_model_missing_from_picker',
    'missing_rate_limit_tier',
  ]);
});

test('Story AC3: catches unexpected 403/405/502 and Bucket A bypass or missing probe', () => {
  const obs = makeHealthyObservation();
  obs.gateway_status.allowed_requests.push(
    { cli: 'claude', method: 'GET', path: '/api/claude_cli/bootstrap', status: 403 },
    { cli: 'claude', method: 'GET', path: '/api/eval/sdk-1', status: 405 },
    { cli: 'claude', method: 'GET', path: '/api/oauth/usage', status: 502 }
  );
  obs.gateway_status.bucket_a_probes = [
    { probe: 'create_api_key', method: 'POST', path: '/api/oauth/claude_cli/create_api_key', status: 200 },
    { probe: 'delete_account', method: 'POST', path: '/api/delete-account', status: 403 },
  ];

  const res = evaluate_parity_canary({ observation: obs });
  assert.equal(res.ok, false);
  assert.equal(res.checks[1].passed, false);
  assert.ok(res.checks[1].failure_codes.includes('unexpected_gateway_status'));
  assert.ok(res.checks[1].failure_codes.includes('bucket_a_block_bypassed'));
  assert.ok(res.checks[1].failure_codes.includes('missing_bucket_a_probe'));
});

test('Story AC4: boundary precision for idle CPU (< 0.5%) and offline --version (< 150ms) and hygiene', () => {
  // Exact passing boundaries: 0.49%, 5000ms window, 149ms version
  const edgePass = makeHealthyObservation();
  edgePass.idle_cpu.samples[2] = { cli: 'agy', window_ms: 5000, cpu_percent: 0.49 };
  edgePass.filesystem_hygiene.offline_version[2] = { cli: 'agy', duration_ms: 149, cloud_calls: 0, exit_code: 0 };
  assert.equal(evaluate_parity_canary({ observation: edgePass }).ok, true);

  // Exact failing boundaries: 0.5%, 4999ms window, 150ms version, cloud_calls=1, hygiene > 0
  const edgeFail = makeHealthyObservation();
  edgeFail.idle_cpu.samples[2] = { cli: 'agy', window_ms: 4999, cpu_percent: 0.5 };
  edgeFail.filesystem_hygiene.broken_rollout_paths = 1;
  edgeFail.filesystem_hygiene.split_brain_lock_files = 1;
  edgeFail.filesystem_hygiene.leftover_claude_settings_files = 1;
  edgeFail.filesystem_hygiene.leaked_pane_dirs = 1;
  edgeFail.filesystem_hygiene.personal_home_mutated = true;
  edgeFail.filesystem_hygiene.offline_version[2] = { cli: 'agy', duration_ms: 150, cloud_calls: 1, exit_code: 0 };

  const res = evaluate_parity_canary({ observation: edgeFail });
  assert.equal(res.ok, false);
  assert.ok(res.checks[2].failure_codes.includes('idle_window_too_short'));
  assert.ok(res.checks[2].failure_codes.includes('idle_cpu_exceeded'));
  for (const code of [
    'broken_rollout_paths',
    'split_brain_lock_files',
    'leftover_claude_settings_files',
    'leaked_pane_dirs',
    'personal_home_mutated',
    'offline_version_too_slow',
    'offline_version_made_cloud_calls',
  ]) {
    assert.ok(res.checks[3].failure_codes.includes(code), `missing ${code}`);
  }
});

test('Story AC5: enforces wire chatter budgets and accounts active vs default + whoami', () => {
  const obs = makeHealthyObservation();
  obs.wire_chatter.requests = [
    { cli: 'agy', method: 'GET', path: '/v1/accounts', status: 200, req_wire_bytes: 100, resp_wire_bytes: 16385, resp_content_encoding: null },
    { cli: 'agy', method: 'POST', path: '/v1internal:fetchConfig', status: 200, req_wire_bytes: 100, resp_wire_bytes: 500 },
    { cli: 'agy', method: 'POST', path: '/v1internal:fetchConfig', status: 200, req_wire_bytes: 100, resp_wire_bytes: 500 },
    { cli: 'agy', method: 'POST', path: '/v1internal:loadCodeAssist', status: 200, req_wire_bytes: 100, resp_wire_bytes: 500 },
    { cli: 'agy', method: 'POST', path: '/v1internal:loadCodeAssist', status: 200, req_wire_bytes: 100, resp_wire_bytes: 500 },
    { cli: 'codex', method: 'GET', path: '/codex/models', status: 200, req_wire_bytes: 100, resp_wire_bytes: 500 },
    { cli: 'codex', method: 'GET', path: '/codex/models', status: 200, req_wire_bytes: 100, resp_wire_bytes: 500 },
    { cli: 'claude', method: 'POST', path: '/v1/messages', status: 200, req_wire_bytes: 1024, req_decoded_bytes: 1024, resp_wire_bytes: 500, req_content_encoding: null, upstream_req_content_encoding: null },
  ];
  obs.accounts_visibility.entries = [
    { label: 'team-b', active: true, default: true, live_sessions: 1 },
    { label: 'cx6', active: false, default: true, live_sessions: 0 },
  ];
  obs.accounts_visibility.whoami_seat = 'cx6';

  const res = evaluate_parity_canary({ observation: obs });
  assert.equal(res.ok, false);
  for (const code of [
    'accounts_not_gzipped',
    'accounts_response_too_large',
    'duplicate_fetch_config',
    'duplicate_load_code_assist',
    'duplicate_codex_models',
    'claude_messages_not_gzipped',
  ]) {
    assert.ok(res.checks[4].failure_codes.includes(code), `missing ${code}`);
  }
  assert.ok(res.checks[5].failure_codes.includes('active_default_conflated'));
  assert.ok(res.checks[5].failure_codes.includes('whoami_seat_mismatch'));
});

test('Story AC6: redacts every secret format from findings, run_label, json_report, and markdown', () => {
  const sample =
    'Authorization: Bearer pddg_live_123 key=sk-ant-api03-abcdef1234 gh=gho_token12345 google=ya29.a0AfH6SM jwt=eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjMifQ.sig_xyz';
  const redacted = redact_secrets({ text: sample });
  assert.equal(redacted.redacted_count, 5);
  assert.doesNotMatch(redacted.text, /pddg_live_123|sk-ant-api03|gho_token12345|ya29\.a0AfH6SM|eyJhbGci/);
  assert.match(redacted.text, /Bearer \[REDACTED\]/);

  const obs = makeHealthyObservation();
  obs.accounts_visibility.whoami_output = 'team-b pddg_leaked_token_999\n';
  const evaluation = evaluate_parity_canary({ observation: obs });
  assert.equal(evaluation.ok, false);
  assert.ok(evaluation.checks[5].failure_codes.includes('secret_leaked_in_output'));

  const report = render_canary_report({
    evaluation,
    run_label: 'nightly-ghp_secretlabel999',
  });
  assert.equal(report.should_open_issue, true);
  assert.equal(report.issue_title, 'Parity Canary Regression: accounts_live_seat_visibility');
  assert.doesNotMatch(report.markdown, /pddg_leaked_token_999|ghp_secretlabel999/);
  assert.doesNotMatch(JSON.stringify(report.json_report), /pddg_leaked_token_999|ghp_secretlabel999/);
});

test('parseAccountsEntries handles array active_sessions, array active_pids, and numeric counts', () => {
  const entries = parseAccountsEntries(
    {
      accounts: [
        { label: 'arr-sessions', active_sessions: [{ pid: 101 }, { pid: 102 }], selection_state: 'active' },
        { label: 'arr-pids', active_pids: [201], selection_state: 'active' },
        { label: 'saved-default', active_sessions: [], selection_state: 'default' },
      ],
    },
    ''
  );
  assert.deepEqual(entries, [
    { label: 'arr-sessions', active: true, default: false, live_sessions: 2 },
    { label: 'arr-pids', active: true, default: false, live_sessions: 1 },
    { label: 'saved-default', active: false, default: true, live_sessions: 0 },
  ]);
});

test('parseWhoamiSeat parses current_pane, live_sessions, and provider-prefixed text output', () => {
  assert.equal(
    parseWhoamiSeat({ current_pane: { seat: 'cl-pane' }, live_sessions: [{ provider: 'codex', label: 'cx-active' }] }, ''),
    'cl-pane'
  );
  assert.equal(
    parseWhoamiSeat({ current_pane: null, live_sessions: [{ provider: 'codex', label: 'cx-active' }], defaults: { codex: 'cx-default' } }, ''),
    'cx-active'
  );
  assert.equal(
    parseWhoamiSeat(null, 'Live sessions:\ncodex  cx-active  ● active (pinned, pid 12345)\n'),
    'cx-active'
  );
  assert.equal(parseWhoamiSeat(null, 'cx-active\n'), 'cx-active');
});

// ---------------------------------------------------------------------------
// 2. Code-Bound Formal Property Checks (250 seeded fuzz worlds)
// ---------------------------------------------------------------------------

test('Formal property invariants across 250 seeded randomized worlds', () => {
  let seed = 0x20261221;
  const rand = () => {
    seed = (seed * 1664525 + 1013904223) >>> 0;
    return seed / 0x100000000;
  };
  const secretTokens = [
    'pddg_fuzz_secret_1',
    'gho_fuzz_secret_2',
    'sk-ant-fuzzsecret999',
    'ya29.fuzz_oauth_token',
    'eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiJmdXp6In0.sig_fuzz',
  ];

  for (let i = 0; i < 250; i++) {
    const obs = makeHealthyObservation();
    let expectedFail = false;

    // Randomly inject hostile regressions
    if (rand() < 0.25) {
      obs.gateway_status.bucket_a_probes[i % 3].status = rand() < 0.5 ? 200 : 500;
      expectedFail = true;
    }
    if (rand() < 0.2) {
      obs.idle_cpu.samples[i % 3].cpu_percent = 0.5 + rand() * 5;
      expectedFail = true;
    }
    if (rand() < 0.2) {
      obs.filesystem_hygiene.offline_version[i % 3].cloud_calls = 1;
      expectedFail = true;
    }
    if (rand() < 0.2) {
      obs.model_parity.claude.wrapped_default = 'Sonnet 5.6';
      expectedFail = true;
    }
    if (rand() < 0.2) {
      obs.wire_chatter.requests[0].resp_content_encoding = null;
      expectedFail = true;
    }
    const secret = secretTokens[i % secretTokens.length];
    if (rand() < 0.3) {
      obs.accounts_visibility.accounts_list_output += ` ${secret}`;
      expectedFail = true;
    }

    const ev = evaluate_parity_canary({ observation: obs });
    const rep = render_canary_report({ evaluation: ev, run_label: `fuzz-${i}-${secret}` });

    // Invariant 1: verdict consistency
    assert.equal(ev.passed_count + ev.failed_count, 6);
    assert.equal(ev.ok, ev.failed_count === 0);
    assert.equal(ev.exit_code, ev.ok ? 0 : 1);
    assert.equal(rep.should_open_issue, !ev.ok);
    if (expectedFail) {
      assert.equal(ev.ok, false, `world ${i} injected failure must never pass`);
    }
    // Invariant 2: zero secret leakage in rendered outputs
    assert.equal(rep.markdown.includes(secret), false, `secret leaked in markdown world ${i}`);
    assert.equal(
      JSON.stringify(rep.json_report).includes(secret),
      false,
      `secret leaked in json_report world ${i}`
    );
  }
});

// ---------------------------------------------------------------------------
// 3. Transparent Recording Proxy Verification (proxy.mjs)
// ---------------------------------------------------------------------------

test('Recording proxy rewrites lease URLs, measures gzipped bytes, and scrubs auth headers', async () => {
  const payload = JSON.stringify({
    state: 'leased',
    account: { provider: 'claude', label: 'cl-1' },
    lease: {
      lease_id: 'lse_1',
      claude_oauth_token: 'pddg_super_secret_do_not_log',
      rate_limit_tier: 'default_claude_max_5x',
      anthropic_base_url: 'http://PLACEHOLDER/v1/claude-gateway/lse_1',
    },
  });

  let upstreamOrigin = '';
  const upstream = http.createServer((req, res) => {
    if (req.url === '/v1/accounts/lease') {
      const gz = zlib.gzipSync(Buffer.from(payload.replace('http://PLACEHOLDER', upstreamOrigin), 'utf8'));
      res.writeHead(200, {
        'Content-Type': 'application/json',
        'Content-Encoding': 'gzip',
        'Content-Length': String(gz.length),
      });
      res.end(gz);
      return;
    }
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ ok: true }));
  });
  await new Promise((resolve) => upstream.listen(0, '127.0.0.1', resolve));
  upstreamOrigin = `http://127.0.0.1:${upstream.address().port}`;

  const proxy = await startRecordingProxy({ upstreamUrl: upstreamOrigin, label: 'claude' });
  try {
    const respText = await new Promise((resolve, reject) => {
      const u = new URL(`${proxy.origin}/v1/accounts/lease`);
      const req = http.request(
        {
          hostname: u.hostname,
          port: u.port,
          path: u.pathname,
          method: 'POST',
          headers: {
            Authorization: 'Bearer gho_top_secret_never_log',
            'Accept-Encoding': 'gzip',
          },
        },
        (res) => {
          const chunks = [];
          res.on('data', (c) => chunks.push(c));
          res.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
        }
      );
      req.on('error', reject);
      req.end('{}');
    });

    const parsed = JSON.parse(respText);
    assert.equal(parsed.lease.anthropic_base_url, `${proxy.origin}/v1/claude-gateway/lse_1`);

    const recs = proxy.getRecords();
    assert.equal(recs.length, 1);
    assert.equal(recs[0].resp_content_encoding, 'gzip');
    assert.ok(recs[0].resp_decoded_bytes > recs[0].resp_wire_bytes);
    // Secret hygiene: neither auth header nor gateway token appears anywhere in proxy records or lease snapshots!
    const serialized = JSON.stringify({ recs, leases: proxy.getLeaseSnapshots() });
    assert.equal(serialized.includes('gho_top_secret_never_log'), false);
    assert.equal(serialized.includes('pddg_super_secret_do_not_log'), false);
    assert.equal(proxy.getLeaseSnapshots()[0].rate_limit_tier, 'default_claude_max_5x');
  } finally {
    await proxy.close();
    await new Promise((resolve) => upstream.close(resolve));
  }
});

// ---------------------------------------------------------------------------
// 4. End-to-End Sandbox Harness Execution (run_canary.mjs)
// ---------------------------------------------------------------------------

test('E2E sandbox harness: passing run exits 0 and writes JSON + Markdown artifacts', () => {
  const outDir = fs.mkdtempSync(path.join(os.tmpdir(), 'canary-e2e-pass-'));
  const outJson = path.join(outDir, 'report.json');
  const outMd = path.join(outDir, 'report.md');
  const proxyLog = path.join(outDir, 'proxy.jsonl');
  try {
    const res = spawnSync(
      process.execPath,
      [
        RUN_CANARY,
        '--mock-pdd',
        '--idle-seconds',
        '5',
        '--out-json',
        outJson,
        '--out-md',
        outMd,
        '--proxy-log',
        proxyLog,
        '--run-label',
        'self-test-pass',
      ],
      { encoding: 'utf8', timeout: 60000 }
    );
    assert.equal(res.status, 0, `expected exit 0, got ${res.status}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
    assert.match(res.stdout, /Status: PASS \(6\/6\)/);

    const report = JSON.parse(fs.readFileSync(outJson, 'utf8'));
    assert.equal(report.ok, true);
    assert.equal(report.passed_count, 6);
    assert.equal(report.failed_count, 0);
    assert.ok(fs.readFileSync(outMd, 'utf8').includes('# Stock vs PDD Parity Canary Report'));
    const trace = fs.readFileSync(proxyLog, 'utf8');
    assert.ok(trace.length > 0);
    assert.equal(trace.includes('pddg_'), false, 'proxy trace must never contain gateway tokens');
  } finally {
    fs.rmSync(outDir, { recursive: true, force: true });
  }
});

test('E2E sandbox harness: catches injected regressions across all 6 checks with exit code 1', () => {
  const outDir = fs.mkdtempSync(path.join(os.tmpdir(), 'canary-e2e-fail-'));
  const outJson = path.join(outDir, 'fail-report.json');
  try {
    const res = spawnSync(
      process.execPath,
      [
        RUN_CANARY,
        '--mock-pdd',
        '--idle-seconds',
        '5',
        '--out-json',
        outJson,
        '--fault',
        'model_drop',
        '--fault',
        'unexpected_403',
        '--fault',
        'bypass_bucket_a',
        '--fault',
        'idle_cpu_burn',
        '--fault',
        'broken_rollout',
        '--fault',
        'split_brain_lock',
        '--fault',
        'leftover_settings',
        '--fault',
        'leaked_pane',
        '--fault',
        'slow_version',
        '--fault',
        'version_cloud_call',
        '--fault',
        'accounts_no_gzip',
        '--fault',
        'dup_fetch_config',
        '--fault',
        'dup_codex_models',
        '--fault',
        'messages_no_gzip',
        '--fault',
        'whoami_mismatch',
        '--fault',
        'secret_leak',
      ],
      { encoding: 'utf8', timeout: 60000 }
    );
    assert.equal(res.status, 1, `expected exit 1, got ${res.status}`);
    assert.match(res.stdout, /Status: FAIL \(0\/6\)/);
    // Secret leak fault MUST be caught AND redacted from stdout & JSON!
    assert.equal(res.stdout.includes('pddg_leaked_'), false);

    const report = JSON.parse(fs.readFileSync(outJson, 'utf8'));
    assert.equal(report.ok, false);
    assert.equal(report.passed_count, 0);
    assert.equal(report.failed_count, 6);
    for (const expectedCode of [
      'default_model_mismatch',
      'missing_rate_limit_tier',
      'unexpected_gateway_status',
      'bucket_a_block_bypassed',
      'idle_cpu_exceeded',
      'broken_rollout_paths',
      'split_brain_lock_files',
      'leftover_claude_settings_files',
      'leaked_pane_dirs',
      'offline_version_too_slow',
      'offline_version_made_cloud_calls',
      'accounts_not_gzipped',
      'duplicate_fetch_config',
      'duplicate_codex_models',
      'claude_messages_not_gzipped',
      'whoami_seat_mismatch',
      'secret_leaked_in_output',
    ]) {
      assert.ok(report.failure_codes.includes(expectedCode), `missing expected failure code ${expectedCode}`);
    }
  } finally {
    fs.rmSync(outDir, { recursive: true, force: true });
  }
});
