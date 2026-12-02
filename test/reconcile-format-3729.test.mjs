import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { chmodSync, mkdirSync, writeFileSync } from 'node:fs';
import { delimiter, join } from 'node:path';
import { Writable } from 'node:stream';
import { runPdd } from '../src/pdd-cli.mjs';
import { formatCheckReconciliation } from '../src/core/reconcile-format.mjs';
import { TOKEN, fakeRuntime, harbor } from './helpers/runtime-fake.mjs';

const VALID_REQUEST_ID = '11111111-1111-4111-8111-111111111111';

function captureStream() {
  const chunks = [];
  const stream = new Writable({
    write(chunk, _enc, cb) {
      chunks.push(String(chunk));
      cb();
    },
  });
  Object.defineProperty(stream, 'text', { get: () => chunks.join('') });
  return stream;
}

function fakeGhBin(dir) {
  const binDir = join(dir, 'fake-bin');
  mkdirSync(binDir, { recursive: true });
  const ghPath = join(binDir, 'gh');
  writeFileSync(
    ghPath,
    `#!/bin/sh\nif [ "$1" = "auth" ]; then printf '%s\\n' ${JSON.stringify(TOKEN)}; exit 0; fi\nprintf 'octo 4242\\n'\n`,
    'utf8',
  );
  chmodSync(ghPath, 0o755);
  return `${binDir}${delimiter}${process.env.PATH || ''}`;
}

function baseRecord(provenance) {
  return {
    request_id: VALID_REQUEST_ID,
    http_status: 200,
    disposition: { state: 'passed', verdict: 'passed' },
    dispatch: { status: 'dispatched', proven: true },
    accounting: {
      status: 'complete',
      accounting_complete: true,
      calls: 2,
      known_calls: 2,
      unknown_calls: 0,
      cap: 40,
    },
    retry: { blocked: false },
    evidence: { proof_basis: ['receipt_store'], contradictions: [] },
    provenance,
  };
}

test('#3729: formatCheckReconciliation labels source snapshot commit as snapshot= instead of server= and prefers snapshot_commit', () => {
  // 1. Legacy server_commit payload renders snapshot=<12>, never server=<12>.
  const fromLegacy = formatCheckReconciliation(
    baseRecord({
      source_sha256: 'a'.repeat(64),
      engine_sha: 'b'.repeat(40),
      server_commit: 'c'.repeat(40),
      sources_consulted: ['receipt_store'],
    }),
  );
  assert.match(fromLegacy, /Provenance: source=aaaaaaaaaaaa, engine=bbbbbbbbbbbb, snapshot=cccccccccccc, sources=receipt_store/);
  assert.doesNotMatch(fromLegacy, /\bserver=/);

  // 2. Canonical snapshot_commit payload renders snapshot=<12>.
  const fromCanonical = formatCheckReconciliation(
    baseRecord({
      source_sha256: '1'.repeat(64),
      engine_sha: '2'.repeat(40),
      snapshot_commit: '3'.repeat(40),
    }),
  );
  assert.match(fromCanonical, /Provenance: source=111111111111, engine=222222222222, snapshot=333333333333/);
  assert.doesNotMatch(fromCanonical, /\bserver=/);

  // 3. When both are present, snapshot_commit takes precedence and only one snapshot= field is rendered.
  const fromBoth = formatCheckReconciliation(
    baseRecord({
      engine_sha: 'd'.repeat(40),
      snapshot_commit: 'e'.repeat(40),
      server_commit: 'f'.repeat(40),
    }),
  );
  assert.match(fromBoth, /Provenance: engine=dddddddddddd, snapshot=eeeeeeeeeeee$/m);
  assert.equal((fromBoth.match(/\bsnapshot=/g) || []).length, 1);
  assert.doesNotMatch(fromBoth, /\bserver=/);

  // 4. Blank/control-only snapshot_commit falls back to server_commit and sanitizes control chars.
  const sanitized = formatCheckReconciliation(
    baseRecord({
      snapshot_commit: ' \n\t ',
      server_commit: `\u001b1234567890ab\rcdef`,
    }),
  );
  assert.match(sanitized, /Provenance: snapshot=1234567890ab$/m);
  assert.doesNotMatch(sanitized, /[\u0000-\u0009\u000b-\u001f\u007f]/);

  // 5. Neither field present omits snapshot=.
  const neither = formatCheckReconciliation(
    baseRecord({
      source_sha256: '9'.repeat(64),
      engine_sha: '8'.repeat(40),
    }),
  );
  assert.match(neither, /Provenance: source=999999999999, engine=888888888888$/m);
  assert.doesNotMatch(neither, /\bsnapshot=/);
  assert.doesNotMatch(neither, /\bserver=/);
});

test('#3729: pdd test --reconcile CLI renders snapshot=<12> instead of server=<12> on loopback runtime', async t => {
  const setup = harbor(t);
  const fake = await fakeRuntime(t, entry => {
    if (entry.method === 'GET' && entry.url === `/v1/runs/${VALID_REQUEST_ID}/reconciliation`) {
      return {
        status: 200,
        json: {
          schema_version: 'pdd-runtime.check-reconciliation.v1',
          read_only: true,
          request_id: VALID_REQUEST_ID,
          job_id: VALID_REQUEST_ID,
          command: 'check',
          disposition: {
            state: 'refused',
            verdict: 'refused',
            terminal: true,
            refusal_code: 'capacity-full',
            created_at: '2026-11-21T00:00:00Z',
            finished_at: '2026-11-21T00:00:01Z',
            expired: false,
            purged: false,
          },
          dispatch: { status: 'not_started', proven: true },
          accounting: {
            status: 'complete_zero',
            accounting_complete: true,
            calls: 0,
            known_calls: 0,
            unknown_calls: 0,
            cap: 40,
          },
          retry: { blocked: false, safe_next_action: 'Safe to submit a replacement check with a new request ID.' },
          evidence: {
            proof_basis: ['server_receipt_not_dispatched'],
            contradictions: [],
            ledger_row_present: false,
            report_status: 'missing',
            report_dispatch: 'not_started',
            report_accounting_complete: true,
            prepared_receipt_status: 'valid',
            provision_phase: 'never_provisioned',
            accounting_custody: 'protected',
            call_records_count: 0,
            call_ledger_status: 'absent',
            call_ledger_started: false,
            call_ledger_counts: null,
          },
          provenance: {
            source_sha256: 'a'.repeat(64),
            engine_sha: 'b'.repeat(40),
            server_commit: 'c'.repeat(40),
            sources_consulted: ['receipt_store'],
          },
        },
      };
    }
    return undefined;
  });

  const stdout = captureStream();
  const stderr = captureStream();
  const code = await runPdd(['test', '--reconcile', VALID_REQUEST_ID], {
    cwd: setup.repo,
    env: {
      ...process.env,
      HOME: setup.home,
      PDD_RUNTIME_URL: fake.origin,
      PDD_STATE_DIR: setup.state,
      PATH: fakeGhBin(setup.sandbox),
    },
    stdout,
    stderr,
  });

  assert.equal(code, 0, stderr.text);
  assert.match(stdout.text, /Provenance:[^\n]*engine=bbbbbbbbbbbb[^\n]*snapshot=cccccccccccc/);
  assert.doesNotMatch(stdout.text, /Provenance:[^\n]*\bserver=/);
});
