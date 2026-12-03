import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  METRICS_SCHEMA,
  MetricsInputError,
  bucketDayForMs,
  calculateMetricsReport,
  classifyLedgerRun,
  formatMetricsMarkdown,
  formatMetricsText,
  isAutopilotPr,
  localWallToUtcMs,
  parseDayStart,
  resolveTimeWindow,
  validateTimezone,
} from '../src/cli/metrics-model.mjs';
import { runMetricsCommand } from '../src/cli/metrics-command.mjs';
import { appendLedgerEntry } from '../src/autopilot/cli-and-ledger.mjs';
import { validateWorkflowConfig } from '../src/autopilot/workflow-loader.mjs';
import { runPdd } from '../src/pdd-cli.mjs';

function makeTemp(t, prefix = 'pdd-metrics-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

const sink = () => ({ text: '', write(chunk) { this.text += chunk; return true; } });

test('validateTimezone and parseDayStart reject invalid inputs with exitCode 2', () => {
  assert.equal(validateTimezone('America/Los_Angeles'), 'America/Los_Angeles');
  assert.equal(validateTimezone('UTC'), 'UTC');
  assert.equal(validateTimezone('Asia/Kolkata'), 'Asia/Kolkata');
  for (const bad of ['', '   ', 'Mars/Olympus', 'America/Los_Angeles\n', null]) {
    assert.throws(() => validateTimezone(bad), err => err instanceof MetricsInputError && err.exitCode === 2);
  }
  assert.deepEqual(parseDayStart('09:00'), { hour: 9, minute: 0, text: '09:00' });
  assert.deepEqual(parseDayStart('00:00'), { hour: 0, minute: 0, text: '00:00' });
  assert.deepEqual(parseDayStart('23:59'), { hour: 23, minute: 59, text: '23:59' });
  for (const bad of ['', '9:00', '24:00', '09:60', '-01:00', 'noon', null]) {
    assert.throws(() => parseDayStart(bad), err => err instanceof MetricsInputError && err.exitCode === 2);
  }
});

test('SF 09:00 day-start rollover and DST transitions (spring-forward 23h, fall-back 25h, gap & overlap)', () => {
  // 2026-11-29 08:59 PT (16:59Z) belongs to Sat 2026-11-28; 09:00 PT (17:00Z) rolls over to Sun 2026-11-29.
  assert.equal(bucketDayForMs(Date.parse('2026-11-29T16:59:59Z'), 'America/Los_Angeles', '09:00').isoDate, '2026-11-28');
  assert.equal(bucketDayForMs(Date.parse('2026-11-29T17:00:00Z'), 'America/Los_Angeles', '09:00').isoDate, '2026-11-29');

  // Spring forward 2026-03-08 (America/Los_Angeles: PST -08:00 -> PDT -07:00) -> 23h day at 09:00 boundary.
  const sfStart = localWallToUtcMs(2026, 3, 7, 9, 0, 'America/Los_Angeles');
  const sfEnd = localWallToUtcMs(2026, 3, 8, 9, 0, 'America/Los_Angeles');
  assert.equal((sfEnd - sfStart) / 3_600_000, 23);

  // Fall back 2026-11-01 (America/Los_Angeles: PDT -07:00 -> PST -08:00) -> 25h day at 09:00 boundary.
  const fbStart = localWallToUtcMs(2026, 10, 31, 9, 0, 'America/Los_Angeles');
  const fbEnd = localWallToUtcMs(2026, 11, 1, 9, 0, 'America/Los_Angeles');
  assert.equal((fbEnd - fbStart) / 3_600_000, 25);

  // Spring-forward nonexistent wall time (02:30 on 2026-03-08) stays strictly monotonic across consecutive days.
  const gapPrev = localWallToUtcMs(2026, 3, 7, 2, 30, 'America/Los_Angeles');
  const gapDay = localWallToUtcMs(2026, 3, 8, 2, 30, 'America/Los_Angeles');
  const gapNext = localWallToUtcMs(2026, 3, 9, 2, 30, 'America/Los_Angeles');
  assert.ok(gapPrev < gapDay && gapDay < gapNext);

  // Fall-back ambiguous wall time (01:30 on 2026-11-01) deterministically picks earlier occurrence (PDT = 08:30Z).
  assert.equal(localWallToUtcMs(2026, 11, 1, 1, 30, 'America/Los_Angeles'), Date.parse('2026-11-01T08:30:00Z'));

  // `yesterday` on 2026-11-01 09:15 PST yields exact 25h completed window [Oct 31 09:00 PDT, Nov 1 09:00 PST).
  const yWin = resolveTimeWindow({
    nowMs: Date.parse('2026-11-01T17:15:00Z'),
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    window: 'yesterday',
  });
  assert.equal(yWin.sinceIso, '2026-10-31T16:00:00.000Z');
  assert.equal(yWin.untilIso, '2026-11-01T17:00:00.000Z');
  assert.equal(yWin.buckets.length, 1);
  assert.equal(yWin.buckets[0].isoDate, '2026-10-31');

  // `today` before 09:00 PT starts at yesterday's 09:00 PT.
  const tWin = resolveTimeWindow({
    nowMs: Date.parse('2026-11-29T15:30:00Z'), // 07:30 PT
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    window: 'today',
  });
  assert.equal(tWin.sinceIso, '2026-11-28T17:00:00.000Z');
  assert.equal(tWin.untilIso, '2026-11-29T15:30:00.000Z');
});

test('resolveTimeWindow handles custom --since/--until and rejects invalid combinations', () => {
  const custom = resolveTimeWindow({
    nowMs: Date.parse('2026-11-30T00:00:00Z'),
    tz: 'America/New_York',
    dayStart: '08:00',
    since: '2026-11-27',
    until: '2026-11-29',
  });
  assert.equal(custom.label, 'custom');
  assert.equal(custom.sinceIso, '2026-11-27T13:00:00.000Z');
  assert.equal(custom.untilIso, '2026-11-29T13:00:00.000Z');

  assert.throws(() => resolveTimeWindow({ window: '24h', since: '2026-11-28' }), err => err.code === 'conflicting_window');
  assert.throws(() => resolveTimeWindow({ until: '2026-11-29' }), err => err.code === 'missing_since');
  assert.throws(() => resolveTimeWindow({ since: '2026-11-29', until: '2026-11-28' }), err => err.code === 'invalid_window_range');
  assert.throws(() => resolveTimeWindow({ since: '2026-11-29T09:00:00' }), err => err.code === 'invalid_bound');
  assert.throws(() => resolveTimeWindow({ since: '2026-02-30' }), err => err.code === 'invalid_bound');
  assert.throws(() => resolveTimeWindow({ window: '0h' }), err => err.code === 'invalid_window');
  assert.throws(() => resolveTimeWindow({ window: '9000h' }), err => err.code === 'invalid_window');
  assert.throws(() => resolveTimeWindow({ window: '400d' }), err => err.code === 'invalid_window');
});

test('isAutopilotPr detects ledger, branch, structured body, and configured label without human false positives', () => {
  assert.deepEqual(isAutopilotPr({ number: 12, headRef: 'main-fix', body: '' }, { ledgerPrNumbers: new Set([12]) }), { match: true, signals: ['ledger'] });
  assert.deepEqual(isAutopilotPr({ number: 13, headRef: 'pdd/issue-42-ab12', body: '' }), { match: true, signals: ['branch'] });
  assert.deepEqual(isAutopilotPr({ number: 14, headRef: 'fix/bug', body: '- **Break-It:** PASS\n- **Blind Review:** PASS' }), { match: true, signals: ['body'] });
  assert.deepEqual(isAutopilotPr({ number: 15, headRef: 'feat/x', labels: [{ name: 'custom:auto' }] }, { autopilotLabel: 'custom:auto' }), { match: true, signals: ['label'] });
  assert.deepEqual(isAutopilotPr({ number: 16, headRef: 'feat/human-work', body: 'Verification: passed\nAutopilot mentioned in prose.' }), { match: false, signals: [] });
});

test('calculateMetricsReport aggregates multi-repo PRs, reverts, ledger outcomes, and emits zero targets', () => {
  const nowMs = Date.parse('2026-11-29T18:00:00Z'); // 10:00 PT
  const windowSpec = resolveTimeWindow({ nowMs, tz: 'America/Los_Angeles', dayStart: '09:00', window: '48h' });
  const report = calculateMetricsReport({
    nowMs,
    windowSpec,
    repos: [
      {
        repo: 'acme/alpha',
        openIssues: 12,
        ledgerAvailable: true,
        githubStatus: 'live',
        ledgerEntries: [
          { event: 'tick', at: '2026-11-28T20:00:00Z', prNumber: 101, issue: 1, mergeAction: 'merge-squash', executed: true },
          { event: 'tick', at: '2026-11-28T21:00:00Z', status: 'already-fixed', issue: 2 },
          { event: 'tick', at: '2026-11-28T22:00:00Z', status: 'needs-person', issue: 3 },
          { event: 'tick', at: '2026-11-28T23:00:00Z', status: 'review-before-exec-hold', issue: 4 },
          { event: 'tick', at: '2026-11-29T01:00:00Z', status: 'repair-exhausted', issue: 5 },
          { event: 'tick', at: '2026-11-29T02:00:00Z', status: 'failed', issue: 6 },
          { event: 'tick', at: '2026-11-29T03:00:00Z', status: 'idle' },
        ],
        prs: [
          // Merged clean
          { number: 101, title: 'Fix #1', state: 'MERGED', headRefName: 'pdd/issue-1', createdAt: '2026-11-28T20:00:00Z', mergedAt: '2026-11-28T20:30:00Z', mergeCommitSha: 'abcdef1234567890', html_url: 'https://github.com/acme/alpha/pull/101' },
          // Merged then reverted by SHA
          { number: 102, title: 'Fix #2', state: 'MERGED', headRefName: 'pdd/issue-2', createdAt: '2026-11-28T21:00:00Z', mergedAt: '2026-11-28T21:15:00Z', mergeCommitSha: 'deadbeef12345678', html_url: 'https://github.com/acme/alpha/pull/102' },
          // Closed unmerged
          { number: 103, title: 'Fix #3', state: 'CLOSED', headRefName: 'pdd/issue-3', createdAt: '2026-11-29T17:10:00Z', closedAt: '2026-11-29T17:30:00Z', html_url: 'https://github.com/acme/alpha/pull/103' },
          // Human PR ignored
          { number: 104, title: 'Human PR', state: 'MERGED', headRefName: 'feat/manual', createdAt: '2026-11-29T17:20:00Z', mergedAt: '2026-11-29T17:25:00Z' },
        ],
        commits: [{ message: 'Revert "Fix #2"\n\nThis reverts commit deadbeef12345678.' }],
      },
      {
        repo: 'acme/beta',
        openIssues: 5,
        ledgerAvailable: false,
        githubStatus: 'live',
        ledgerEntries: [],
        prs: [
          { number: 7, title: 'Fix #9', state: 'OPEN', headRefName: 'pdd/issue-9', createdAt: '2026-11-29T17:05:00Z', html_url: 'https://github.com/acme/beta/pull/7' },
        ],
        commits: [],
      },
    ],
  });

  assert.equal(report.schema, METRICS_SCHEMA);
  assert.equal(report.openIssues, 17);
  assert.equal(report.totals.opened, 4);
  assert.equal(report.totals.merged, 2);
  assert.equal(report.totals.open, 1);
  assert.equal(report.totals.closedUnmerged, 1);
  assert.equal(report.totals.decided, 3);
  assert.equal(report.totals.reverted, 1);
  assert.equal(report.totals.cleanMerged, 1);
  assert.equal(report.totals.mergeRateDecidedPct, 66.7);
  assert.equal(report.totals.mergeRateOpenedPct, 50);
  assert.equal(report.totals.regressionRatePct, 50);
  assert.equal(report.runs.total, 6);
  assert.equal(report.runs.prOpened, 1);
  assert.equal(report.runs.alreadyFixed, 1);
  assert.equal(report.runs.needsPerson, 1);
  assert.equal(report.runs.verifyHold, 1);
  assert.equal(report.runs.repairExhausted, 1);
  assert.equal(report.runs.failed, 1);

  const text = formatMetricsText(report);
  const md = formatMetricsMarkdown(report);
  const json = JSON.stringify(report);
  for (const out of [text, md, json]) {
    assert.doesNotMatch(out, /\btarget\b|>= ?(?:85|90|95)%/i);
  }
  assert.match(text, /By Repository/);
  assert.match(text, /acme\/alpha/);
  assert.match(text, /acme\/beta/);
  assert.match(text, /\[reverted\]/);
  assert.match(text, /https:\/\/github\.com\/acme\/alpha\/pull\/101/);
  assert.match(md, /\| Repository \|/);
  assert.match(md, /acme\/beta#7/);
});

test('runMetricsCommand reads WORKFLOW.md metrics defaults, auto-discovers repo, and falls back to offline ledger', async t => {
  const dir = makeTemp(t, 'pdd-metrics-repo-');
  const stateRoot = join(dir, 'state');
  const repoDir = join(dir, 'repo');
  mkdirSync(repoDir, { recursive: true });
  execFileSync('git', ['init', '-b', 'main'], { cwd: repoDir });
  execFileSync('git', ['config', 'user.email', 'dev@example.com'], { cwd: repoDir });
  execFileSync('git', ['config', 'user.name', 'Dev'], { cwd: repoDir });
  execFileSync('git', ['remote', 'add', 'origin', 'https://github.com/ishaan/my-service.git'], { cwd: repoDir });
  writeFileSync(join(repoDir, 'WORKFLOW.md'), `---
mode: observe
base: main
label: pdd:autopilot
max_concurrent: 1
max_turns: 10
timeout_minutes: 15
max_cost_usd: 5
max_repair_rounds: 1
merge_strategy: squash
protected_paths: ["WORKFLOW.md"]
metrics:
  timezone: America/New_York
  day_start: "08:30"
  window: 48h
providers:
  default: codex
  codex:
    family: openai
    cmd: ["codex", "exec", "-"]
    read_only_cmd: ["codex", "exec", "--sandbox", "read-only", "-"]
    prompt_via: stdin
    account_pool: codex
---
# Workflow
`, 'utf8');
  execFileSync('git', ['add', 'WORKFLOW.md'], { cwd: repoDir });
  execFileSync('git', ['commit', '-m', 'init'], { cwd: repoDir });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: repoDir });

  // Seed local ledger entry
  const nowMs = Date.parse('2026-11-29T16:00:00Z');
  appendLedgerEntry({
    stateRoot,
    repoKey: 'ishaan/my-service',
    now: () => Date.parse('2026-11-29T14:00:00Z'),
    entry: { event: 'tick', issue: 77, prNumber: 88, mergeAction: 'merge-squash', executed: true },
  });

  // 1. Offline run honors WORKFLOW.md defaults and synthesizes PR #88 from local ledger
  const offlineRes = await runMetricsCommand({
    options: { '--offline': true, '--json': true },
    cwd: repoDir,
    deps: { stateRoot, now: () => nowMs },
  });
  assert.equal(offlineRes.exitCode, 0, offlineRes.stderr);
  const parsed = JSON.parse(offlineRes.stdout);
  assert.deepEqual(parsed.repos, ['ishaan/my-service']);
  assert.equal(parsed.window.timezone, 'America/New_York');
  assert.equal(parsed.window.dayStart, '08:30');
  assert.equal(parsed.window.label, '48h');
  assert.equal(parsed.totals.opened, 1);
  assert.equal(parsed.totals.merged, 1);
  assert.equal(parsed.sources.github, 'offline');
  assert.equal(parsed.sources.ledger, 'present');

  // 2. When GitHub fails but local ledger exists, degrades gracefully with exit 0 + warning
  const degraded = await runMetricsCommand({
    options: { '--json': true },
    cwd: repoDir,
    deps: { stateRoot, now: () => nowMs, ghApi: async () => { throw new Error('network offline'); } },
  });
  assert.equal(degraded.exitCode, 0, degraded.stderr);
  const degJson = JSON.parse(degraded.stdout);
  assert.equal(degJson.sources.github, 'unavailable');
  assert.equal(degJson.sources.warnings.length, 1);
  assert.equal(degJson.totals.opened, 1);

  // 3. When GitHub fails and NO local ledger exists for explicit repo, fails cleanly with exit 1
  const bothFail = await runMetricsCommand({
    options: { '--repo': ['someone/empty-repo'] },
    cwd: dir,
    deps: { stateRoot, now: () => nowMs, ghApi: async () => { throw new Error('gh not signed in'); } },
  });
  assert.equal(bothFail.exitCode, 1);
  assert.match(bothFail.stderr, /gh auth login/);

  // 4. Empty repo (0 Autopilot PRs) returns clean exit 0 with n/a rates via runPdd DI
  const stdout = sink(), stderr = sink();
  const emptyCode = await runPdd(
    ['metrics', '--repo', 'someone/empty-repo', '--tz', 'UTC', '--day-start', '00:00', '--window', '24h'],
    {
      stdout,
      stderr,
      cwd: dir,
      metricsPorts: {
        stateRoot,
        now: () => nowMs,
        ghApi: async ({ path }) => (path === 'graphql'
          ? { data: { repository: { issues: { totalCount: 0 }, pullRequests: { pageInfo: { hasNextPage: false, endCursor: null }, nodes: [] } } } }
          : []),
      },
    },
  );
  assert.equal(emptyCode, 0, stderr.text);
  assert.match(stdout.text, /Autopilot PRs opened:\s+0/);
  assert.match(stdout.text, /Merge rate \(decided\):\s+n\/a \(0\/0\)/);
  assert.match(stdout.text, /none opened in this window/);
});

test('workflow-loader validates optional metrics config block strictly', () => {
  const base = {
    mode: 'observe', base: 'main', label: 'pdd:autopilot', max_concurrent: 2, max_turns: 20,
    timeout_minutes: 30, max_cost_usd: 10, max_repair_rounds: 2, merge_strategy: 'squash',
    protected_paths: ['WORKFLOW.md'],
    providers: {
      default: 'codex',
      codex: { family: 'openai', cmd: ['codex'], read_only_cmd: ['codex'], prompt_via: 'stdin', account_pool: 'codex' },
    },
  };
  const ok = validateWorkflowConfig({ ...base, metrics: { timezone: 'UTC', day_start: '09:00', window: '14d' } });
  assert.deepEqual(ok.metrics, { timezone: 'UTC', day_start: '09:00', window: '14d' });
  assert.equal(Object.isFrozen(ok.metrics), true);
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { timezone: 'Bad/Zone' } }), err => err.field === 'metrics.timezone');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { day_start: '25:00' } }), err => err.field === 'metrics.day_start');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { window: '999d' } }), err => err.field === 'metrics.window');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { target: 90 } }), err => err.code === 'unknown_key');
});

test('classifyLedgerRun classifies out-of-scope variants into outOfScope and excludes idle/non-tick entries', () => {
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 11, mode: 'observe', status: 'out-of-scope', reason: 'Hosted ops task', issueUpdatedAt: '2026-11-29T00:00:00Z', hadLabel: false }), 'outOfScope');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 12, status: 'out_of_scope' }), 'outOfScope');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 13, outcome: 'out-of-scope' }), 'outOfScope');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 14, outcome: 'out_of_scope' }), 'outOfScope');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 15, status: '  OUT-OF-SCOPE  ' }), 'outOfScope');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 16, status: 'cross-repo' }), 'other');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 17, status: 'duplicate' }), 'other');
  assert.equal(classifyLedgerRun({ event: 'tick', issue: 18, prNumber: 90, mergeAction: 'merge-squash', executed: true }), 'prOpened');
  assert.equal(classifyLedgerRun({ event: 'tick', stage: 'land', prNumber: 90, status: 'land-failed' }), 'failed');
  assert.equal(classifyLedgerRun({ event: 'tick', status: 'idle' }), null);
  assert.equal(classifyLedgerRun({ event: 'tick', status: 'skipped' }), null);
  assert.equal(classifyLedgerRun({ event: 'tick-parallel', completed: 2 }), null);
  assert.equal(classifyLedgerRun({ event: 'cluster', bundles: [] }), null);
  assert.equal(classifyLedgerRun(null), null);
});

test('out-of-scope first-class bucket works across single-repo, 0-eligible, multi-repo rollups, and CLI formats', async t => {
  const nowMs = Date.parse('2026-11-29T18:00:00Z');
  const windowSpec = resolveTimeWindow({ nowMs, tz: 'UTC', dayStart: '00:00', window: '48h' });

  // 1. Single repo: out-of-scope lands in outOfScope (not other), excluded from eligible denominator, out-of-window ignored
  const single = calculateMetricsReport({
    nowMs,
    windowSpec,
    repos: [{
      repo: 'acme/single',
      ledgerAvailable: true,
      githubStatus: 'live',
      prs: [],
      commits: [],
      ledgerEntries: [
        { event: 'tick', at: '2026-11-28T10:00:00Z', issue: 1, prNumber: 10 },
        { event: 'tick', at: '2026-11-28T11:00:00Z', issue: 2, prNumber: 11 },
        { event: 'tick', at: '2026-11-28T12:00:00Z', issue: 3, status: 'already-fixed' },
        { event: 'tick', at: '2026-11-28T13:00:00Z', issue: 4, status: 'failed' },
        { event: 'tick', at: '2026-11-28T14:00:00Z', issue: 5, status: 'out-of-scope', reason: 'External cloud task' },
        { event: 'tick', at: '2026-11-28T15:00:00Z', issue: 6, status: 'out_of_scope' },
        { event: 'tick', at: '2026-11-28T16:00:00Z', issue: 7, outcome: 'out-of-scope' },
        { event: 'tick', at: '2026-11-28T17:00:00Z', issue: 8, status: 'cross-repo' },
        { event: 'tick', at: '2026-11-28T18:00:00Z', status: 'idle' },
        { event: 'tick', at: '2026-11-20T00:00:00Z', issue: 9, status: 'out-of-scope' }, // outside window
      ],
    }],
  });
  assert.equal(single.runs.total, 8);
  assert.equal(single.runs.outOfScope, 3);
  assert.equal(single.runs.other, 1);
  assert.equal(single.runs.eligible, 5);
  assert.equal(single.runs.prOpened, 2);
  assert.equal(single.runs.prRateEligiblePct, 40);
  assert.equal(single.byRepo[0].runs.outOfScope, 3);
  assert.equal(single.byRepo[0].runs.eligible, 5);
  assert.equal(single.byRepo[0].runs.prRateEligiblePct, 40);

  // 2. Zero eligible runs (only out-of-scope ticks) -> prRateEligiblePct is null and renders n/a (0/0)
  const zeroEligible = calculateMetricsReport({
    nowMs,
    windowSpec,
    repos: [{
      repo: 'acme/ops-only',
      ledgerAvailable: true,
      githubStatus: 'live',
      prs: [],
      commits: [],
      ledgerEntries: [
        { event: 'tick', at: '2026-11-29T01:00:00Z', issue: 1, status: 'out-of-scope' },
        { event: 'tick', at: '2026-11-29T02:00:00Z', issue: 2, status: 'out_of_scope' },
        { event: 'tick', at: '2026-11-29T03:00:00Z', issue: 3, outcome: 'out_of_scope' },
        { event: 'tick', at: '2026-11-29T04:00:00Z', status: 'idle' },
      ],
    }],
  });
  assert.equal(zeroEligible.runs.total, 3);
  assert.equal(zeroEligible.runs.outOfScope, 3);
  assert.equal(zeroEligible.runs.other, 0);
  assert.equal(zeroEligible.runs.eligible, 0);
  assert.equal(zeroEligible.runs.prRateEligiblePct, null);
  const zeroText = formatMetricsText(zeroEligible);
  const zeroMd = formatMetricsMarkdown(zeroEligible);
  assert.match(zeroText, /3 runs · 0 eligible/);
  assert.match(zeroText, /out-of-scope=3/);
  assert.match(zeroText, /PR rate \(eligible\):\s+n\/a \(0\/0\)/);
  assert.doesNotMatch(zeroText, /other=/);
  assert.match(zeroMd, /\*\*Runs \(3, 0 eligible · PR rate n\/a \(0\/0\)\):\*\*/);
  assert.match(zeroMd, /3 out-of-scope/);
  assert.doesNotMatch(zeroMd, /\bother\b/);

  // 3. Multi-repo rollup sums outOfScope & eligible cleanly and weights prRateEligiblePct over combined eligible runs
  const multi = calculateMetricsReport({
    nowMs,
    windowSpec,
    repos: [
      {
        repo: 'acme/one',
        ledgerAvailable: true,
        githubStatus: 'live',
        prs: [],
        commits: [],
        ledgerEntries: [
          { event: 'tick', at: '2026-11-29T01:00:00Z', issue: 1, prNumber: 1 },
          { event: 'tick', at: '2026-11-29T02:00:00Z', issue: 2, status: 'failed' },
          { event: 'tick', at: '2026-11-29T03:00:00Z', issue: 3, status: 'out-of-scope' },
          { event: 'tick', at: '2026-11-29T04:00:00Z', issue: 4, status: 'out-of-scope' },
        ],
      },
      {
        repo: 'acme/two',
        ledgerAvailable: true,
        githubStatus: 'live',
        prs: [],
        commits: [],
        ledgerEntries: [
          { event: 'tick', at: '2026-11-29T05:00:00Z', issue: 10, prNumber: 10 },
          { event: 'tick', at: '2026-11-29T06:00:00Z', issue: 11, prNumber: 11 },
          { event: 'tick', at: '2026-11-29T07:00:00Z', issue: 12, prNumber: 12 },
          { event: 'tick', at: '2026-11-29T08:00:00Z', issue: 13, status: 'already-fixed' },
          { event: 'tick', at: '2026-11-29T09:00:00Z', issue: 14, status: 'out_of_scope' },
          { event: 'tick', at: '2026-11-29T10:00:00Z', issue: 15, status: 'out-of-scope' },
          { event: 'tick', at: '2026-11-29T11:00:00Z', issue: 16, outcome: 'out-of-scope' },
          { event: 'tick', at: '2026-11-29T12:00:00Z', issue: 17, outcome: 'out_of_scope' },
        ],
      },
      {
        repo: 'acme/three',
        ledgerAvailable: true,
        githubStatus: 'live',
        prs: [],
        commits: [],
        ledgerEntries: [
          { event: 'tick', at: '2026-11-29T13:00:00Z', issue: 20, status: 'out-of-scope' },
          { event: 'tick', at: '2026-11-29T14:00:00Z', issue: 21, status: 'out-of-scope' },
        ],
      },
    ],
  });
  assert.equal(multi.byRepo[0].runs.outOfScope, 2);
  assert.equal(multi.byRepo[0].runs.eligible, 2);
  assert.equal(multi.byRepo[0].runs.prRateEligiblePct, 50);
  assert.equal(multi.byRepo[1].runs.outOfScope, 4);
  assert.equal(multi.byRepo[1].runs.eligible, 4);
  assert.equal(multi.byRepo[1].runs.prRateEligiblePct, 75);
  assert.equal(multi.byRepo[2].runs.outOfScope, 2);
  assert.equal(multi.byRepo[2].runs.eligible, 0);
  assert.equal(multi.byRepo[2].runs.prRateEligiblePct, null);
  assert.equal(multi.runs.total, 14);
  assert.equal(multi.runs.outOfScope, 8);
  assert.equal(multi.runs.eligible, 6);
  assert.equal(multi.runs.prOpened, 4);
  assert.equal(multi.runs.other, 0);
  assert.equal(multi.runs.prRateEligiblePct, 66.7);

  // 4. End-to-end CLI (--json, text, --markdown) with real appended ledger entries, zero targets/thresholds
  const dir = makeTemp(t, 'pdd-metrics-oos-');
  const stateRoot = join(dir, 'state');
  const repoKey = 'acme/oos-cli';
  appendLedgerEntry({ stateRoot, repoKey, now: () => Date.parse('2026-11-29T10:00:00Z'), entry: { event: 'tick', issue: 1, prNumber: 55, mergeAction: 'merge-squash', executed: true } });
  appendLedgerEntry({ stateRoot, repoKey, now: () => Date.parse('2026-11-29T11:00:00Z'), entry: { event: 'tick', issue: 2, status: 'out-of-scope', reason: 'External ops', issueUpdatedAt: '2026-11-29T10:00:00Z', hadLabel: false } });
  appendLedgerEntry({ stateRoot, repoKey, now: () => Date.parse('2026-11-29T12:00:00Z'), entry: { event: 'tick', issue: 3, status: 'out_of_scope' } });
  appendLedgerEntry({ stateRoot, repoKey, now: () => Date.parse('2026-11-29T13:00:00Z'), entry: { event: 'tick', issue: 4, status: 'failed' } });

  const jsonRes = await runMetricsCommand({ options: { '--repo': [repoKey], '--offline': true, '--json': true, '--tz': 'UTC', '--window': '24h' }, cwd: dir, deps: { stateRoot, now: () => nowMs } });
  const textRes = await runMetricsCommand({ options: { '--repo': [repoKey], '--offline': true, '--tz': 'UTC', '--window': '24h' }, cwd: dir, deps: { stateRoot, now: () => nowMs } });
  const mdRes = await runMetricsCommand({ options: { '--repo': [repoKey], '--offline': true, '--markdown': true, '--tz': 'UTC', '--window': '24h' }, cwd: dir, deps: { stateRoot, now: () => nowMs } });

  assert.equal(jsonRes.exitCode, 0, jsonRes.stderr);
  assert.equal(textRes.exitCode, 0, textRes.stderr);
  assert.equal(mdRes.exitCode, 0, mdRes.stderr);

  const parsed = JSON.parse(jsonRes.stdout);
  assert.equal(parsed.schema, METRICS_SCHEMA);
  assert.equal(parsed.runs.total, 4);
  assert.equal(parsed.runs.outOfScope, 2);
  assert.equal(parsed.runs.eligible, 2);
  assert.equal(parsed.runs.other, 0);
  assert.equal(parsed.runs.prRateEligiblePct, 50);
  assert.equal(parsed.byRepo[0].runs.outOfScope, 2);
  assert.equal(parsed.byRepo[0].runs.eligible, 2);
  assert.equal(parsed.byRepo[0].runs.prRateEligiblePct, 50);

  assert.match(textRes.stdout, /4 runs · 2 eligible/);
  assert.match(textRes.stdout, /out-of-scope=2/);
  assert.match(textRes.stdout, /PR rate \(eligible\):\s+50\.0% \(1\/2\)/);
  assert.match(mdRes.stdout, /\*\*Runs \(4, 2 eligible · PR rate 50\.0% \(1\/2\)\):\*\*/);
  assert.match(mdRes.stdout, /2 out-of-scope/);

  for (const out of [jsonRes.stdout, textRes.stdout, mdRes.stdout]) {
    assert.doesNotMatch(out, /\btarget\b|>= ?(?:85|90|95)%/i);
  }
});
