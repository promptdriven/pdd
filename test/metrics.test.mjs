import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  METRICS_SCHEMA,
  MetricsInputError,
  bucketDayForMs,
  calculateMetricsReport,
  classifyLedgerRun,
  formatDayBoundaryLabel,
  formatMetricsMarkdown,
  formatMetricsText,
  isAutopilotPr,
  localWallToUtcMs,
  parseDayStart,
  parseGroupBy,
  parsePositiveIntOption,
  parseScope,
  resolveTimeWindow,
  shortTimezoneLabel,
  validateTimezone,
  weekStartForBucketDay,
} from '../src/cli/metrics-model.mjs';
import { loadMachineMetricsConfig, runMetricsCommand } from '../src/cli/metrics-command.mjs';
import { appendLedgerEntry } from '../src/autopilot/cli-and-ledger.mjs';
import { validateWorkflowConfig } from '../src/autopilot/workflow-loader.mjs';
import { runPdd } from '../src/pdd-cli.mjs';

function makeTemp(t, prefix = 'pdd-metrics-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

const sink = () => ({ text: '', write(chunk) { this.text += chunk; return true; } });

test('validateTimezone, parseDayStart, parsePositiveIntOption, parseGroupBy, parseScope reject invalid inputs with exitCode 2', () => {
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
  assert.equal(parsePositiveIntOption('7', '--days', 1, 365, 'invalid_days'), 7);
  assert.equal(parsePositiveIntOption(4, '--weeks', 1, 52, 'invalid_weeks'), 4);
  for (const bad of ['0', '-1', '366', '7.5', 'abc', '']) {
    assert.throws(() => parsePositiveIntOption(bad, '--days', 1, 365, 'invalid_days'), err => err.code === 'invalid_days' && err.exitCode === 2);
  }
  assert.equal(parseGroupBy('DAY'), 'day');
  assert.equal(parseGroupBy('week'), 'week');
  assert.throws(() => parseGroupBy('month'), err => err.code === 'invalid_group_by' && err.exitCode === 2);
  assert.equal(parseScope('autopilot'), 'autopilot');
  assert.equal(parseScope('ALL'), 'all');
  assert.throws(() => parseScope('team'), err => err.code === 'invalid_scope' && err.exitCode === 2);
  assert.equal(formatDayBoundaryLabel('09:00'), '9am-9am');
  assert.equal(formatDayBoundaryLabel('00:00'), '00:00-00:00');
  assert.equal(formatDayBoundaryLabel('12:00'), '12pm-12pm');
  assert.equal(formatDayBoundaryLabel('17:00'), '5pm-5pm');
  assert.equal(formatDayBoundaryLabel('08:30'), '08:30-08:30');
  assert.equal(shortTimezoneLabel('America/Los_Angeles'), 'PT');
  assert.equal(shortTimezoneLabel('UTC'), 'UTC');
  assert.equal(shortTimezoneLabel('Europe/London'), 'Europe/London');
});

test('SF 09:00 day-start rollover, weekly Mon-Sun DST transitions (167h / 169h), and exact --days / --weeks / --by', () => {
  // 2026-11-29 08:59 PT (16:59Z) belongs to Sat 2026-11-28; 09:00 PT (17:00Z) rolls over to Sun 2026-11-29.
  assert.equal(bucketDayForMs(Date.parse('2026-11-29T16:59:59Z'), 'America/Los_Angeles', '09:00').isoDate, '2026-11-28');
  assert.equal(bucketDayForMs(Date.parse('2026-11-29T17:00:00Z'), 'America/Los_Angeles', '09:00').isoDate, '2026-11-29');

  // Spring forward 2026-03-08 -> 23h day and 167h week at 09:00 boundary.
  const sfStart = localWallToUtcMs(2026, 3, 7, 9, 0, 'America/Los_Angeles');
  const sfEnd = localWallToUtcMs(2026, 3, 8, 9, 0, 'America/Los_Angeles');
  assert.equal((sfEnd - sfStart) / 3_600_000, 23);

  const sfWeekWin = resolveTimeWindow({
    nowMs: Date.parse('2026-03-10T18:00:00Z'),
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    weeks: 2,
  });
  assert.equal(sfWeekWin.groupBy, 'week');
  assert.equal(sfWeekWin.weekBuckets.length, 2);
  assert.equal(sfWeekWin.weekBuckets[0].isoDate, '2026-03-02'); // Mon Mar 2 -> Mon Mar 9 crosses Mar 8 spring forward!
  assert.equal((sfWeekWin.weekBuckets[0].endMs - sfWeekWin.weekBuckets[0].startMs) / 3_600_000, 167);
  assert.equal(sfWeekWin.weekBuckets[0].label, 'Mar 2-8');
  assert.equal(sfWeekWin.weekBuckets[1].label, 'Mar 9-15');

  // Fall back 2026-11-01 -> 25h day and 169h week at 09:00 boundary.
  const fbStart = localWallToUtcMs(2026, 10, 31, 9, 0, 'America/Los_Angeles');
  const fbEnd = localWallToUtcMs(2026, 11, 1, 9, 0, 'America/Los_Angeles');
  assert.equal((fbEnd - fbStart) / 3_600_000, 25);

  const fbWeekWin = resolveTimeWindow({
    nowMs: Date.parse('2026-11-03T18:00:00Z'),
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    weeks: 2,
  });
  assert.equal(fbWeekWin.weekBuckets[0].isoDate, '2026-10-26'); // Mon Oct 26 -> Mon Nov 2 crosses Nov 1 fall back!
  assert.equal(fbWeekWin.weekBuckets[0].label, 'Oct 26-Nov 1');
  assert.equal((fbWeekWin.weekBuckets[0].endMs - fbWeekWin.weekBuckets[0].startMs) / 3_600_000, 169);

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

  // `--days 4` before 09:00 PT on Wed Dec 2 yields exact 4 aligned days: Sat Nov 28 .. Tue Dec 1.
  const d4Win = resolveTimeWindow({
    nowMs: Date.parse('2026-12-02T16:30:00Z'), // 08:30 PT Wed Dec 2
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    days: 4,
  });
  assert.deepEqual(d4Win.buckets.map(b => b.label), ['Sat Nov 28', 'Sun Nov 29', 'Mon Nov 30', 'Tue Dec 1']);
  assert.equal(weekStartForBucketDay({ year: 2026, month: 12, day: 2 }).isoDate, '2026-11-30');
});

test('resolveTimeWindow handles custom half-open --since/--until, --by week, and rejects conflicting selectors', () => {
  const custom = resolveTimeWindow({
    nowMs: Date.parse('2026-12-02T20:00:00Z'),
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    since: '2026-11-28',
    until: '2026-12-02',
  });
  assert.equal(custom.label, 'custom');
  assert.equal(custom.inclusiveEnd, false);
  assert.equal(custom.sinceIso, '2026-11-28T17:00:00.000Z');
  assert.equal(custom.untilIso, '2026-12-02T17:00:00.000Z');
  assert.deepEqual(custom.buckets.map(b => b.label), ['Sat Nov 28', 'Sun Nov 29', 'Mon Nov 30', 'Tue Dec 1']);

  // `--by week` alone defaults to 4w
  const byWeekDefault = resolveTimeWindow({
    nowMs: Date.parse('2026-12-02T20:00:00Z'),
    tz: 'America/Los_Angeles',
    dayStart: '09:00',
    groupBy: 'week',
  });
  assert.equal(byWeekDefault.label, '4w');
  assert.equal(byWeekDefault.groupBy, 'week');
  assert.deepEqual(byWeekDefault.weekBuckets.map(b => b.label), ['Nov 9-15', 'Nov 16-22', 'Nov 23-29', 'Nov 30-Dec 6']);

  assert.throws(() => resolveTimeWindow({ window: '24h', since: '2026-11-28' }), err => err.code === 'conflicting_window');
  assert.throws(() => resolveTimeWindow({ days: 7, weeks: 2 }), err => err.code === 'conflicting_window');
  assert.throws(() => resolveTimeWindow({ days: 7, window: '7d' }), err => err.code === 'conflicting_window');
  assert.throws(() => resolveTimeWindow({ until: '2026-11-29' }), err => err.code === 'missing_since');
  assert.throws(() => resolveTimeWindow({ since: '2026-11-29', until: '2026-11-28' }), err => err.code === 'invalid_window_range');
  assert.throws(() => resolveTimeWindow({ since: '2026-11-29T09:00:00' }), err => err.code === 'invalid_bound');
  assert.throws(() => resolveTimeWindow({ since: '2026-02-30' }), err => err.code === 'invalid_bound');
  assert.throws(() => resolveTimeWindow({ window: '0h' }), err => err.code === 'invalid_window');
  assert.throws(() => resolveTimeWindow({ window: '9000h' }), err => err.code === 'invalid_window');
  assert.throws(() => resolveTimeWindow({ window: '400d' }), err => err.code === 'invalid_window');
  assert.throws(() => resolveTimeWindow({ window: '60w' }), err => err.code === 'invalid_window');
});

test('isAutopilotPr detects ledger, branch, structured body, and configured label without human false positives', () => {
  assert.deepEqual(isAutopilotPr({ number: 12, headRef: 'main-fix', body: '' }, { ledgerPrNumbers: new Set([12]) }), { match: true, signals: ['ledger'] });
  assert.deepEqual(isAutopilotPr({ number: 13, headRef: 'pdd/issue-42-ab12', body: '' }), { match: true, signals: ['branch'] });
  assert.deepEqual(isAutopilotPr({ number: 14, headRef: 'fix/bug', body: '- **Break-It:** PASS\n- **Blind Review:** PASS' }), { match: true, signals: ['body'] });
  assert.deepEqual(isAutopilotPr({ number: 15, headRef: 'feat/x', labels: [{ name: 'custom:auto' }] }, { autopilotLabel: 'custom:auto' }), { match: true, signals: ['label'] });
  assert.deepEqual(isAutopilotPr({ number: 16, headRef: 'feat/human-work', body: 'Verification: passed\nAutopilot mentioned in prose.' }), { match: false, signals: [] });
});

test('calculateMetricsReport computes exact historical Pool, Taken(%P), PRs(%T), Merged(%T), In Review, Regressions (revert + reopened), and emits zero targets', () => {
  const nowMs = Date.parse('2026-11-29T18:00:00Z'); // Sun Nov 29 10:00 PT
  const windowSpec = resolveTimeWindow({ nowMs, tz: 'America/Los_Angeles', dayStart: '09:00', days: 2 });
  const report = calculateMetricsReport({
    nowMs,
    windowSpec,
    repos: [
      {
        repo: 'acme/alpha',
        openIssues: 3,
        ledgerAvailable: true,
        githubStatus: 'live',
        issues: [
          // Open across both Sat Nov 28 & Sun Nov 29
          { number: 1, state: 'OPEN', createdAt: '2026-11-20T00:00:00Z', closedAt: null },
          // Open on Sat Nov 28, closed before Sun Nov 29 09:00 PT -> in Sat pool only (not Sun)
          { number: 2, state: 'CLOSED', createdAt: '2026-11-25T00:00:00Z', closedAt: '2026-11-28T22:00:00Z' },
          // Opened on Sun Nov 29 after 09:00 PT -> in Sun pool only (not Sat)
          { number: 3, state: 'OPEN', createdAt: '2026-11-29T17:15:00Z', closedAt: null },
          // Closed BEFORE Sat Nov 28 09:00 PT -> in neither pool
          { number: 4, state: 'CLOSED', createdAt: '2026-11-20T00:00:00Z', closedAt: '2026-11-28T16:59:59Z' },
          // Open across both days
          { number: 5, state: 'OPEN', createdAt: '2026-11-28T18:00:00Z', closedAt: null },
        ],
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
          // Merged clean (issue reopened BEFORE merge must NOT count as regression)
          {
            number: 101, title: 'Fix #1', state: 'MERGED', headRefName: 'pdd/issue-1',
            createdAt: '2026-11-28T20:00:00Z', mergedAt: '2026-11-28T20:30:00Z', mergeCommitSha: 'abcdef1234567890',
            html_url: 'https://github.com/acme/alpha/pull/101',
            closingIssuesReferences: { nodes: [{ number: 1, timelineItems: { nodes: [{ createdAt: '2026-11-28T19:00:00Z' }] } }] },
          },
          // Merged then reverted by SHA
          { number: 102, title: 'Fix #2', state: 'MERGED', headRefName: 'pdd/issue-2', createdAt: '2026-11-28T21:00:00Z', mergedAt: '2026-11-28T21:15:00Z', mergeCommitSha: 'deadbeef12345678', html_url: 'https://github.com/acme/alpha/pull/102' },
          // Closed unmerged
          { number: 103, title: 'Fix #3', state: 'CLOSED', headRefName: 'pdd/issue-3', createdAt: '2026-11-29T17:10:00Z', closedAt: '2026-11-29T17:30:00Z', html_url: 'https://github.com/acme/alpha/pull/103' },
          // Human PR ignored in autopilot scope
          { number: 104, title: 'Human PR', state: 'MERGED', headRefName: 'feat/manual', createdAt: '2026-11-29T17:20:00Z', mergedAt: '2026-11-29T17:25:00Z' },
        ],
        commits: [{ message: 'Revert "Fix #2"\n\nThis reverts commit deadbeef12345678.' }],
      },
      {
        repo: 'acme/beta',
        openIssues: 2,
        ledgerAvailable: false,
        githubStatus: 'live',
        issues: [
          { number: 10, state: 'OPEN', createdAt: '2026-11-20T00:00:00Z', closedAt: null },
          { number: 11, state: 'OPEN', createdAt: '2026-11-20T00:00:00Z', closedAt: null },
        ],
        ledgerEntries: [],
        prs: [
          // Open in review
          { number: 7, title: 'Fix #9', state: 'OPEN', headRefName: 'pdd/issue-9', createdAt: '2026-11-29T17:05:00Z', html_url: 'https://github.com/acme/beta/pull/7' },
          // Merged then closing issue reopened AFTER merge -> regression!
          {
            number: 8, title: 'Fix #10', state: 'MERGED', headRefName: 'pdd/issue-10',
            createdAt: '2026-11-29T17:06:00Z', mergedAt: '2026-11-29T17:10:00Z',
            html_url: 'https://github.com/acme/beta/pull/8',
            closingIssuesReferences: { nodes: [{ number: 10, timelineItems: { nodes: [{ createdAt: '2026-11-29T17:30:00Z' }] } }] },
          },
        ],
        commits: [],
      },
    ],
  });

  assert.equal(report.schema, METRICS_SCHEMA);
  assert.equal(report.openIssues, 5);
  // Historical Pool: Sat = alpha(1,2,5=3) + beta(10,11=2) = 5; Sun = alpha(1,3,5=3) + beta(2) = 5; Total unique = alpha(1,2,3,5=4) + beta(2) = 6 (NOT 10!)
  assert.equal(report.windows[0].label, 'Sat Nov 28');
  assert.equal(report.windows[0].pool, 5);
  assert.equal(report.windows[1].label, 'Sun Nov 29');
  assert.equal(report.windows[1].pool, 5);
  assert.equal(report.totals.pool, 6);

  assert.equal(report.totals.opened, 5);
  assert.equal(report.totals.merged, 3);
  assert.equal(report.totals.open, 1);
  assert.equal(report.totals.inReview, 1);
  assert.equal(report.totals.closedUnmerged, 1);
  assert.equal(report.totals.decided, 4);
  assert.equal(report.totals.reverted, 2);
  assert.equal(report.totals.regressions, 2);
  assert.equal(report.totals.cleanMerged, 1);
  assert.equal(report.totals.taken, 10); // 5 PRs + 5 non-PR eligible ledger runs
  assert.equal(report.totals.prRateTakenPct, 50);
  assert.equal(report.totals.mergeRateTakenPct, 30);
  assert.equal(report.totals.mergeRateDecidedPct, 75);
  assert.equal(report.totals.regressionRatePct, 66.7);
  assert.equal(report.runs.total, 6);

  const text = formatMetricsText(report);
  const textDetails = formatMetricsText(report, { details: true });
  const md = formatMetricsMarkdown(report);
  const json = JSON.stringify(report);
  for (const out of [text, textDetails, md, json]) {
    assert.doesNotMatch(out, /\btarget\b|>= ?(?:85|90|95)%/i);
  }
  assert.match(text, /^PDD Metrics · acme\/alpha, acme\/beta · Sun, Nov 29 \(9am-9am PT\) · Open now: 5/m);
  assert.match(text, /Window\s+Pool\s+Taken\(%P\)\s+PRs\(%T\)\s+Merged\(%T\)\s+In Review\s+Regressions/);
  assert.doesNotMatch(text, /Out of Scope/); // hidden when outOfScope === 0
  assert.match(text, /By Repository/);
  assert.match(text, /acme\/alpha/);
  assert.match(text, /acme\/beta/);
  assert.match(text, /Regressions \(2\):/);
  assert.match(textDetails, /\[reverted\]/);
  assert.match(textDetails, /https:\/\/github\.com\/acme\/alpha\/pull\/101/);
  assert.match(md, /\| Window \| Pool \| Taken\(%P\) \| PRs\(%T\) \| Merged\(%T\) \| In Review \| Regressions \|/);
  assert.match(md, /\| Repository \|/);

  // Scope = all includes human PR #104 cleanly
  const allReport = calculateMetricsReport({ nowMs, windowSpec, scope: 'all', repos: [
    { repo: 'acme/alpha', openIssues: 3, ledgerAvailable: false, githubStatus: 'live', ledgerEntries: [], issues: [], commits: [], prs: [
      { number: 101, title: 'AP PR', state: 'MERGED', headRefName: 'pdd/issue-1', createdAt: '2026-11-28T20:00:00Z', mergedAt: '2026-11-28T20:30:00Z' },
      { number: 104, title: 'Human PR', state: 'OPEN', headRefName: 'feat/manual', createdAt: '2026-11-29T17:20:00Z' },
    ] },
  ] });
  assert.equal(allReport.scope, 'all');
  assert.equal(allReport.totals.opened, 2);
  assert.equal(allReport.totals.inReview, 1);
  assert.match(formatMetricsText(allReport), /· all PRs/);
});

test('runMetricsCommand honors machine.json defaults, WORKFLOW.md precedence, CLI overrides, and offline ledger fallback', async t => {
  const dir = makeTemp(t, 'pdd-metrics-repo-');
  const stateRoot = join(dir, 'state');
  const repoDir = join(dir, 'repo');
  const cfgPath = join(dir, 'machine.json');
  mkdirSync(repoDir, { recursive: true });
  execFileSync('git', ['init', '-b', 'main'], { cwd: repoDir });
  execFileSync('git', ['config', 'user.email', 'dev@example.com'], { cwd: repoDir });
  execFileSync('git', ['config', 'user.name', 'Dev'], { cwd: repoDir });
  execFileSync('git', ['remote', 'add', 'origin', 'https://github.com/ishaan/my-service.git'], { cwd: repoDir });

  // Write user machine.json with custom 9am-9am PT, weekly default, and default repos (plus unrelated keys)
  writeFileSync(cfgPath, JSON.stringify({
    profile: 'laptop',
    allow_reset_credits: false,
    metrics: {
      timezone: 'America/Los_Angeles',
      day_start: '09:00',
      weeks: 3,
      by: 'week',
      scope: 'all',
      repos: ['promptdriven/pdd', 'promptdriven/pocket'],
    },
  }, null, 2), 'utf8');

  const nowMs = Date.parse('2026-12-02T20:00:00Z'); // Wed Dec 2 12:00 PT
  // Outside a git checkout, machine.json supplies repos + tz + day_start + weeks + by + scope!
  const fromMachine = await runMetricsCommand({
    options: { '--offline': true, '--json': true },
    cwd: dir,
    deps: { stateRoot, machineConfigPath: cfgPath, now: () => nowMs },
  });
  assert.equal(fromMachine.exitCode, 0, fromMachine.stderr);
  const mParsed = JSON.parse(fromMachine.stdout);
  assert.deepEqual(mParsed.repos, ['promptdriven/pdd', 'promptdriven/pocket']);
  assert.equal(mParsed.window.timezone, 'America/Los_Angeles');
  assert.equal(mParsed.window.dayStart, '09:00');
  assert.equal(mParsed.window.groupBy, 'week');
  assert.equal(mParsed.windows.length, 3);
  assert.equal(mParsed.scope, 'all');

  // CLI --days 5 overrides machine.json's weeks: 3 cleanly (no conflict!)
  const cliOverride = await runMetricsCommand({
    options: { '--offline': true, '--json': true, '--days': '5' },
    cwd: dir,
    deps: { stateRoot, machineConfigPath: cfgPath, now: () => nowMs },
  });
  assert.equal(cliOverride.exitCode, 0, cliOverride.stderr);
  const cParsed = JSON.parse(cliOverride.stdout);
  assert.equal(cParsed.window.groupBy, 'day');
  assert.equal(cParsed.windows.length, 5);

  // Symlink machine.json is ignored safely; invalid key in machine.json fails closed with exit 2
  const symPath = join(dir, 'sym-machine.json');
  symlinkSync(cfgPath, symPath);
  assert.deepEqual(loadMachineMetricsConfig({ path: symPath }).metrics, {});
  const badCfg = join(dir, 'bad-machine.json');
  writeFileSync(badCfg, JSON.stringify({ metrics: { target: 90 } }), 'utf8');
  const badRes = await runMetricsCommand({ options: { '--repo': ['acme/x'], '--offline': true }, cwd: dir, deps: { stateRoot, machineConfigPath: badCfg } });
  assert.equal(badRes.exitCode, 2);

  // Add WORKFLOW.md in repoDir -> WORKFLOW.md overrides machine.json for repo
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
  by: day
  scope: autopilot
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
  const wfNowMs = Date.parse('2026-11-29T16:00:00Z');
  appendLedgerEntry({
    stateRoot,
    repoKey: 'ishaan/my-service',
    now: () => Date.parse('2026-11-29T14:00:00Z'),
    entry: { event: 'tick', issue: 77, prNumber: 88, mergeAction: 'merge-squash', executed: true },
  });

  // 1. Offline run honors WORKFLOW.md over machine.json and synthesizes PR #88 from local ledger
  const offlineRes = await runMetricsCommand({
    options: { '--offline': true, '--json': true },
    cwd: repoDir,
    deps: { stateRoot, machineConfigPath: cfgPath, now: () => wfNowMs },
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
    deps: { stateRoot, machineConfigPath: cfgPath, now: () => wfNowMs, ghApi: async () => { throw new Error('network offline'); } },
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
    deps: { stateRoot, now: () => wfNowMs, ghApi: async () => { throw new Error('gh not signed in'); } },
  });
  assert.equal(bothFail.exitCode, 1);
  assert.match(bothFail.stderr, /gh auth login/);

  // 4. Empty repo (0 Autopilot PRs) returns clean exit 0 with tidy table via runPdd DI
  const stdout = sink(), stderr = sink();
  const emptyCode = await runPdd(
    ['metrics', '--repo', 'someone/empty-repo', '--tz', 'UTC', '--day-start', '00:00', '--days', '3'],
    {
      stdout,
      stderr,
      cwd: dir,
      metricsPorts: {
        stateRoot,
        now: () => wfNowMs,
        ghApi: async ({ path }) => (path === 'graphql'
          ? {
            data: {
              repository: {
                issues: { totalCount: 0, pageInfo: { hasNextPage: false, endCursor: null }, nodes: [] },
                closedIssues: { pageInfo: { hasNextPage: false, endCursor: null }, nodes: [] },
                pullRequests: { pageInfo: { hasNextPage: false, endCursor: null }, nodes: [] },
              },
            },
          }
          : []),
      },
    },
  );
  assert.equal(emptyCode, 0, stderr.text);
  assert.match(stdout.text, /PDD Metrics · someone\/empty-repo · Sun, Nov 29 \(00:00-00:00 UTC\) · Open now: 0/);
  assert.match(stdout.text, /Window\s+Pool\s+Taken\(%P\)\s+PRs\(%T\)\s+Merged\(%T\)\s+In Review\s+Regressions/);
  assert.match(stdout.text, /Total\s+0\s+0 \(n\/a\)/);
});

test('workflow-loader validates optional metrics config block strictly including days/weeks/by/scope', () => {
  const base = {
    mode: 'observe', base: 'main', label: 'pdd:autopilot', max_concurrent: 2, max_turns: 20,
    timeout_minutes: 30, max_cost_usd: 10, max_repair_rounds: 2, merge_strategy: 'squash',
    protected_paths: ['WORKFLOW.md'],
    providers: {
      default: 'codex',
      codex: { family: 'openai', cmd: ['codex'], read_only_cmd: ['codex'], prompt_via: 'stdin', account_pool: 'codex' },
    },
  };
  const ok = validateWorkflowConfig({ ...base, metrics: { timezone: 'UTC', day_start: '09:00', window: '4w', days: 14, weeks: 4, by: 'week', scope: 'all' } });
  assert.deepEqual(ok.metrics, { timezone: 'UTC', day_start: '09:00', window: '4w', days: 14, weeks: 4, by: 'week', scope: 'all' });
  assert.equal(Object.isFrozen(ok.metrics), true);
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { timezone: 'Bad/Zone' } }), err => err.field === 'metrics.timezone');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { day_start: '25:00' } }), err => err.field === 'metrics.day_start');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { window: '999d' } }), err => err.field === 'metrics.window');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { by: 'month' } }), err => err.field === 'metrics.by');
  assert.throws(() => validateWorkflowConfig({ ...base, metrics: { scope: 'org' } }), err => err.field === 'metrics.scope');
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

test('out-of-scope first-class bucket renders conditional Out of Scope column, eligible PR rate, and zero targets', async t => {
  const nowMs = Date.parse('2026-11-29T18:00:00Z');
  const windowSpec = resolveTimeWindow({ nowMs, tz: 'UTC', dayStart: '00:00', window: '48h' });

  // 1. Single repo: out-of-scope lands in outOfScope (not other), excluded from eligible denominator & Taken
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
        { event: 'tick', at: '2026-11-20T00:00:00Z', issue: 9, status: 'out-of-scope' },
      ],
    }],
  });
  assert.equal(single.runs.total, 8);
  assert.equal(single.runs.outOfScope, 3);
  assert.equal(single.runs.other, 1);
  assert.equal(single.runs.eligible, 5);
  assert.equal(single.runs.prOpened, 2);
  assert.equal(single.runs.prRateEligiblePct, 40);
  assert.equal(single.totals.outOfScope, 3);
  assert.equal(single.totals.taken, 5);

  // 2. Zero eligible runs (only out-of-scope ticks) -> prRateEligiblePct is null, Out of Scope column appears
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
  assert.equal(zeroEligible.runs.eligible, 0);
  assert.equal(zeroEligible.runs.prRateEligiblePct, null);
  const zeroText = formatMetricsText(zeroEligible);
  const zeroMd = formatMetricsMarkdown(zeroEligible);
  assert.match(zeroText, /Out of Scope/);
  assert.match(zeroText, /3 runs · 0 eligible/);
  assert.match(zeroText, /out-of-scope=3/);
  assert.match(zeroText, /PR rate \(eligible\):\s+n\/a \(0\/0\)/);
  assert.doesNotMatch(zeroText, /other=/);
  assert.match(zeroMd, /\| Out of Scope \|/);
  assert.match(zeroMd, /\*\*Runs \(3, 0 eligible · PR rate n\/a \(0\/0\)\):\*\*/);
  assert.match(zeroMd, /3 out-of-scope/);

  // 3. End-to-end CLI (--json, text, --markdown) with real appended ledger entries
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
  assert.equal(parsed.runs.prRateEligiblePct, 50);
  assert.match(textRes.stdout, /Out of Scope/);
  assert.match(textRes.stdout, /4 runs · 2 eligible/);
  assert.match(textRes.stdout, /out-of-scope=2/);
  assert.match(textRes.stdout, /PR rate \(eligible\):\s+50\.0% \(1\/2\)/);
  assert.match(mdRes.stdout, /\| Out of Scope \|/);
  assert.match(mdRes.stdout, /2 out-of-scope/);

  for (const out of [jsonRes.stdout, textRes.stdout, mdRes.stdout]) {
    assert.doesNotMatch(out, /\btarget\b|>= ?(?:85|90|95)%/i);
  }
});
