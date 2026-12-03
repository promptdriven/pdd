import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import {
  bucketDayForMs,
  calculateMetricsReport,
  formatMetricsMarkdown,
  formatMetricsText,
  localWallToUtcMs,
  resolveTimeWindow,
} from '../src/cli/metrics-model.mjs';

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6D2B79F5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const TIMEZONES = ['UTC', 'America/Los_Angeles', 'America/New_York', 'Europe/London', 'Asia/Kolkata', 'Australia/Sydney'];
const DAY_STARTS = ['00:00', '02:30', '06:00', '09:00', '17:45', '23:59'];
const DST_DATES = [
  [2026, 3, 7], [2026, 3, 8], [2026, 3, 9],
  [2026, 10, 31], [2026, 11, 1], [2026, 11, 2],
  [2026, 12, 31], [2027, 1, 1],
];

test('formal grid: localWallToUtcMs and weekly buckets are strictly monotonic across DST transitions and day-start boundaries', t => {
  let checks = 0;
  for (const tz of TIMEZONES) {
    for (const ds of DAY_STARTS) {
      const [h, m] = ds.split(':').map(Number);
      let prevMs = Number.NEGATIVE_INFINITY;
      for (const [y, mo, d] of DST_DATES) {
        const ms = localWallToUtcMs(y, mo, d, h, m, tz);
        assert.ok(Number.isFinite(ms), `${tz} ${ds} ${y}-${mo}-${d} finite`);
        assert.ok(ms > prevMs, `${tz} ${ds} ${y}-${mo}-${d} monotonic (${ms} > ${prevMs})`);
        prevMs = ms;
        checks += 1;
      }
      for (let day = 1; day <= 31; day += 1) {
        const a = localWallToUtcMs(2026, 3, day, h, m, tz);
        const nextDate = new Date(Date.UTC(2026, 2, day + 1));
        const b = localWallToUtcMs(nextDate.getUTCFullYear(), nextDate.getUTCMonth() + 1, nextDate.getUTCDate(), h, m, tz);
        const hours = (b - a) / 3_600_000;
        assert.ok(hours >= 22 && hours <= 26, `${tz} ${ds} day ${day} span=${hours}h`);
        const dayA = bucketDayForMs(a, tz, ds).isoDate;
        const dayBeforeB = bucketDayForMs(b - 1000, tz, ds).isoDate;
        const dayAtB = bucketDayForMs(b, tz, ds).isoDate;
        assert.equal(dayBeforeB, dayA, `${tz} ${ds} 1s before end stays in day ${dayA}`);
        assert.notEqual(dayAtB, dayA, `${tz} ${ds} exact start rolls into next day`);
        checks += 1;
      }
      // Verify 4-week partition across DST spring-forward (March) and fall-back (November)
      for (const probe of ['2026-03-20T18:00:00Z', '2026-11-15T18:00:00Z']) {
        const wSpec = resolveTimeWindow({ nowMs: Date.parse(probe), tz, dayStart: ds, weeks: 4 });
        assert.equal(wSpec.weekBuckets.length, 4, `${tz} ${ds} ${probe} exact 4 weeks`);
        for (let i = 0; i < wSpec.weekBuckets.length; i += 1) {
          const wb = wSpec.weekBuckets[i];
          const wh = (wb.endMs - wb.startMs) / 3_600_000;
          assert.ok(wh >= 166 && wh <= 170, `${tz} ${ds} week span=${wh}h`);
          if (i > 0) assert.equal(wb.startMs, wSpec.weekBuckets[i - 1].endMs, `${tz} ${ds} contiguous weeks`);
          checks += 1;
        }
      }
    }
  }
  t.diagnostic(`bounds: ${checks} DST/timezone/day-start/weekly grid checks`);
});

test('formal PRNG (250 worlds): daily + weekly conservation laws, historical Pool bounds, taken/rate bounds, and zero-target invariant hold', t => {
  const rng = mulberry32(20261202);
  const pick = arr => arr[Math.floor(rng() * arr.length)];
  const int = (min, max) => min + Math.floor(rng() * (max - min + 1));
  const FORBIDDEN_THRESHOLD_RE = /\btarget\b|>= ?(?:85|90|95)%/i;

  for (let world = 0; world < 250; world += 1) {
    const tz = pick(TIMEZONES);
    const dayStart = pick(DAY_STARTS);
    const nowMs = Date.parse('2026-01-01T00:00:00Z') + int(0, 360 * 86_400) * 1000;
    const mode = pick(['today', 'yesterday', '24h', 'days7', 'days14', 'weeks3', 'byWeek']);
    const req = mode === 'days7' ? { days: 7 }
      : (mode === 'days14' ? { days: 14 }
        : (mode === 'weeks3' ? { weeks: 3 }
          : (mode === 'byWeek' ? { window: '21d', groupBy: 'week' } : { window: mode })));
    const windowSpec = resolveTimeWindow({ nowMs, tz, dayStart, ...req });
    const scope = pick(['autopilot', 'all']);
    assert.ok(windowSpec.sinceMs <= windowSpec.untilMs);
    assert.ok(windowSpec.buckets.length >= 1);

    const repoCount = int(1, 3);
    const repos = [];
    for (let rIdx = 0; rIdx < repoCount; rIdx += 1) {
      const repoName = `org${world % 7}/repo-${rIdx}`;
      const prCount = int(0, 12);
      const issueCount = int(0, 15);
      const prs = [];
      const issues = [];
      const commits = [];
      const span = Math.max(3_600_000, windowSpec.untilMs - windowSpec.sinceMs);
      for (let k = 1; k <= issueCount; k += 1) {
        const createdMs = windowSpec.sinceMs - Math.floor(span * 0.5) + Math.floor(rng() * span * 1.6);
        const isOpen = rng() < 0.5;
        const closedAt = isOpen ? null : new Date(createdMs + int(60, Math.floor(span / 1000) + 120) * 1000).toISOString();
        issues.push({ number: k, state: isOpen ? 'OPEN' : 'CLOSED', createdAt: new Date(createdMs).toISOString(), closedAt });
      }
      for (let p = 1; p <= prCount; p += 1) {
        const isAp = rng() < 0.75;
        const createdMs = windowSpec.sinceMs - Math.floor(span * 0.25) + Math.floor(rng() * span * 1.4);
        const stateRoll = rng();
        const state = stateRoll < 0.45 ? 'MERGED' : (stateRoll < 0.8 ? 'OPEN' : 'CLOSED');
        const sha = `a${String(world).padStart(3, '0')}${String(rIdx)}${String(p).padStart(4, '0')}beef`;
        const mergedMs = createdMs + int(60, 3600) * 1000;
        const mergedAt = state === 'MERGED' ? new Date(mergedMs).toISOString() : null;
        const closedAt = state === 'CLOSED' ? new Date(createdMs + int(60, 3600) * 1000).toISOString() : mergedAt;
        const reopenedAfter = state === 'MERGED' && rng() < 0.12;
        prs.push({
          number: p, title: `PR #${p}`, state,
          headRefName: isAp ? `pdd/issue-${p}` : `human/branch-${p}`,
          createdAt: new Date(createdMs).toISOString(), mergedAt, closedAt,
          mergeCommitSha: state === 'MERGED' ? sha : null,
          html_url: `https://github.com/${repoName}/pull/${p}`,
          closingIssuesReferences: reopenedAfter ? { nodes: [{ number: p, timelineItems: { nodes: [{ createdAt: new Date(mergedMs + 120_000).toISOString() }] } }] } : { nodes: [] },
        });
        if (state === 'MERGED' && rng() < 0.15) {
          commits.push({ message: rng() < 0.5 ? `Revert "PR #${p}" (#${p})` : `Revert\n\nThis reverts commit ${sha}.` });
        }
      }
      repos.push({ repo: repoName, openIssues: issues.filter(i => i.state === 'OPEN').length, issues, ledgerAvailable: rng() < 0.5, githubStatus: 'live', ledgerEntries: [], prs, commits });
    }

    const report = calculateMetricsReport({ repos, windowSpec, nowMs, scope });
    const tot = report.totals;

    // Conservation laws on totals
    assert.equal(tot.opened, tot.merged + tot.open + tot.closedUnmerged, `world ${world}: opened partition`);
    assert.equal(tot.decided, tot.merged + tot.closedUnmerged, `world ${world}: decided partition`);
    assert.equal(tot.inReview, tot.open, `world ${world}: inReview === open`);
    assert.equal(tot.regressions, tot.reverted, `world ${world}: regressions === reverted`);
    assert.ok(tot.reverted >= 0 && tot.reverted <= tot.merged, `world ${world}: reverted <= merged`);
    assert.equal(tot.cleanMerged, tot.merged - tot.reverted, `world ${world}: cleanMerged`);
    assert.ok(tot.taken >= tot.opened, `world ${world}: taken >= opened`);
    assert.equal(report.prs.length, tot.opened, `world ${world}: pr list matches opened`);

    // Historical Pool bounds: union pool >= max(bucket pool) and <= sum(bucket pool)
    const maxWinPool = Math.max(0, ...report.windows.map(w => w.pool ?? 0));
    const sumWinPool = report.windows.reduce((s, w) => s + (w.pool ?? 0), 0);
    assert.ok(tot.pool >= maxWinPool && tot.pool <= sumWinPool, `world ${world}: union pool ${tot.pool} in [${maxWinPool}, ${sumWinPool}]`);

    // Conservation across repos
    assert.equal(report.byRepo.reduce((s, r) => s + r.opened, 0), tot.opened, `world ${world}: byRepo opened sum`);
    assert.equal(report.byRepo.reduce((s, r) => s + r.merged, 0), tot.merged, `world ${world}: byRepo merged sum`);
    assert.equal(report.byRepo.reduce((s, r) => s + r.reverted, 0), tot.reverted, `world ${world}: byRepo reverted sum`);
    assert.equal(report.byRepo.reduce((s, r) => s + (r.pool ?? 0), 0), tot.pool, `world ${world}: byRepo pool sum`);

    // Conservation across active windows (daily or weekly) AND daily buckets
    for (const rows of [report.windows, report.daily]) {
      assert.equal(rows.reduce((s, d) => s + d.opened, 0), tot.opened, `world ${world}: windows opened sum`);
      assert.equal(rows.reduce((s, d) => s + d.merged, 0), tot.merged, `world ${world}: windows merged sum`);
      assert.equal(rows.reduce((s, d) => s + d.open, 0), tot.open, `world ${world}: windows open sum`);
      assert.equal(rows.reduce((s, d) => s + d.closedUnmerged, 0), tot.closedUnmerged, `world ${world}: windows closed sum`);
      assert.equal(rows.reduce((s, d) => s + d.reverted, 0), tot.reverted, `world ${world}: windows reverted sum`);
      assert.equal(rows.reduce((s, d) => s + d.mergedInWindow, 0), tot.mergedInWindow, `world ${world}: windows mergedInWindow sum`);
    }

    // Rate nullability and [0, 100] bounds
    if (tot.taken === 0) { assert.equal(tot.prRateTakenPct, null); assert.equal(tot.mergeRateTakenPct, null); }
    else { assert.ok(tot.prRateTakenPct >= 0 && tot.prRateTakenPct <= 100); assert.ok(tot.mergeRateTakenPct >= 0 && tot.mergeRateTakenPct <= 100); }
    if (tot.decided === 0) assert.equal(tot.mergeRateDecidedPct, null);
    else assert.ok(tot.mergeRateDecidedPct >= 0 && tot.mergeRateDecidedPct <= 100);
    if (tot.merged === 0) assert.equal(tot.regressionRatePct, null);
    else assert.ok(tot.regressionRatePct >= 0 && tot.regressionRatePct <= 100);

    // Zero targets invariant across all renderers
    const text = formatMetricsText(report);
    const md = formatMetricsMarkdown(report);
    assert.doesNotMatch(text, FORBIDDEN_THRESHOLD_RE, `world ${world}: no threshold row in text`);
    assert.doesNotMatch(md, FORBIDDEN_THRESHOLD_RE, `world ${world}: no threshold row in markdown`);
    assert.doesNotMatch(JSON.stringify(report), FORBIDDEN_THRESHOLD_RE, `world ${world}: no threshold keys in JSON`);
  }
  t.diagnostic('bounds: 250 randomized multi-repo/DST/daily+weekly/Pool worlds checked against all conservation & zero-target invariants');
});

test('formal PRNG (250 worlds): ledger run bucket conservation, outOfScope eligible-rate exclusion, and rollup sums hold', t => {
  const rng = mulberry32(20261203);
  const pick = arr => arr[Math.floor(rng() * arr.length)];
  const int = (min, max) => min + Math.floor(rng() * (max - min + 1));
  const FORBIDDEN_THRESHOLD_RE = /\btarget\b|>= ?(?:85|90|95)%/i;
  const BUCKET_KEYS = ['prOpened', 'alreadyFixed', 'needsPerson', 'verifyHold', 'repairExhausted', 'failed', 'outOfScope', 'other'];
  const LEDGER_KINDS = [
    'prOpened', 'out-of-scope', 'out_of_scope', 'outcome-oos', 'already-fixed', 'needs-person',
    'review-before-exec-hold', 'repair-exhausted', 'failed', 'land-failed', 'cross-repo', 'duplicate',
    'idle', 'skipped', 'tick-parallel',
  ];

  const assertRunInvariants = (r, label) => {
    const sumAll = BUCKET_KEYS.reduce((s, k) => s + r[k], 0);
    assert.equal(r.total, sumAll, `${label}: total equals sum of all 8 buckets`);
    assert.equal(r.eligible, r.total - r.outOfScope, `${label}: eligible excludes outOfScope`);
    assert.ok(r.outOfScope >= 0 && r.outOfScope <= r.total, `${label}: outOfScope bounds`);
    assert.ok(r.eligible >= 0 && r.eligible <= r.total, `${label}: eligible bounds`);
    assert.ok(r.prOpened >= 0 && r.prOpened <= r.eligible, `${label}: prOpened <= eligible`);
    if (r.eligible === 0) assert.equal(r.prRateEligiblePct, null, `${label}: null rate on 0 eligible`);
    else {
      assert.ok(r.prRateEligiblePct >= 0 && r.prRateEligiblePct <= 100, `${label}: rate in [0, 100]`);
      assert.equal(r.prRateEligiblePct, Math.round((r.prOpened / r.eligible) * 1000) / 10, `${label}: rounded eligible rate`);
    }
  };

  for (let world = 0; world < 250; world += 1) {
    const nowMs = Date.parse('2026-06-01T00:00:00Z') + int(0, 180 * 86_400) * 1000;
    const windowSpec = resolveTimeWindow({ nowMs, tz: pick(TIMEZONES), dayStart: pick(DAY_STARTS), window: pick(['today', 'yesterday', '24h', '7d', '2w']) });
    const span = Math.max(3_600_000, windowSpec.untilMs - windowSpec.sinceMs);
    const repoCount = int(1, 4);
    const repos = [];

    for (let rIdx = 0; rIdx < repoCount; rIdx += 1) {
      const ledgerAvailable = rng() < 0.85;
      const entryCount = ledgerAvailable ? int(0, 20) : 0;
      const ledgerEntries = [];
      for (let i = 0; i < entryCount; i += 1) {
        const atMs = windowSpec.sinceMs - Math.floor(span * 0.2) + Math.floor(rng() * span * 1.3);
        const at = new Date(atMs).toISOString();
        const kind = pick(LEDGER_KINDS);
        if (kind === 'prOpened') ledgerEntries.push({ event: 'tick', at, issue: i + 1, prNumber: i + 1 });
        else if (kind === 'outcome-oos') ledgerEntries.push({ event: 'tick', at, issue: i + 1, outcome: rng() < 0.5 ? 'out-of-scope' : 'out_of_scope' });
        else if (kind === 'tick-parallel') ledgerEntries.push({ event: 'tick-parallel', at, completed: 2 });
        else ledgerEntries.push({ event: 'tick', at, issue: i + 1, status: kind });
      }
      repos.push({ repo: `org${world % 5}/svc-${rIdx}`, ledgerAvailable, githubStatus: 'live', ledgerEntries, prs: [], commits: [] });
    }

    const report = calculateMetricsReport({ repos, windowSpec, nowMs });
    assertRunInvariants(report.runs, `world ${world} aggregate`);
    for (const repoRow of report.byRepo) assertRunInvariants(repoRow.runs, `world ${world} ${repoRow.repo}`);
    for (const k of ['total', 'eligible', ...BUCKET_KEYS]) {
      assert.equal(report.byRepo.reduce((s, r) => s + r.runs[k], 0), report.runs[k], `world ${world}: rollup sum ${k}`);
    }
    assert.equal(report.windows.reduce((s, w) => s + w.outOfScope, 0), report.runs.outOfScope, `world ${world}: windows outOfScope sum`);

    const text = formatMetricsText(report);
    const md = formatMetricsMarkdown(report);
    const json = JSON.stringify(report);
    if (report.runs.ledgerAvailable) {
      assert.match(text, new RegExp(`out-of-scope=${report.runs.outOfScope}`), `world ${world}: text shows out-of-scope`);
      assert.match(md, new RegExp(`${report.runs.outOfScope} out-of-scope`), `world ${world}: markdown shows out-of-scope`);
    }
    if (report.runs.outOfScope > 0) {
      assert.match(text, /Out of Scope/, `world ${world}: text shows Out of Scope column when > 0`);
      assert.match(md, /\| Out of Scope \|/, `world ${world}: md shows Out of Scope column when > 0`);
    } else {
      assert.doesNotMatch(text, /Out of Scope/, `world ${world}: text hides Out of Scope column when 0`);
    }
    for (const out of [text, md, json]) {
      assert.doesNotMatch(out, FORBIDDEN_THRESHOLD_RE, `world ${world}: zero-target invariant`);
    }
  }
  t.diagnostic('bounds: 250 randomized multi-repo ledger worlds checked against all run/outOfScope conservation & zero-target invariants');
});
