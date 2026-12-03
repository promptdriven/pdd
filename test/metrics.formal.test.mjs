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

test('formal grid: localWallToUtcMs is strictly monotonic across DST transitions and day-start boundaries', t => {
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
      // Every consecutive day span is strictly between 22h and 26h.
      for (let day = 1; day <= 31; day += 1) {
        const a = localWallToUtcMs(2026, 3, day, h, m, tz);
        const nextDate = new Date(Date.UTC(2026, 2, day + 1));
        const b = localWallToUtcMs(nextDate.getUTCFullYear(), nextDate.getUTCMonth() + 1, nextDate.getUTCDate(), h, m, tz);
        const hours = (b - a) / 3_600_000;
        assert.ok(hours >= 22 && hours <= 26, `${tz} ${ds} day ${day} span=${hours}h`);
        // Exact bijection: 1s before boundary stays in current day, exact boundary rolls into next day (even across DST gaps!).
        const dayA = bucketDayForMs(a, tz, ds).isoDate;
        const dayBeforeB = bucketDayForMs(b - 1000, tz, ds).isoDate;
        const dayAtB = bucketDayForMs(b, tz, ds).isoDate;
        assert.equal(dayBeforeB, dayA, `${tz} ${ds} 1s before end stays in day ${dayA}`);
        assert.notEqual(dayAtB, dayA, `${tz} ${ds} exact start rolls into next day`);
        checks += 1;
      }
    }
  }
  t.diagnostic(`bounds: ${checks} DST/timezone/day-start grid checks`);
});

test('formal PRNG (250 worlds): conservation laws, denominator bounds, and zero-target invariant hold across all generated repos', t => {
  const rng = mulberry32(20261129);
  const pick = arr => arr[Math.floor(rng() * arr.length)];
  const int = (min, max) => min + Math.floor(rng() * (max - min + 1));
  const FORBIDDEN_THRESHOLD_RE = /\btarget\b|>= ?(?:85|90|95)%/i;

  for (let world = 0; world < 250; world += 1) {
    const tz = pick(TIMEZONES);
    const dayStart = pick(DAY_STARTS);
    const nowMs = Date.parse('2026-01-01T00:00:00Z') + int(0, 360 * 86_400) * 1000;
    const windowOpt = pick(['today', 'yesterday', '24h', '48h', '7d', '14d']);
    const windowSpec = resolveTimeWindow({ nowMs, tz, dayStart, window: windowOpt });
    assert.ok(windowSpec.sinceMs <= windowSpec.untilMs);
    assert.ok(windowSpec.buckets.length >= 1);

    const repoCount = int(1, 3);
    const repos = [];
    for (let rIdx = 0; rIdx < repoCount; rIdx += 1) {
      const repoName = `org${world % 7}/repo-${rIdx}`;
      const prCount = int(0, 12);
      const prs = [];
      const commits = [];
      const span = Math.max(3_600_000, windowSpec.untilMs - windowSpec.sinceMs);
      for (let p = 1; p <= prCount; p += 1) {
        const isAp = rng() < 0.75;
        const createdMs = windowSpec.sinceMs - Math.floor(span * 0.25) + Math.floor(rng() * span * 1.4);
        const stateRoll = rng();
        const state = stateRoll < 0.45 ? 'MERGED' : (stateRoll < 0.8 ? 'OPEN' : 'CLOSED');
        const sha = `a${String(world).padStart(3, '0')}${String(rIdx)}${String(p).padStart(4, '0')}beef`;
        const mergedAt = state === 'MERGED' ? new Date(createdMs + int(60, 3600) * 1000).toISOString() : null;
        const closedAt = state === 'CLOSED' ? new Date(createdMs + int(60, 3600) * 1000).toISOString() : mergedAt;
        prs.push({
          number: p,
          title: `PR #${p}`,
          state,
          headRefName: isAp ? `pdd/issue-${p}` : `human/branch-${p}`,
          createdAt: new Date(createdMs).toISOString(),
          mergedAt,
          closedAt,
          mergeCommitSha: state === 'MERGED' ? sha : null,
          html_url: `https://github.com/${repoName}/pull/${p}`,
        });
        if (state === 'MERGED' && rng() < 0.2) {
          commits.push({ message: rng() < 0.5 ? `Revert "PR #${p}" (#${p})` : `Revert\n\nThis reverts commit ${sha}.` });
        }
      }
      repos.push({ repo: repoName, openIssues: int(0, 50), ledgerAvailable: rng() < 0.5, githubStatus: 'live', ledgerEntries: [], prs, commits });
    }

    const report = calculateMetricsReport({ repos, windowSpec, nowMs });
    const tot = report.totals;

    // Conservation laws on totals
    assert.equal(tot.opened, tot.merged + tot.open + tot.closedUnmerged, `world ${world}: opened partition`);
    assert.equal(tot.decided, tot.merged + tot.closedUnmerged, `world ${world}: decided partition`);
    assert.ok(tot.reverted >= 0 && tot.reverted <= tot.merged, `world ${world}: reverted <= merged`);
    assert.equal(tot.cleanMerged, tot.merged - tot.reverted, `world ${world}: cleanMerged`);
    assert.equal(report.prs.length, tot.opened, `world ${world}: pr list matches opened`);

    // Conservation across repos
    assert.equal(report.byRepo.reduce((s, r) => s + r.opened, 0), tot.opened, `world ${world}: byRepo opened sum`);
    assert.equal(report.byRepo.reduce((s, r) => s + r.merged, 0), tot.merged, `world ${world}: byRepo merged sum`);
    assert.equal(report.byRepo.reduce((s, r) => s + r.reverted, 0), tot.reverted, `world ${world}: byRepo reverted sum`);

    // Conservation across daily buckets (every PR lands in exactly one bucket)
    assert.equal(report.daily.reduce((s, d) => s + d.opened, 0), tot.opened, `world ${world}: daily opened sum`);
    assert.equal(report.daily.reduce((s, d) => s + d.merged, 0), tot.merged, `world ${world}: daily merged sum`);
    assert.equal(report.daily.reduce((s, d) => s + d.open, 0), tot.open, `world ${world}: daily open sum`);
    assert.equal(report.daily.reduce((s, d) => s + d.closedUnmerged, 0), tot.closedUnmerged, `world ${world}: daily closed sum`);
    assert.equal(report.daily.reduce((s, d) => s + d.reverted, 0), tot.reverted, `world ${world}: daily reverted sum`);
    assert.equal(report.daily.reduce((s, d) => s + d.mergedInWindow, 0), tot.mergedInWindow, `world ${world}: daily mergedInWindow sum`);

    // Rate nullability and [0, 100] bounds
    if (tot.decided === 0) assert.equal(tot.mergeRateDecidedPct, null);
    else assert.ok(tot.mergeRateDecidedPct >= 0 && tot.mergeRateDecidedPct <= 100);
    if (tot.opened === 0) assert.equal(tot.mergeRateOpenedPct, null);
    else assert.ok(tot.mergeRateOpenedPct >= 0 && tot.mergeRateOpenedPct <= 100);
    if (tot.merged === 0) assert.equal(tot.regressionRatePct, null);
    else assert.ok(tot.regressionRatePct >= 0 && tot.regressionRatePct <= 100);

    // Zero targets invariant across all renderers
    const text = formatMetricsText(report);
    const md = formatMetricsMarkdown(report);
    assert.doesNotMatch(text, FORBIDDEN_THRESHOLD_RE, `world ${world}: no threshold row in text`);
    assert.doesNotMatch(md, FORBIDDEN_THRESHOLD_RE, `world ${world}: no threshold row in markdown`);
    assert.doesNotMatch(JSON.stringify(report), FORBIDDEN_THRESHOLD_RE, `world ${world}: no threshold keys in JSON`);
  }
  t.diagnostic('bounds: 250 randomized multi-repo/DST worlds checked against all conservation & zero-target invariants');
});

test('formal PRNG (250 worlds): ledger run bucket conservation, outOfScope eligible-rate exclusion, and rollup sums hold', t => {
  const rng = mulberry32(20261202);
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
    const windowSpec = resolveTimeWindow({ nowMs, tz: pick(TIMEZONES), dayStart: pick(DAY_STARTS), window: pick(['today', 'yesterday', '24h', '7d']) });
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

    const text = formatMetricsText(report);
    const md = formatMetricsMarkdown(report);
    const json = JSON.stringify(report);
    if (report.runs.ledgerAvailable) {
      assert.match(text, new RegExp(`out-of-scope=${report.runs.outOfScope}`), `world ${world}: text shows out-of-scope`);
      assert.match(md, new RegExp(`${report.runs.outOfScope} out-of-scope`), `world ${world}: markdown shows out-of-scope`);
    }
    for (const out of [text, md, json]) {
      assert.doesNotMatch(out, FORBIDDEN_THRESHOLD_RE, `world ${world}: zero-target invariant`);
    }
  }
  t.diagnostic('bounds: 250 randomized multi-repo ledger worlds checked against all run/outOfScope conservation & zero-target invariants');
});
