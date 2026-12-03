# Autopilot metrics model

Own `src/cli/metrics-model.mjs`. Pure zero-I/O calculation and formatting for multi-window PDD metrics (issue pool, taken rate, PR creation, merge conversion, in-review backlog, post-merge regressions, local ledger run outcomes, and custom-timezone daily/weekly bucketing). Never emit targets, pass/fail thresholds, or hardcoded repository names.

## Domain decisions

- **Input validation (`MetricsInputError`, `exitCode: 2`).**
  - `validateTimezone(tz)`: reject empty, non-string, control-char, or unknown IANA timezones (`invalid_timezone`).
  - `parseDayStart(value)`: accept only 24-hour `HH:MM` (`00:00`..`23:59`, `invalid_day_start`).
  - `parsePositiveIntOption(value, flagName, min, max, code)`: accept strict integers in `[min, max]` (`--days`: `1..365`, `invalid_days`; `--weeks`: `1..52`, `invalid_weeks`).
  - `parseGroupBy(value)`: accept `'day'` or `'week'` case-insensitively (`invalid_group_by`).
  - `parseScope(value)`: accept `'autopilot'` or `'all'` case-insensitively (`invalid_scope`).
  - Window specs (`--window`): accept `today`, `yesterday`, `<N>h` (`1..8760`), `<N>d` (`1..365`), or `<N>w` (`1..52`) (`invalid_window`).
  - Conflicts: allow at most one range selector among `--window`, `--days`, `--weeks`, and `--since`/`--until` (`conflicting_window`); reject `--until` without `--since` (`missing_since`), `since >= until` (`invalid_window_range`), and `--json` combined with `--markdown` (`conflicting_format`).
- **DST-safe local wall-clock math.** Convert timestamps using `Intl.DateTimeFormat` (`hourCycle: 'h23'`, normalizing hour `24` to `0`). `localWallToUtcMs(y, m, d, hour, minute, tz)` solves exact UTC ms via fixed-point offset refinement: on fall-back overlap it selects the earlier occurrence; on spring-forward nonexistent wall times it snaps to the earliest valid post-gap instant (`(localDate, localTime) >= (y, m, d, hour, minute)`) so `bucketDayForMs` and daily/weekly `[startMs, endMs)` intervals form an exact monotonic partition across every DST boundary. Every timestamp belongs to one metrics day `bucketDayForMs(ms, tz, dayStart)`: if local `(hour, minute)` is before `dayStart`, shift the calendar date back one day. `weekStartForBucketDay(bucketDay)` returns the Monday (`Mon..Sun`) of that metrics calendar week.
- **Deterministic display helpers.**
  - `formatDayBoundaryLabel(dayStart)`: returns `00:00-00:00` for `00:00`, `<H>am-<H>am` (`1..11`), `12pm-12pm` (`12`), `<H-12>pm-<H-12>pm` (`13..23`) when minutes are `00`, and `HH:MM-HH:MM` otherwise.
  - `shortTimezoneLabel(tz)`: maps `UTC`/`Etc/UTC`/`Etc/GMT`/`GMT` -> `UTC`, `America/Los_Angeles`/`US/Pacific` -> `PT`, `America/Denver`/`US/Mountain` -> `MT`, `America/Chicago`/`US/Central` -> `CT`, `America/New_York`/`US/Eastern` -> `ET`, and returns the exact IANA string for all other zones.
  - Day labels render as `Sat Nov 28` (no comma); header date renders as `Wed, Dec 2`; weekly labels render as `Nov 23-29` (same month) or `Nov 30-Dec 6` (cross month/year).
- **Window resolution (`resolveTimeWindow`).**
  - Resolves `groupBy`: explicit `groupBy` if given, else `'week'` when `weeks` or `<N>w` is specified, else `'day'`.
  - Default range when none of `window`/`days`/`weeks`/`since`/`until` is provided: `4w` when `groupBy === 'week'`, else `7d`.
  - `today`: `[startOf(bucketDay(now)), now]`, `inclusiveEnd: true`.
  - `yesterday`: `[startOf(bucketDay(now) - 1d), startOf(bucketDay(now)))`, `inclusiveEnd: false` (exact completed local day-start cycle, 23h/24h/25h across DST).
  - `<N>h`: `[now - N * 3600_000, now]`, `inclusiveEnd: true`.
  - `<N>d` or `--days N`: `[startOf(bucketDay(now) - (N - 1)d), now]`, `inclusiveEnd: true` (exact `N` day-start-aligned buckets ending with today's active bucket).
  - `<N>w` or `--weeks N`: `[startOf(mondayOf(bucketDay(now)) - (N - 1) * 7d), now]`, `inclusiveEnd: true` (exact `N` Mon–Sun week-aligned buckets aligned to `dayStart` in `tz`, 167h/168h/169h across DST).
  - Custom `--since` / `--until`: accepts ISO-8601 with explicit offset/`Z` or local `YYYY-MM-DD` anchored at `dayStart` in `tz`; `--until` defaults to `now`; `inclusiveEnd` is `false` when explicit `--until` is supplied (half-open `[sinceMs, untilMs)`) and `true` when `--until` defaults to `now`.
  - Emits chronological half-open `buckets` (`day` buckets capped at 366, and when `groupBy === 'week'` Mon–Sun `weekBuckets` capped at 54 covering `[sinceMs, untilMs)`).
- **PR scope and Autopilot PR identification.**
  - Under `scope: 'autopilot'` (default), a PR matches via `isAutopilotPr` when at least one signal holds: (1) its number appears in the repository's local Autopilot ledger (`event === 'tick'`, positive integer `prNumber`), (2) `headRef` matches `/^pdd\/(?:[^/]+\/)?issue-\d+(?:[-/].*)?$/i`, (3) `body` contains both `/^- \*\*Break-It:\*\*/m` and `/^- \*\*Blind Review:\*\*/m`, or (4) its labels include the configured Autopilot label (default `pdd:autopilot`).
  - Under `scope: 'all'`, every deduplicated PR with a positive integer number is included.
- **Post-merge regression detection.** A merged PR is marked `reverted: true` (counted in `reverted` / `regressions`) when at least one confirmed signal holds: (1) a default-branch commit contains `This reverts (?:merge )?commit <sha>` matching `mergeCommitSha` (7..40 hex prefix), (2) a default-branch commit first line matches `Revert ... (#<prNumber>)`, (3) a local `investigate` ledger entry reports `tripped: true` referencing that PR number or merge SHA, or (4) a linked closing issue (`closingIssuesReferences`) has a `REOPENED_EVENT` timestamp strictly after `mergedAt`.
- **Exact historical issue Pool.** When a repository supplies `issues` (`Array<{ number, state, createdAt, closedAt }>` deduplicated by `number`), compute `pool` for any interval `[startMs, endMs)` as the exact count of unique issues where `createdAt < endMs` AND (`state === 'OPEN'` OR `closedAt === null` OR `closedAt >= startMs`). For weekly buckets and the aggregate total row, evaluate directly on the bucket/window interval clamped to `[sinceMs, untilMs]` so issues open across multiple days are never double-counted. When issue history is absent (e.g. `--offline`), `pool` is `null`.
- **Cohort, Taken, and local ledger run outcomes (`classifyLedgerRun`).**
  - Primary cohort: matched PRs with `createdAt` in `[sinceMs, untilMs]` (`< untilMs` when `!inclusiveEnd`). Disjoint partition: `opened === merged + open + closedUnmerged`, `decided = merged + closedUnmerged`, `inReview = open`, `reverted <= merged`, `regressions = reverted`, `cleanMerged = merged - reverted`. Also track `mergedInWindow` (matched PRs whose `mergedAt` falls in the window) and `openIssues` (current open issue count when available, else `null`).
  - Summarize `event === 'tick'` ledger entries in the window (trimmed case-insensitive `status`, falling back to `outcome`, excluding `idle`/`skipped`) into disjoint buckets at aggregate, per-repo, and per-window granularity: `prOpened` (positive integer `prNumber` with `stage !== 'land'`), `outOfScope` (`out-of-scope` or `out_of_scope`), `alreadyFixed` (`already-fixed`), `needsPerson` (`needs-person`), `verifyHold` (`review-before-exec-hold`), `repairExhausted` (`repair-exhausted`), `failed` (`failed`, `land-failed`, `land-verify-failed`), and `other`. Maintain `total = sum(8 buckets)`, `eligible = total - outOfScope`, and `prRateEligiblePct = eligible > 0 ? round1(prOpened / eligible * 100) : null`. Keep `ledgerAvailable` explicit on aggregate `runs`.
  - Compute `taken = Math.max(opened, runs.prOpened) + (runs.eligible - runs.prOpened)` on every daily bucket, weekly bucket, repo row, and aggregate total so out-of-scope runs are excluded from `taken`, `opened <= taken`, `merged <= opened <= taken`, and when no local ledger is present `taken === opened`.
  - Rates rounded to 1 decimal place (`null` when denominator is `0` or `null`): `takenPctOfPool = pool > 0 ? round1(taken / pool * 100) : null`, `prRateTakenPct = taken > 0 ? round1(opened / taken * 100) : null`, `mergeRateTakenPct = taken > 0 ? round1(merged / taken * 100) : null`, `mergeRateDecidedPct = decided > 0 ? round1(merged / decided * 100) : null`, `mergeRateOpenedPct = opened > 0 ? round1(merged / opened * 100) : null`, `regressionRatePct = merged > 0 ? round1(reverted / merged * 100) : null`.
- **Formatters.** Render deterministic plain terminal text (`formatMetricsText(report, { details = false })`), clean Markdown (`formatMetricsMarkdown(report, { details = false })`), and structured `pdd.metrics.v1` JSON without any target rows or threshold labels.
  - Header: `PDD Metrics · <repos> · <Wed, Dec 2> (<boundary> <tzLabel>)[ · all PRs][ · Open now: N]`.
  - Main chronological table columns: `Window`, `Pool`, `Taken(%P)`, `PRs(%T)`, `Merged(%T)`, `In Review`, `Regressions`, plus conditional `Out of Scope` column whenever any window or total has `outOfScope > 0`. Append a `Total` row when `windows.length > 1`.
  - Render `By Repository` table with the same columns when `byRepo.length > 1`.
  - When `runs.ledgerAvailable` is true, render compact `Run Outcomes` with `out-of-scope`, `eligible`, and `PR rate (eligible)`.
  - Render compact notes for `Closed unmerged` (when `> 0`) and regressed PRs (when `reverted > 0`); render full PR list when `details === true`.

## Public contract

- `MetricsInputError` — `Error` subclass with `code` and `exitCode: 2`.
- `METRICS_SCHEMA = 'pdd.metrics.v1'`
- `validateTimezone(tz) -> string`
- `parseDayStart(value) -> { hour: number, minute: number, text: string }`
- `parsePositiveIntOption(value, flagName, min, max, code) -> number`
- `parseGroupBy(value) -> 'day' | 'week'`
- `parseScope(value) -> 'autopilot' | 'all'`
- `formatDayBoundaryLabel(dayStart) -> string`
- `shortTimezoneLabel(tz) -> string`
- `localWallToUtcMs(year, month, day, hour, minute, timeZone) -> number`
- `bucketDayForMs(utcMs, timeZone, dayStart) -> { year: number, month: number, day: number, isoDate: string }`
- `weekStartForBucketDay(bucketDay) -> { year: number, month: number, day: number, isoDate: string }`
- `resolveTimeWindow({ nowMs, tz, dayStart, window, days, weeks, groupBy, since, until }) -> WindowSpec`
- `isAutopilotPr(pr, { ledgerPrNumbers, autopilotLabel }) -> { match: boolean, signals: string[] }`
- `classifyLedgerRun(entry) -> 'prOpened' | 'outOfScope' | 'alreadyFixed' | 'needsPerson' | 'verifyHold' | 'repairExhausted' | 'failed' | 'other' | null`
- `calculateMetricsReport({ repos, windowSpec, nowMs, scope }) -> MetricsReport` (`schema`, `generatedAt`, `repos`, `scope`, `window`, `openIssues`, `totals`, `byRepo`, `windows`, `daily`, `runs`, `prs`, `sources`)
- `formatMetricsText(report, { details }?) -> string`
- `formatMetricsMarkdown(report, { details }?) -> string`

## Dependencies

- Node standard runtime (`Intl.DateTimeFormat`, `Date`) only; zero filesystem or network I/O.
