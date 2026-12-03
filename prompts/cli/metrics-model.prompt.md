# Autopilot metrics model

Own `src/cli/metrics-model.mjs`. Pure zero-I/O calculation and formatting for Autopilot PR quality, post-merge revert detection, local ledger run outcomes, and custom-timezone windowing. Never emit targets, pass/fail thresholds, or hardcoded repository names.

## Domain decisions

- **Input validation (`MetricsInputError`, `exitCode: 2`).** Reject unknown/invalid IANA timezones (`validateTimezone`), non-`HH:MM` 24-hour day starts (`parseDayStart`: `00:00`..`23:59`), invalid window specs (`today`, `yesterday`, `1..8760` hours `<N>h`, `1..365` days `<N>d`), invalid `--since`/`--until` timestamps or `since >= until`, `--window` combined with `--since`/`--until`, `--until` without `--since`, and `--json` combined with `--markdown`.
- **DST-safe local wall-clock math.** Convert timestamps using `Intl.DateTimeFormat` (`hourCycle: 'h23'`, normalizing hour `24` to `0`). `localWallToUtcMs(y, m, d, hour, minute, tz)` solves exact UTC ms via fixed-point offset refinement: on fall-back overlap it selects the earlier occurrence; on spring-forward nonexistent wall times it snaps to the earliest valid post-gap instant (`(localDate, localTime) >= (y, m, d, hour, minute)`) so `bucketDayForMs` and daily `[startMs, endMs)` intervals form an exact monotonic partition across every DST boundary. Every timestamp belongs to one metrics day `bucketDayForMs(ms, tz, dayStart)`: if local `(hour, minute)` is before `dayStart`, shift the calendar date back one day.
- **Window resolution (`resolveTimeWindow`).**
  - `today`: `[startOf(bucketDay(now)), now]`.
  - `yesterday`: `[startOf(bucketDay(now) - 1d), startOf(bucketDay(now)))` (exact completed local day-start cycle, 23h/24h/25h across DST).
  - `<N>h`: `[now - N * 3600_000, now]`.
  - `<N>d`: `[localWallToUtcMs(localDate(now) - N days, localTime(now), tz), now]`.
  - Custom `--since` / `--until`: accepts ISO-8601 with explicit offset/`Z` or local `YYYY-MM-DD` anchored at `dayStart` in `tz`; `--until` defaults to `now`.
  - Generates half-open day-start-aligned daily buckets `[startMs, endMs)` covering `[sinceMs, untilMs]` (capped at 366 days).
- **Autopilot PR identification.** A PR is classified as an Autopilot PR when at least one signal holds: (1) its number appears in the repository's local Autopilot ledger (`event === 'tick'`, positive integer `prNumber`), (2) `headRef` matches `/^pdd\/(?:[^/]+\/)?issue-\d+(?:[-/].*)?$/i`, (3) `body` contains both `/^- \*\*Break-It:\*\*/m` and `/^- \*\*Blind Review:\*\*/m`, or (4) its labels include the configured Autopilot label (default `pdd:autopilot`).
- **Post-merge revert detection.** A merged Autopilot PR is marked `reverted: true` when any default-branch commit contains `This reverts (?:merge )?commit <sha>` matching `mergeCommitSha` (7..40 hex prefix), starts with `Revert ... (#<prNumber>)`, or a local `investigate` ledger entry reports `tripped: true` referencing that PR number or merge SHA.
- **Cohort math with explicit denominators (zero targets).**
  - Primary cohort: Autopilot PRs with `createdAt` in `[sinceMs, untilMs)` (inclusive of `untilMs` when `untilMs === nowMs`). Partitioned disjointly so `opened === merged + open + closedUnmerged`, with `decided = merged + closedUnmerged`, `reverted <= merged`, and `cleanMerged = merged - reverted`.
  - Rates rounded to 1 decimal place (`null` when denominator is `0`): `mergeRateDecidedPct = merged / decided * 100`, `mergeRateOpenedPct = merged / opened * 100`, `regressionRatePct = reverted / merged * 100`.
  - Also count `mergedInWindow` (Autopilot PRs whose `mergedAt` falls in the window) and `openIssues` (current open issue count when available, else `null`).
- **Local ledger run outcomes (`classifyLedgerRun`).** Summarize `event === 'tick'` entries in the window (reading trimmed, case-insensitive `status`, falling back to `outcome` when `status` is missing or blank, and excluding `idle`/`skipped`) into disjoint buckets: `prOpened` (positive integer `prNumber` with `stage !== 'land'`), `outOfScope` (`out-of-scope` or `out_of_scope`), `alreadyFixed` (`already-fixed`), `needsPerson` (`needs-person`), `verifyHold` (`review-before-exec-hold`), `repairExhausted` (`repair-exhausted`), `failed` (`failed`, `land-failed`, `land-verify-failed`), and `other` (all remaining tick outcomes). On both aggregate `runs` and each `byRepo[].runs`, maintain `total = prOpened + alreadyFixed + needsPerson + verifyHold + repairExhausted + failed + outOfScope + other`, `eligible = total - outOfScope`, and `prRateEligiblePct = eligible > 0 ? round1(prOpened / eligible * 100) : null` (`null` when `eligible === 0`). Keep `ledgerAvailable` explicit on aggregate `runs` so missing local ledgers never masquerade as zero runs.
- **Formatters.** Render deterministic plain terminal text (`formatMetricsText`), clean Discord/PR Markdown (`formatMetricsMarkdown`), and structured `pdd.metrics.v1` JSON without any target rows or threshold labels. When `runs.ledgerAvailable` is true, render `out-of-scope` as a first-class count alongside `pr-opened`, `already-fixed`, `needs-person`, `verify-hold`, `repair-exhausted`, `failed` (plus conditional `other` when non-zero), together with the `eligible` run count and `PR rate` over eligible runs (`n/a (0/0)` when `eligible === 0`).

## Public contract

- `MetricsInputError` — `Error` subclass with `code` and `exitCode: 2`.
- `METRICS_SCHEMA = 'pdd.metrics.v1'`
- `validateTimezone(tz) -> string`
- `parseDayStart(value) -> { hour: number, minute: number, text: string }`
- `localWallToUtcMs(year, month, day, hour, minute, timeZone) -> number`
- `bucketDayForMs(utcMs, timeZone, dayStart) -> { year: number, month: number, day: number, isoDate: string }`
- `resolveTimeWindow({ nowMs, tz, dayStart, window, since, until }) -> WindowSpec`
- `isAutopilotPr(pr, { ledgerPrNumbers, autopilotLabel }) -> { match: boolean, signals: string[] }`
- `classifyLedgerRun(entry) -> 'prOpened' | 'outOfScope' | 'alreadyFixed' | 'needsPerson' | 'verifyHold' | 'repairExhausted' | 'failed' | 'other' | null`
- `calculateMetricsReport({ repos, windowSpec, nowMs }) -> MetricsReport` (`schema`, `generatedAt`, `window`, `totals`, `byRepo`, `daily`, `runs`, `prs`, `sources`)
- `formatMetricsText(report) -> string`
- `formatMetricsMarkdown(report) -> string`

## Dependencies

- Node standard runtime (`Intl.DateTimeFormat`, `Date`) only; zero filesystem or network I/O.
