# Autopilot metrics model

Provides pure, zero-I/O window calculation, Autopilot PR classification, revert detection, cohort aggregation, and deterministic formatting for `pdd metrics`. Guarantees DST-safe daily bucketing and explicit denominators without emitting targets, pass/fail thresholds, or hardcoded repository names.

## Dependencies

None. Uses Node standard runtime (`Intl.DateTimeFormat`, `Date`) only, with zero filesystem or network I/O.

## Domain decisions

```mermaid
flowchart TD
  In["Window and repo inputs"] --> Val["Validate inputs"]
  Val -->|Invalid| Err["Throw input error"]
  Val -->|Valid| Win["Resolve DST-safe window and buckets"]
  Win --> Cls["Classify PRs and detect reverts"]
  Cls --> Agg["Aggregate cohort, rates, and runs"]
  Agg --> Fmt["Format text, Markdown, or JSON"]
```

### Input validation

- Never emit targets, pass/fail thresholds, or hardcoded repository names.
- Throw `MetricsInputError` (`exitCode: 2`, with `code`) on invalid inputs:
  - Unknown/invalid IANA timezone (`validateTimezone`) or non-`HH:MM` 24-hour day start outside `00:00`..`23:59` (`parseDayStart`).
  - Invalid window spec (only `today`, `yesterday`, `<N>h` for `1..8760`, `<N>d` for `1..365`).
  - Invalid `--since`/`--until`, `since` at or after `until`, `--window` with `--since`/`--until`, `--until` without `--since`, or `--json` with `--markdown`.

### DST-safe wall-clock math and window resolution

- Convert timestamps via `Intl.DateTimeFormat` (`hourCycle: 'h23'`, normalizing hour `24` to `0`).
- `localWallToUtcMs` solves exact UTC ms via fixed-point offset refinement: fall-back overlap selects the earlier occurrence; spring-forward gaps snap to the earliest valid post-gap instant at or after `(year, month, day, hour, minute)`.
- `bucketDayForMs` maps every timestamp to one metrics day: if local `(hour, minute)` precedes `dayStart`, shift the calendar date back one day so daily `[startMs, endMs)` intervals form an exact monotonic partition across every DST boundary.
- Emit half-open day-start-aligned daily buckets `[startMs, endMs)` covering `[sinceMs, untilMs]`, capped at `366` days.

| Spec | Resolved interval |
|---|---|
| `today` | `[startOf(bucketDay(now)), now]` |
| `yesterday` | `[startOf(bucketDay(now) - 1d), startOf(bucketDay(now)))` (23h/24h/25h across DST) |
| `<N>h` | `[now - N * 3600_000, now]` |
| `<N>d` | `[localWallToUtcMs(localDate(now) - N days, localTime(now), tz), now]` |
| `--since` / `--until` | ISO-8601 with offset/`Z` or local `YYYY-MM-DD` anchored at `dayStart` in `tz`; `--until` defaults to `now` |

### Autopilot PR classification and revert detection

- `isAutopilotPr` matches when at least one signal holds:
  1. PR number appears in local Autopilot ledger (`event` is `'tick'`, positive integer `prNumber`).
  2. `headRef` matches `/^pdd\/(?:[^/]+\/)?issue-\d+(?:[-/].*)?$/i`.
  3. `body` contains both `/^- \*\*Break-It:\*\*/m` and `/^- \*\*Blind Review:\*\*/m`.
  4. Labels include the configured Autopilot label (default `pdd:autopilot`).
- Mark a merged Autopilot PR `reverted: true` when any default-branch commit contains `This reverts (?:merge )?commit <sha>` matching `mergeCommitSha` (7..40 hex prefix), starts with `Revert ... (#<prNumber>)`, or a local `investigate` ledger entry reports `tripped: true` referencing that PR number or merge SHA.

### Cohort aggregation, ledger runs, and formatting

- Primary cohort: Autopilot PRs with `createdAt` in `[sinceMs, untilMs)` (inclusive of `untilMs` when `untilMs` equals `nowMs`).
- Invariants: `opened` = `merged + open + closedUnmerged`, `decided` = `merged + closedUnmerged`, `reverted <= merged`, `cleanMerged` = `merged - reverted`.
- Rates rounded to `1` decimal (`null` when denominator is `0`): `mergeRateDecidedPct` (`merged / decided * 100`), `mergeRateOpenedPct` (`merged / opened * 100`), `regressionRatePct` (`reverted / merged * 100`).
- Also track `mergedInWindow` (Autopilot PRs whose `mergedAt` falls in the window) and `openIssues` (current open issue count or `null`).
- Summarize `event` `'tick'` ledger entries in window (excluding `idle`/`skipped`) into `pr-opened`, `already-fixed`, `needs-person`, `verify-hold`, `repair-exhausted`, `failed`, `other`; keep `ledgerAvailable` explicit so missing ledgers never look like zero runs.
- Render deterministic plain text (`formatMetricsText`), Discord/PR Markdown (`formatMetricsMarkdown`), and `pdd.metrics.v1` JSON without target rows or threshold labels.

## Operations

Module: `src/cli/metrics-model.mjs`. Exports `METRICS_SCHEMA = 'pdd.metrics.v1'` and `MetricsInputError` (`Error` subclass with `code`, `exitCode: 2`).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `validateTimezone` | `tz` (`string`) | Valid IANA timezone (`string`) | None | `MetricsInputError` |
| `parseDayStart` | `value` (`string`) | `{ hour, minute, text }` | None | `MetricsInputError` |
| `localWallToUtcMs` | `year`, `month`, `day`, `hour`, `minute`, `timeZone` | UTC ms (`number`) | None | `MetricsInputError` |
| `bucketDayForMs` | `utcMs`, `timeZone`, `dayStart` | `{ year, month, day, isoDate }` | None | `MetricsInputError` |
| `resolveTimeWindow` | `{ nowMs, tz, dayStart, window, since, until }` | `WindowSpec` | `validateTimezone`, `parseDayStart`, `localWallToUtcMs`, `bucketDayForMs` | `MetricsInputError` |
| `isAutopilotPr` | `pr`, `{ ledgerPrNumbers, autopilotLabel }` | `{ match, signals }` | None | None |
| `calculateMetricsReport` | `{ repos, windowSpec, nowMs }` | `MetricsReport` (`schema`, `generatedAt`, `window`, `totals`, `byRepo`, `daily`, `runs`, `prs`, `sources`) | `isAutopilotPr`, `bucketDayForMs` | None |
| `formatMetricsText` | `report` | Terminal text (`string`) | None | None |
| `formatMetricsMarkdown` | `report` | Markdown (`string`) | None | None |
