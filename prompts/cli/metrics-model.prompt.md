# Autopilot metrics model

Calculates and formats daily and weekly throughput metrics across GitHub issues, pull requests, regressions, and local run records without reading files or calling the network.

Teams compare automation throughput across timezones and daylight-saving shifts. Misaligned day boundaries, double-counted issues, or unverified revert signals distort merge rates and hide regressions.

**In short**
- Starts when the metrics command checks time options, builds a date window, calculates a report from collected repo data, or formats text and Markdown tables.
- Limits: `1..8760` hours, `1..365` days (at most 366 daily buckets), and `1..52` weeks (at most 54 weekly buckets), with rates rounded to 1 decimal place.
- When it says no: it returns one input error code so the command exits `2` without rendering a report.

![Inputs, outputs and dependencies of cli/metrics-model](../../.pdd/cards/cli/metrics-model.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_timezone` | `tz` | `string` | `invalid_timezone` | — |
| `parse_day_start` | `value` | `{ hour, minute, text }` | `invalid_day_start` | — |
| `parse_positive_int_option` | `value`, `flag_name`, `min`, `max`, `code` | `number` | `invalid_days`, `invalid_weeks` | — |
| `parse_group_by` | `value` | `day \| week` | `invalid_group_by` | — |
| `parse_scope` | `value` | `autopilot \| all` | `invalid_scope` | — |
| `format_day_boundary_label` | `day_start` | `string` | — | — |
| `short_timezone_label` | `tz` | `string` | — | — |
| `local_wall_to_utc_ms` | `year`, `month`, `day`, `hour`, `minute`, `tz` | `number` | — | — |
| `bucket_day_for_ms` | `utc_ms`, `tz`, `day_start` | `{ year, month, day, iso_date }` | — | — |
| `week_start_for_bucket_day` | `bucket_day` | `{ year, month, day, iso_date }` | — | — |
| `resolve_time_window` | `now_ms`, `tz`, `day_start`, `window`, `days`, `weeks`, `group_by`, `since`, `until` | `WindowSpec` | `invalid_window`, `conflicting_window`, `missing_since`, `invalid_window_range` | `validate_timezone`, `parse_day_start`, `local_wall_to_utc_ms`, `bucket_day_for_ms`, `week_start_for_bucket_day` |
| `is_autopilot_pr` | `pr`, `ledger_pr_numbers`, `autopilot_label` | `{ match, signals }` | — | — |
| `classify_ledger_run` | `entry` | `string \| null` | — | — |
| `calculate_metrics_report` | `repos`, `window_spec`, `now_ms`, `scope` | `MetricsReport` | — | `is_autopilot_pr`, `classify_ledger_run` |
| `format_metrics_text` | `report`, `details` | `string` | `conflicting_format` | `format_day_boundary_label`, `short_timezone_label` |
| `format_metrics_markdown` | `report`, `details` | `string` | `conflicting_format` | `format_day_boundary_label`, `short_timezone_label` |

</details>

## One weekly report with Maya

Maya asks for a 7-day report for `acme/shop` on Wed, Dec 2 in `America/Los_Angeles` with a `06:00` day start. The model validates her timezone and day start, then builds 7 morning-aligned daily buckets ending now. It inspects the pull requests, issues, and local ledger entries collected for `acme/shop`. It matches Autopilot pull requests, checks default-branch commits for reverts, counts each open issue once per bucket, and splits created pull requests into merged, open, and closed-unmerged cohorts. It rounds every rate to 1 decimal place and formats a plain table headed `PDD Metrics · acme/shop · Wed, Dec 2 (6am-6am PT)` with a `Total` row at the bottom.

## Checking options and time rules

Every input check is pure and exits before any report math runs. **Reports use schema `pdd.metrics.v1` and never emit target rows, pass-or-fail thresholds, or hardcoded repository names.** Combining `--json` with `--markdown` is also refused with `conflicting_format`.

### `validate_timezone`

**A caller supplies an IANA timezone name, and the model returns the validated timezone string.**

It says no when:

- the value is empty, not text, contains a control character, or is not a known IANA timezone → `invalid_timezone`

### `parse_day_start`

**A caller supplies a 24-hour clock boundary, and the model returns its hour, minute, and `HH:MM` text.**

It accepts only `00:00` through `23:59`. For example: `06:30` returns `{ hour: 6, minute: 30, text: "06:30" }`, while `24:00` says no with `invalid_day_start`.

It says no when:

- the value is not a valid 24-hour `HH:MM` time from `00:00` to `23:59` → `invalid_day_start`

### `parse_positive_int_option`

**A caller supplies a numeric range option, and the model returns the parsed whole number when it falls within the allowed bounds.**

`--days` allows `1..365` and `--weeks` allows `1..52`. For example: passing `0` or `366` for `--days` says no with `invalid_days`, and passing `53` for `--weeks` says no with `invalid_weeks`.

It says no when:

- a `--days` value is not a whole number in `1..365` → `invalid_days`
- a `--weeks` value is not a whole number in `1..52` → `invalid_weeks`

### `parse_group_by`

**A caller picks daily or weekly grouping, and the model returns `day` or `week` matched without regard to letter case.**

It says no when:

- the value is neither `day` nor `week` → `invalid_group_by`

### `parse_scope`

**A caller chooses which pull requests to count, and the model returns `autopilot` or `all` matched without regard to letter case.**

It says no when:

- the value is neither `autopilot` nor `all` → `invalid_scope`

## Wall-clock math and display labels

### `local_wall_to_utc_ms`

**Given a local calendar date, wall-clock time, and timezone, the model returns the exact UTC timestamp in milliseconds so adjacent intervals partition daylight-saving transitions with no gaps or overlaps.**

On a fall-back overlap it picks the earlier occurrence. On a spring-forward skipped wall time it snaps to the earliest valid instant after the gap. For example: `2026-03-08 02:30` in `America/Los_Angeles` snaps to `03:00` PDT (`10:00:00Z`), so the daily bucket around spring-forward lasts exactly 23 hours.

### `bucket_day_for_ms`

**Given a UTC timestamp, timezone, and day start, the model returns the metrics calendar day that owns that instant.**

Whenever the local `(hour, minute)` is earlier than `day_start`, the date shifts back by one calendar day. For example: with a `06:00` day start, an event at `05:45` on Dec 2 belongs to `2026-12-01`.

### `week_start_for_bucket_day`

**Given a metrics calendar day, the model returns the Monday that starts its `Mon..Sun` metrics week.**

For example: `2026-12-02` (Wednesday) returns `2026-11-30` (Monday).

### `format_day_boundary_label`

**Given a parsed day start, the model returns the compact boundary label shown in report headers.**

It formats `00:00` as `00:00-00:00`, top-of-hour times as `<H>am-<H>am` (`1..11`), `12pm-12pm` (`12`), or `<H-12>pm-<H-12>pm` (`13..23`), and non-zero minutes as `HH:MM-HH:MM`. For example: `06:00` formats as `6am-6am`, and `06:30` formats as `06:30-06:30`.

### `short_timezone_label`

**Given a timezone name, the model returns its short header label or keeps the exact IANA name.**

It maps `UTC`, `Etc/UTC`, `Etc/GMT`, and `GMT` to `UTC`, `America/Los_Angeles` and `US/Pacific` to `PT`, `America/Denver` and `US/Mountain` to `MT`, `America/Chicago` and `US/Central` to `CT`, and `America/New_York` and `US/Eastern` to `ET`. Any other timezone keeps its exact IANA string.

## Building time windows

### `resolve_time_window`

**Given the current time and the caller's window options, the model returns chronological half-open `[start_ms, end_ms)` buckets aligned to the timezone and day start.**

When `group_by` is omitted, it chooses `week` if `--weeks` or `<N>w` was given and `day` otherwise. When no range option is given, it defaults to `4w` for weekly grouping and `7d` for daily grouping.

- `today` spans from the start of today's bucket day to `now` (`inclusive_end: true`).
- `yesterday` spans from the start of yesterday's bucket day to the start of today's bucket day (`inclusive_end: false`), lasting 23, 24, or 25 hours across DST shifts.
- `<N>h` (`1..8760`) spans `[now - N * 3600_000, now]`.
- `<N>d` or `--days N` (`1..365`) spans `N` day-start-aligned buckets ending today (`inclusive_end: true`).
- `<N>w` or `--weeks N` (`1..52`) spans `N` Monday-aligned buckets ending this week (`inclusive_end: true`).
- `--since` and `--until` accept ISO-8601 timestamps with `Z` or an offset, or local `YYYY-MM-DD` dates anchored at `day_start` in `tz`; omitted `--until` defaults to `now` (`inclusive_end: false` when explicit, `true` when defaulted).
- Emitted buckets are capped at 366 daily buckets and 54 weekly buckets.

For example: passing `--window 7d` together with `--since 2026-11-01` says no with `conflicting_window`.

It says no when:

- `--window` is not `today`, `yesterday`, `<N>h` (`1..8760`), `<N>d` (`1..365`), or `<N>w` (`1..52`) → `invalid_window`
- more than one range selector is given among `--window`, `--days`, `--weeks`, and `--since`/`--until` → `conflicting_window`
- `--until` is given without `--since` → `missing_since`
- `since` is at or after `until` → `invalid_window_range`

## Counting pull requests, runs, and cohorts

### `is_autopilot_pr`

**Given one pull request, known ledger PR numbers, and the Autopilot label name, the model decides whether Autopilot authored it and lists every matching signal.**

Under `scope: autopilot`, a pull request matches when at least one of four signals holds:

1. Its PR number appears in local `tick` ledger entries.
2. Its `head_ref` matches `pdd/(<part>/)?issue-<N>([-/*])` without regard to letter case.
3. Its body contains both `- **Break-It:**` and `- **Blind Review:**` headings.
4. Its labels include the configured Autopilot label (default `pdd:autopilot`).

For example: a pull request on branch `pdd/cli/issue-42-fix` with no label still matches because signal 2 holds.

### `classify_ledger_run`

**Given one local ledger entry, the model maps each non-idle `tick` run into one of 8 disjoint outcome buckets or returns `null` to ignore it.**

It ignores `idle`, `skipped`, and non-`tick` entries. Every counted `tick` entry falls into exactly one bucket: `pr_opened` (positive `pr_number` and stage not `land`), `out_of_scope`, `already_fixed`, `needs_person`, `verify_hold` (`review-before-exec-hold`), `repair_exhausted`, `failed` (`failed`, `land-failed`, or `land-verify-failed`), or `other`.

### `calculate_metrics_report`

**Given collected repository records, a resolved time window, `now_ms`, and `scope`, the model computes exact issue pools, disjoint PR cohorts, regression counts, and run-outcome summaries.**

Under `scope: all`, it counts every deduplicated pull request with a positive whole-number ID. Under `scope: autopilot`, it keeps only pull requests matched by `is_autopilot_pr`.

- Issue pool: count each unique issue with `created_at < end_ms` whose state is `OPEN`, whose `closed_at` is `null`, or whose `closed_at >= start_ms`. Weekly and total pools evaluate directly on the full clamped interval so multi-day open issues are never counted twice. When issue history is absent (`--offline`), the pool is `null`.
- Disjoint PR cohorts: partition pull requests created in each window so `opened = merged + open + closed_unmerged`, `decided = merged + closed_unmerged`, `in_review = open`, `reverted <= merged`, and `clean_merged = merged - reverted`.
- Post-merge regressions: count a merged pull request as `reverted` when a default-branch commit contains `This reverts (merge )?commit <sha>` matching a 7..40-hex prefix of `merge_commit_sha`, a default-branch commit first line matches `Revert ... (#<pr_number>)`, an `investigate` ledger entry reports `tripped: true` for that PR or merge SHA, or a linked closing issue has a `REOPENED_EVENT` strictly after `merged_at`.
- Run summary and rates: compute `eligible = total - out_of_scope` and `taken = max(opened, runs.pr_opened) + (runs.eligible - runs.pr_opened)`. Round all rates to 1 decimal place, returning `null` when the denominator is `0` or `null`.

For example: if 3 pull requests open in a week, 2 merge, and 1 of those 2 is reverted on `main`, the window reports `opened: 3`, `merged: 2`, `reverted: 1`, `clean_merged: 1`, and a `66.7` merge rate when `taken` is `3`.

## Formatting reports

### `format_metrics_text`

**Given a metrics report and a `details` flag, the model renders a plain terminal table with header metadata, cohort columns, optional breakdowns, and regression notes.**

The header reads `PDD Metrics · <repos> · <Wed, Dec 2> (<boundary> <tz_label>)`, appending ` · all PRs` when `scope` is `all` and ` · Open now: N` when current open issues are known. Day labels render as `Sat Nov 28`, header dates as `Wed, Dec 2`, and week labels as `Nov 23-29` (same month) or `Nov 30-Dec 6` (across months or years).

The main table prints `Window`, `Pool`, `Taken(%P)`, `PRs(%T)`, `Merged(%T)`, `In Review`, and `Regressions`, adding `Out of Scope` only when at least one row has a positive count. It adds a `Total` row when there are multiple windows, a `By Repository` table when there are multiple repositories, a `Run Outcomes` section when `ledger_available` is `true`, concise notes for `Closed unmerged` and regressed pull requests, and full pull request lists when `details` is `true`.

### `format_metrics_markdown`

**Given a metrics report and a `details` flag, the model renders the same report structure, dates, conditional sections, and regression notes as GitHub-flavored Markdown tables.**
