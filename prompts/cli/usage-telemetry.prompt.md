# Runtime usage telemetry summary

Indexes local hosted Prompt Interpreter batch receipts across repository worktrees and summarizes pass rates, token spend, cache efficiency, model-tier distribution, retry waste, check latency percentiles, server time, and top cost-driver Stories.

Without a first-class local summary command, teams cannot see where hosted token spend or server time goes across worktrees, cannot separate retry waste from first-try spend, and have to maintain ad-hoc parsing scripts over raw batch directories.

**In short**
- Starts only when a person explicitly opts in with `pdd usage` or `pdd metrics --runtime` to summarize local `<state_dir>/batches/*/summary.json` receipts offline.
- Non-goal: default `pdd test` and `pdd run` terminal output never prints token, cost, or PDDC telemetry clutter; CLI telemetry stays strictly opt-in, while visual cost and usage graphs belong on the website.
- Limits: reads regular non-symlink receipt files up to `16 MiB` each, ranks `1..100` top Stories (default `10`), and runs with `0` AI calls and `0` network calls.
- When it says no: invalid flags or conflicting time selectors exit `2` with one message on `stderr` and empty `stdout`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/usage-telemetry](../../.pdd/cards/cli/usage-telemetry.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `calculate_usage_report` | `{ batches, window?, top?: int, scope: "repo" \| "all" }` | `UsageReport` | `invalid_top` | — |
| `format_usage_text` | `{ report: UsageReport }` | `string` | — | — |
| `format_usage_markdown` | `{ report: UsageReport }` | `string` | — | — |
| `run_usage_command` | `{ argv: text[], cwd: text, env }` | [CliOutput](../../contracts/cli.md#clioutput) | `invalid_options`, `conflicting_format` | `fs.read_file`, `git.exec`, `metrics-model.resolve_time_window`, `calculate_usage_report`, `format_usage_text`, `format_usage_markdown` |

## External ports

- `fs.read_file`
- `git.exec`
- `clock.now`

## Dependencies

- [CliOutput](../../contracts/cli.md#clioutput)
- [Autopilot metrics model](metrics-model.prompt.md)

</details>

## One usage summary from start to finish

Maya finishes a multi-worktree feature run and runs `pdd usage --window 7d` in her checkout. The command resolves the runtime state folder from `PDD_STATE_DIR` or `<HOME>/.pdd/runtime`, computes her repository's Git common-directory SHA-256 so batches from every linked worktree are included, and reads every regular `summary.json` under `batches/`. It tallies outcomes (including `budget_exceeded` trips), tokens, cache-hit share, tier split (`primary`, `fast`, `other`), retry spend, p50 and p95 latency, wall-clock seconds, server-hours, and the top cost-driver Stories. It prints a compact aligned table to `stdout` with empty `stderr` and exits `0`. **All calculations stay strictly offline, read-only, and free of raw local filesystem paths in emitted reports.**

## Calculating the telemetry rollup

### `calculate_usage_report`

**Given indexed batch summaries, an optional time window, a top-Story limit (`1..100`, default `10`), and scope (`repo` or `all`), it computes a deterministic `pdd.usage.v1` telemetry report.**

It says no when:

- `top` is outside `1..100` → `invalid_top`

For every non-skipped row in each matching batch:

- Classify its outcome into one of five disjoint buckets: `budget_exceeded` (when row `state` is `budget_exceeded`, any refusal has `code == "budget_exceeded"`, or `note.code == "budget_exceeded"`), `passed`, `failed`, `refused`, or `not_run` (treating `not run`, `unknown`, `partial`, `queued`, `running`, `waiting`, or `sending` as `not_run`). Count cached reuse separately (`cached_rows`) when `cached` is `true`.
- Compute rates (`pass_rate_pct`, `fail_rate_pct`, `refusal_rate_pct`, `budget_exceeded_rate_pct`) as `(bucket / total_rows) * 100` rounded to 1 decimal place, or `null` when `total_rows` is `0`.
- Sum measured `input_tokens`, `cached_input_tokens` (clamped at `input_tokens`), `uncached_input_tokens` (`input_tokens - cached_input_tokens`), `output_tokens`, `reasoning_output_tokens`, and `total_tokens` (`input_tokens + output_tokens`), plus `ai_calls` and `unmetered_calls`. Rows with string `"unknown"` or missing token fields increment `unknown_token_rows` without failing the rollup.
- Compute `cache_hit_pct` as `(cached_input_tokens / input_tokens) * 100` rounded to 1 decimal place, or `null` when `input_tokens` is `0`.
- Compute `weighted_tokens` using integer arithmetic: `uncached_input_tokens + ((cached_input_tokens + 5) / 10) + (output_tokens * 4)`.
- Store estimated cost in integer micro-dollars (`1 USD = 1_000_000` micros), rounded half-up per call/row:
  - `primary` (and default when tier is absent): `2_500_000` micros per `1M` uncached input, `250_000` per `1M` cached input, `10_000_000` per `1M` output.
  - `fast`: `400_000` micros per `1M` uncached input, `40_000` per `1M` cached input, `1_600_000` per `1M` output.
  - Expose both integer `estimated_cost_micros` and `estimated_cost_usd` (`estimated_cost_micros / 1_000_000.0`, rounded to 4 decimals).
- Group per-call records from `usage_ledger.requests[].model_usage.calls[]` by tier (`primary`, `fast`, `other`) without printing raw internal model names, and separate `first_try_calls` from `retry_calls` (calls with `attempt > 1` or `dispatch_state != "completed"`, or retries across multiple `request_ids`) along with `wasted_retry_tokens`.
- Sum finite non-negative row `seconds` into `wall_seconds` (rounded to 1 decimal) and `server_hours` (`wall_seconds / 3600.0`, rounded to 4 decimals). Compute `latency_p50_seconds` and `latency_p95_seconds` across non-cached timed rows using nearest-rank indexing (`ceil(p * N / 100) - 1`), rounded to 1 decimal, or `null` when no timed rows exist.
- Group rows by `story` (falling back to `test` when `story` is empty or `-`), sort descending by `weighted_tokens`, then `ai_calls`, then `wall_seconds`, then ascending by `story`, and return the first `top` entries in `top_stories`.

For example: one passed row with `100000` input tokens, `80000` cached input tokens, `5000` output tokens, `4` calls, and `12.0` seconds produces `uncached_input_tokens: 20000`, `cache_hit_pct: 80.0`, `weighted_tokens: 48000`, `estimated_cost_micros: 120000`, `estimated_cost_usd: 0.12`, and `latency_p50_seconds: 12.0`.

## Formatting and running the CLI

### `format_usage_text`

**Formats a `UsageReport` as an aligned plain-text summary with Outcomes, Tokens & Cost, Latency & Server Time, Model Tiers (when present), and Top Stories tables.**

### `format_usage_markdown`

**Formats the same `UsageReport` sections as GitHub-flavored Markdown tables.**

### `run_usage_command`

**Parses `pdd usage` (or `pdd metrics --runtime`) flags, discovers matching local batches across all repository worktrees, and renders text, Markdown (`--markdown`), or `pdd.usage.v1` JSON (`--json`).**

```mermaid
flowchart TD
  A["Run pdd usage or metrics --runtime"] --> B{"Flags valid?"}
  B -- No --> N1["Print usage error and exit 2"]
  B -- Yes --> C["Resolve state dir and repo worktree identity"]
  C --> D["Scan regular summary.json files in batches"]
  D --> E{"Time window filter active?"}
  E -- Yes --> F["Keep batches inside resolved window"]
  E -- No --> G["Keep all matching batches"]
  F --> H["Calculate pdd.usage.v1 rollup and render"]
  G --> H
```

Batch discovery rules:

1. Resolve runtime state directory from `PDD_STATE_DIR` when non-empty, otherwise `<HOME>/.pdd/runtime`.
2. Refuse symlinks on the batches directory and every `summary.json` file. Skip unreadable, oversized (`> 16 MiB`), or malformed files and count them in `skipped_batches`.
3. Resolve each batch timestamp from `summary.json` `created_at`, else `batch.json` `created_at` (when present), else the batch folder name `YYYYMMDD-HHMMSS-*` interpreted in UTC, falling back to `summary.json` modification time only when none of those exist.
4. Under default `repo` scope inside Git, match every batch whose `git_common_dir_sha256` equals `sha256(canonical_git_common_dir)` OR whose `worktree_root`/`repo` matches a known worktree of the same repository. Under `--all`, include every batch in `<state_dir>/batches/`.
5. Count distinct matched worktrees in `worktrees_indexed` without emitting raw local user paths in the report.

It says no when:

- an unknown option, invalid time window, or invalid `--top` value is given → `invalid_options` (exit `2`)
- both `--json` and `--markdown` are given → `conflicting_format` (exit `2`)

For example: running `pdd usage --json --markdown` writes one error line to `stderr`, leaves `stdout` empty, and exits `2`.
