# Stock vs PDD parity canary

Evaluates daily Stock vs PDD wrapper observations across `claude`, `codex`, and `agy`, redacts credentials, and renders JSON and Markdown regression reports.

Wrapper regressions such as silent model downgrades, unexpected gateway blocks, runaway idle CPU loops, broken resume paths, wire chatter spikes, or ambiguous active-seat output degrade the CLI silently unless an automated canary catches them before users hit them.

**In short**
- Starts when the daily or on-demand parity canary finishes collecting sandbox observations from stock and wrapped CLIs.
- Limits: checks all 6 parity gates (`idle_cpu < 0.5%` over `>= 5000` ms, offline `--version < 150` ms with `0` Cloud calls, `GET /v1/accounts` gzipped `<= 16384` B, total wire bytes `<= 1048576` B, zero unexpected `403`/`405`/`502`, all 3 Bucket A blocks at `403`).
- When any gate fails: sets `ok: false`, `status: "fail"`, `exit_code: 1`, `should_open_issue: true`, and prints redacted failure codes and diagnostics.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/parity-canary](../../.pdd/cards/cli/parity-canary.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `redact_secrets` | `{ text: text }` | `{ text: text, redacted_count: int }` | — | — |
| `evaluate_parity_canary` | `{ observation }` | `{ ok: bool, status, exit_code: int, passed_count: int, failed_count: int, checks, failure_codes: text[], metrics }` | — | `redact_secrets` |
| `render_canary_report` | `{ evaluation, run_label?: text, generated_at?: text, baseline? }` | `{ json_report, markdown: text, issue_title: text, should_open_issue: bool }` | — | `redact_secrets` |

</details>

## One daily canary run from start to end

At 06:00 UTC the daily canary runs stock and wrapped `claude`, `codex`, and `agy` inside isolated temporary sandboxes behind a local recording proxy. Stock and `pdd-claude` both select `Opus 5.6` with `rate_limit_tier` set to `default_claude_max_5x`. Allowed routes return zero `403`, `405`, or `502` responses while all three Bucket A safety probes (`create_api_key`, `delete_account`, `logout_revoke`) return `403`. Idle CPU stays at `0.1%` over `6000` ms, sandbox files stay clean, `--version` finishes in `35` ms with `0` Cloud calls, wire compression and call counts stay within budget, and `pdd accounts` cleanly separates active and default seats. `evaluate_parity_canary` returns `ok: true`, `status: "pass"`, `exit_code: 0`, and `passed_count: 6`, and `render_canary_report` sets `should_open_issue: false`.

## Redacting secrets before output

### `redact_secrets`

Replaces credential tokens inside a text string with `[REDACTED]` and counts how many tokens were replaced. **Raw gateway grants, GitHub tokens, provider API keys, OAuth tokens, bearer headers, and JWTs never survive into canary diagnostics or reports.**

Scan `text` from left to right and replace non-overlapping matches:

1. `Bearer <non-whitespace>` (case-insensitive `Bearer` prefix followed by one or more spaces and a non-whitespace token) → `Bearer [REDACTED]`.
2. Any token matching `pddg_[A-Za-z0-9._-]+`, `gh[opusr]_[A-Za-z0-9_]+`, `sk-[A-Za-z0-9_-]{8,}`, `ya29\.[A-Za-z0-9._-]+`, or a three-part JWT `eyJ[A-Za-z0-9_-]+\.eyJ[A-Za-z0-9_-]+\.[A-Za-z0-9_-]+` → `[REDACTED]`.

Return `{ text, redacted_count }`. When `text` is empty or has no matches, return the original text with `redacted_count: 0`.

For example: `"Authorization: Bearer pddg_secret123 key=sk-ant-12345678"` becomes `"Authorization: Bearer [REDACTED] key=[REDACTED]"` with `redacted_count: 2`.

## Evaluating the six parity checks

### `evaluate_parity_canary`

Runs all six Stock vs PDD parity checks in fixed order on `observation` and returns the combined verdict, per-check results, unique failure codes, and headline metrics. **Every single one of the six checks must pass for `ok: true` and `exit_code: 0`; any failing check sets `ok: false`, `status: "fail"`, and `exit_code: 1`.**

```mermaid
flowchart TD
  A["Receive canary observation"] --> B["Check model parity"]
  B --> C["Check gateway status and safety blocks"]
  C --> D["Check idle CPU window"]
  D --> E["Check filesystem and offline version"]
  E --> F["Check wire chatter and gzip budget"]
  F --> G["Check accounts live-seat visibility"]
  G --> H{"All six checks passed?"}
  H -- Yes --> P["Return pass verdict"]
  H -- No --> X["Return fail verdict with findings"]
```

Always evaluate all six checks in this exact order and include every check in `checks` as `{ id, passed, failure_codes, findings }`:

1. `model_parity`
2. `gateway_status_and_bucket_a`
3. `idle_cpu`
4. `filesystem_and_offline_hygiene`
5. `wire_chatter_budget`
6. `accounts_live_seat_visibility`

Deduplicate `failure_codes` within each check and in the top-level `failure_codes` array in order of first appearance. Redact every string added to `findings` via `redact_secrets`. Compute `passed_count` as the count of checks with `passed: true`, `failed_count` as `6 - passed_count`, `ok` as `failed_count == 0`, `status` as `"pass"` when `ok` is `true` else `"fail"`, and `exit_code` as `0` when `ok` is `true` else `1`.

Compute `metrics` as `{ total_wire_bytes, max_idle_cpu_percent, max_offline_version_ms }`:

- `total_wire_bytes`: integer sum of `(req_wire_bytes || 0) + (resp_wire_bytes || 0)` across all `observation.wire_chatter.requests` (`0` when empty).
- `max_idle_cpu_percent`: highest `cpu_percent` across `observation.idle_cpu.samples` (`0` when empty).
- `max_offline_version_ms`: highest `duration_ms` across `observation.filesystem_hygiene.offline_version` (`0` when empty).

#### Check 1: `model_parity`

Inspects `observation.model_parity`. Compare model names after trimming and lowercasing.

- Missing `observation.model_parity` or missing `claude` entry → `missing_model_parity_data`.
- For `claude` (and any optional `codex` or `agy` entry present):
  - `stock_default` is blank, `wrapped_default` is blank, or they do not match → `default_model_mismatch`.
  - `latest_model` is non-empty and does not appear in `wrapped_models` → `latest_model_missing_from_picker`.
- For `claude` specifically: when `stock_paid_tier` is `true` and `lease_rate_limit_tier` is missing, `null`, or blank after trimming → `missing_rate_limit_tier`.

For example: stock `claude` defaults to `"Opus 5.6"` on a paid tier (`stock_paid_tier: true`) while `pdd-claude` defaults to `"Sonnet 5.6"` with `lease_rate_limit_tier: null` and `wrapped_models: ["Sonnet 5.6"]` (missing `latest_model: "Opus 5.6"`). Check 1 fails with `default_model_mismatch`, `latest_model_missing_from_picker`, and `missing_rate_limit_tier`.

#### Check 2: `gateway_status_and_bucket_a`

Inspects `observation.gateway_status` containing `allowed_requests` and `bucket_a_probes`.

- Missing or empty `allowed_requests` → `missing_allowed_requests`.
- Any entry in `allowed_requests` with `status` equal to `403`, `405`, or `502` → `unexpected_gateway_status`.
- Required Bucket A probes are `"create_api_key"`, `"delete_account"`, and `"logout_revoke"`:
  - Any required probe missing from `bucket_a_probes` → `missing_bucket_a_probe`.
  - Any entry in `bucket_a_probes` for a required probe whose `status` is not `403` → `bucket_a_block_bypassed`.

For example: `GET /api/claude_cli/bootstrap` returns `403` in `allowed_requests` and `create_api_key` returns `200` in `bucket_a_probes`. Check 2 fails with `unexpected_gateway_status` and `bucket_a_block_bypassed`.

#### Check 3: `idle_cpu`

Inspects `observation.idle_cpu` containing `samples` and optional `max_cpu_percent` (default `0.5`). Required CLIs are `"claude"`, `"codex"`, and `"agy"`.

- Missing sample for any required CLI → `missing_idle_cpu_sample`.
- Any sample with `window_ms` less than `5000` → `idle_window_too_short`.
- Any sample with `cpu_percent` greater than or equal to `max_cpu_percent` (`0.5` by default; strictly `< 0.5%` is required) → `idle_cpu_exceeded`.

For example: `agy` reports `cpu_percent: 0.5` over `window_ms: 6000`. Because `0.5` is not strictly below `0.5`, Check 3 fails with `idle_cpu_exceeded`.

#### Check 4: `filesystem_and_offline_hygiene`

Inspects `observation.filesystem_hygiene` containing integer counts, `personal_home_mutated`, `offline_version` samples, and optional `max_offline_version_ms` (default `150`).

- `broken_rollout_paths` greater than `0` → `broken_rollout_paths`.
- `split_brain_lock_files` greater than `0` → `split_brain_lock_files`.
- `leftover_claude_settings_files` greater than `0` → `leftover_claude_settings_files`.
- `leaked_pane_dirs` greater than `0` → `leaked_pane_dirs`.
- `personal_home_mutated` is `true` → `personal_home_mutated`.
- Required CLIs in `offline_version` are `"claude"`, `"codex"`, and `"agy"`:
  - Missing sample for any required CLI → `missing_offline_version_sample`.
  - `exit_code` not equal to `0` → `offline_version_failed`.
  - `duration_ms` greater than or equal to `max_offline_version_ms` (`150` by default; strictly `< 150` ms is required) → `offline_version_too_slow`.
  - `cloud_calls` greater than `0` → `offline_version_made_cloud_calls`.

For example: sandbox exit leaves `1` leftover Claude `settings-*.json` file and `pdd agy --version` takes `150` ms with `1` Cloud call. Check 4 fails with `leftover_claude_settings_files`, `offline_version_too_slow`, and `offline_version_made_cloud_calls`.

#### Check 5: `wire_chatter_budget`

Inspects `observation.wire_chatter` containing `requests` and optional `budgets` (`max_accounts_resp_bytes` default `16384`, `max_total_wire_bytes` default `1048576`, `min_gzip_messages_bytes` default `1024`). Compare path prefixes after stripping any `?query` suffix.

- For every `GET` request with path `/v1/accounts` and `status` equal to `200`:
  - `resp_content_encoding` does not contain `"gzip"` (case-insensitive) → `accounts_not_gzipped`.
  - `resp_wire_bytes` is greater than `max_accounts_resp_bytes` (`16384` by default) → `accounts_response_too_large`.
- Count requests whose path contains `"fetchConfig"` (case-insensitive): more than `1` → `duplicate_fetch_config`.
- Count requests whose path contains `"loadCodeAssist"` (case-insensitive): more than `1` → `duplicate_load_code_assist`.
- Count requests whose path contains `"/codex/models"` (case-insensitive): more than `1` → `duplicate_codex_models`.
- For every `POST` request whose path ends with `"/v1/messages"` and whose payload size (`req_decoded_bytes` if provided, else `req_wire_bytes`) is greater than or equal to `min_gzip_messages_bytes` (`1024` by default):
  - Neither `req_content_encoding` nor `upstream_req_content_encoding` contains `"gzip"` (case-insensitive) → `claude_messages_not_gzipped`.
- `total_wire_bytes` greater than `max_total_wire_bytes` (`1048576` by default) → `wire_byte_budget_exceeded`.

For example: `GET /v1/accounts` returns `43600` uncompressed bytes, `fetchConfig` fires twice, and a `4096`-byte `POST /v1/messages` omits gzip. Check 5 fails with `accounts_not_gzipped`, `accounts_response_too_large`, `duplicate_fetch_config`, and `claude_messages_not_gzipped`.

#### Check 6: `accounts_live_seat_visibility`

Inspects `observation.accounts_visibility` containing `expected_active_seat`, `expected_default_seat`, `accounts_list_exit_code`, `accounts_list_output`, `entries`, `whoami_exit_code`, `whoami_seat`, and `whoami_output`.

- `accounts_list_exit_code` not equal to `0` → `accounts_list_failed`.
- No entry in `entries` matches `expected_active_seat` with `active: true` and `live_sessions >= 1` → `active_seat_not_marked`.
- No entry in `entries` matches `expected_default_seat` with `default: true` → `default_seat_not_marked`.
- When `expected_active_seat` and `expected_default_seat` differ, the entry for `expected_default_seat` has `active: true` or the entry for `expected_active_seat` has `default: true` → `active_default_conflated`.
- `whoami_exit_code` not equal to `0` → `whoami_failed`.
- Trimmed `whoami_seat` is missing, `null`, or does not equal trimmed `expected_active_seat` → `whoami_seat_mismatch`.
- Running `redact_secrets` on `accounts_list_output` or `whoami_output` returns `redacted_count > 0` → `secret_leaked_in_output`.

For example: `team-b` is active with `1` live session and `cx6` is the saved default, but `pdd accounts whoami` prints `cx6`. Check 6 fails with `whoami_seat_mismatch`.

## Rendering JSON and Markdown reports

### `render_canary_report`

Produces a redacted `json_report`, a GitHub-ready `markdown` summary, an `issue_title`, and `should_open_issue` from an `evaluation` result and optional `baseline`. **A failing run always sets `should_open_issue: true`, and every string in both `json_report` and `markdown` is scrubbed through `redact_secrets`.**

- Redact `run_label` (if present) and every string inside `evaluation.checks[*].findings` via `redact_secrets` to build `json_report` (preserving `ok`, `status`, `exit_code`, `passed_count`, `failed_count`, `checks`, `failure_codes`, `metrics`, plus optional `run_label` and `generated_at`).
- When `evaluation.ok` is `true`:
  - `should_open_issue` is `false`.
  - `issue_title` is `"Parity Canary Passed (6/6)"`.
- When `evaluation.ok` is `false`:
  - `should_open_issue` is `true`.
  - `issue_title` is `"Parity Canary Regression: "` followed by the failed check IDs joined with `", "` in check order.
- Build `markdown` containing:
  - Heading `# Stock vs PDD Parity Canary Report`
  - Verdict line `Status: PASS (6/6)` when `ok` is `true`, or `Status: FAIL (<passed_count>/6)` when `ok` is `false`.
  - A Markdown table with header `| Check | Status | Failure Codes |` and one row per check showing `PASS` or `FAIL` and either `none` or the check's failure codes joined by `, `.
  - When `baseline` is provided, a `## Baseline Diff` section showing `total_wire_bytes` current, baseline, and signed delta (`current - baseline`), plus `max_idle_cpu_percent` current, baseline, and signed delta.
  - When `failed_count > 0`, a `## Diagnostics` section with one bullet per redacted finding.

For example: when `model_parity` and `idle_cpu` fail and a diagnostic mentions `Bearer pddg_live_abc`, `render_canary_report` sets `should_open_issue: true`, `issue_title: "Parity Canary Regression: model_parity, idle_cpu"`, and replaces the token with `Bearer [REDACTED]` in both `json_report` and `markdown`.
