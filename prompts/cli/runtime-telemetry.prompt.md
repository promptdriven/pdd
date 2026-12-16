# Hosted telemetry metadata and budget circuit-breakers

Normalizes privacy-respecting repository metadata for hosted Prompt Interpreter requests, loads project budget and telemetry defaults from `pdd.json`, and evaluates per-run token, dollar-cost, and consecutive-retry circuit-breakers.

Hosted runs need repository grouping without ever leaking local usernames or folder paths, and autonomous agents or CI jobs need fast in-process circuit-breakers so runaway retries or oversized context closures stop before burning large budgets.

**In short**
- Starts when `pdd test` or `pdd run` prepares hosted metadata headers, validates `--max-tokens` / `--max-cost` / `--max-consecutive-retries`, or checks a live response against active budget caps.
- Non-goal: default `pdd test` and `pdd run` terminal output never prints token, cost, or PDDC telemetry lines; budget guards emit output only when an explicitly configured limit trips (`budget_exceeded`, exit `4`), CLI telemetry (`pdd usage`, `pdd metrics --runtime`) stays strictly opt-in, and visual cost and usage graphs belong on the website.
- Limits: `--max-tokens` is `1..1_000_000_000`, `--max-cost` is `$0.000001..$10000` (stored as integer micro-dollars), `--max-consecutive-retries` is `1..100`, and `project_id` is at most `64` safe characters.
- When it says no: invalid CLI budget flags or malformed `pdd.json` `budget`/`telemetry` fields exit `2` before starting Node; a tripped circuit-breaker records outcome `budget_exceeded` and stops further dispatches with exit `4`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/runtime-telemetry](../../.pdd/cards/cli/runtime-telemetry.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_repo_metadata` | `{ origin_url?: text, git_common_dir_sha256?: text, config_project_id?: text, opt_out: bool }` | `{ enabled: bool, repo_slug?: text, project_id?: text }` | `invalid_project_id` | — |
| `parse_cost_usd_to_micros` | `{ raw: text }` | `{ micros: int }` | `invalid_max_cost` | — |
| `resolve_budget_config` | `{ cli_max_tokens?: int, cli_max_cost_micros?: int, cli_max_consecutive_retries?: int, config_budget? }` | `{ max_tokens?: int, max_cost_micros?: int, max_consecutive_retries?: int }` | `invalid_budget_config` | — |
| `evaluate_budget_trip` | `{ limits, observed: { total_tokens: int, cost_micros: int, consecutive_retries: int } }` | `{ tripped: bool, outcome: "ok" \| "budget_exceeded", trigger?: "max_tokens" \| "max_cost" \| "max_consecutive_retries", limit?: int, observed?: int }` | — | — |

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)

</details>

## Protecting a hosted batch with Maya

Maya configures `"budget": { "max_tokens": 500000, "max_cost_usd": 2.5 }` in `pdd.json` and runs `pdd test` inside her checkout of `acme/shop`. Before Node starts, `pdd` normalizes `acme/shop` and derives a deterministic `project_id` (`proj-<16hex>`) with zero local filesystem paths. During the batch, the in-process circuit-breaker tracks deduplicated token usage, estimated cost in micro-dollars, and consecutive retry responses across calls. When cumulative tokens reach `500000`, the breaker trips with outcome `budget_exceeded`, refuses remaining checks locally without hitting the network, records `budget_exceeded` in the batch summary, and exits `4`. **Neither repository metadata nor budget errors ever leak local filesystem paths or credentials.**

## Normalized repository metadata

### `resolve_repo_metadata`

**Derives optional normalized `repo_slug` and `project_id` metadata from Git remote or repository identity, honoring opt-out cleanly with zero local-path leakage.**

When `opt_out` is `true` (via `--no-repo-metadata`, `PDD_NO_REPO_METADATA=1|true|yes`, `PDD_TELEMETRY=0|false|off`, or `pdd.json` `"telemetry": { "repo_metadata": false }`), it returns `{ enabled: false, repo_slug: null, project_id: null }` and suppresses `X-PDD-Repo-Slug`, `X-PDD-Project-Id`, and `X-PDD-Story-Title` on outgoing requests.

When `opt_out` is `false`:

1. Normalize `repo_slug` only from a `github.com` remote (`https://`, `ssh://`, `git+ssh://`, or `git@github.com:`), stripping credentials, query, fragment, leading/trailing slashes, and trailing `.git`. Require exactly two segments matching `^[A-Za-z0-9_.-]{1,100}$` and rejecting `.` or `..`. Any local path or non-GitHub URL yields `repo_slug: null`.
2. Resolve `project_id` in priority order:
   - explicit `config_project_id` matching `^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$` without `..`
   - `"proj-" + sha256("pdd-project:v1:repo:" + repo_slug.to_lowercase())[0..16]` when `repo_slug` is present
   - `"proj-" + sha256("pdd-project:v1:git:" + git_common_dir_sha256.to_lowercase())[0..16]` when `git_common_dir_sha256` is a 64-char hex SHA-256
   - otherwise `null`

It says no when:

- `config_project_id` is present and fails the safe-identifier rule (for example contains `/`, `\`, `..`, whitespace, or exceeds `64` chars) → `invalid_project_id`

For example: `git@github.com:Acme/Shop.git` produces `repo_slug: "Acme/Shop"` and a stable `proj-` identifier, while `/Users/maya/private/repo` produces `repo_slug: null` and never appears in `project_id`.

## Parsing and resolving budget limits

### `parse_cost_usd_to_micros`

**Converts a positive decimal USD string into exact integer micro-dollars (`1 USD = 1_000_000` micros) with zero floating-point rounding drift.**

Accepts whole numbers or decimals with up to 6 fractional digits between `0.000001` and `10000` (optional leading `$` trimmed). For example: `"2.50"` returns `{ micros: 2500000 }`, while `"0"`, `"-1"`, `"NaN"`, `"1.1234567"`, or `"10000.01"` says no with `invalid_max_cost`.

It says no when:

- the string is empty, non-numeric, `<= 0`, `> 10000`, or has more than `6` decimal places → `invalid_max_cost`

### `resolve_budget_config`

**Merges CLI budget flags over `pdd.json` `budget` defaults (`max_tokens`, `max_cost_usd`, `max_consecutive_retries`) and rejects out-of-range settings before execution.**

CLI flags override `pdd.json` defaults per field; omitted fields inherit from `pdd.json` or stay unset (`null`). Allowed ranges: `max_tokens` in `1..1_000_000_000`, `max_cost_micros` in `1..10_000_000_000`, `max_consecutive_retries` in `1..100`.

It says no when:

- any limit is outside its allowed range or `pdd.json` `budget` contains unknown keys or wrong types → `invalid_budget_config`

## Evaluating the budget circuit-breaker

### `evaluate_budget_trip`

**Checks observed run totals against configured ceilings in strict priority order and returns outcome `budget_exceeded` as soon as any ceiling is reached.**

```mermaid
flowchart TD
  A["Observed call telemetry"] --> B{"Token limit reached?"}
  B -- Yes --> T1["Trip with max_tokens"]
  B -- No --> C{"Cost limit reached?"}
  C -- Yes --> T2["Trip with max_cost"]
  C -- No --> D{"Retry cap reached?"}
  D -- Yes --> T3["Trip with max_consecutive_retries"]
  D -- No --> OK["Continue run"]
```

Check order (top to bottom):

1. `limits.max_tokens` is set and `observed.total_tokens >= limits.max_tokens` → `tripped: true`, `outcome: "budget_exceeded"`, `trigger: "max_tokens"`
2. `limits.max_cost_micros` is set and `observed.cost_micros >= limits.max_cost_micros` → `tripped: true`, `outcome: "budget_exceeded"`, `trigger: "max_cost"`
3. `limits.max_consecutive_retries` is set and `observed.consecutive_retries >= limits.max_consecutive_retries` → `tripped: true`, `outcome: "budget_exceeded"`, `trigger: "max_consecutive_retries"`
4. Otherwise → `tripped: false`, `outcome: "ok"`

For example: with `max_tokens: 50000` and `observed.total_tokens: 50000`, `evaluate_budget_trip` returns `{ tripped: true, outcome: "budget_exceeded", trigger: "max_tokens", limit: 50000, observed: 50000 }`.
