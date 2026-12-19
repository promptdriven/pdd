# Code-Space JIT session router

Decides whether each interactive or test session turn runs in verified local code or falls back to the hosted Prompt Interpreter, advances the shared session world, and summarizes turn accounting.

Running stale, unverified, or opted-out units in local code produces wrong answers and lets two-target parity checks validate local code against itself, while retrying an uncertain side effect can duplicate real work. Checking freshness on every turn, keeping one shared world revision across routes, and separating real-code savings from provider token caching keeps warm sessions fast and safe.

**In short**
- Starts when a session plans its JIT mode, routes a unit turn, records a turn outcome, or summarizes session accounting.
- Limits: supports `6` runner surfaces, checks `4` freshness states, and counts `0` AI calls for warm real-code turns versus `1` AI call for hosted-interpreter turns.
- When it says no: opted-out, undeclared, stale, unverified, or hash-mismatched turns fall back to `hosted-interpreter`, and an unknown outcome after a started side effect fails closed with `uncertain-effect` without changing the world.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/code-space-jit-router](../../.pdd/cards/cli/code-space-jit-router.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_runner_jit_mode` | `{ surface: "try-shell" \| "try-serve" \| "try-call" \| "try-page" \| "mcp" \| "check", target_mode?: "interpreter" \| "code" \| "both", no_jit?: bool, interpreter_only?: bool, server_jit_enabled?: bool }` | `{ jit_enabled: bool, forced_route: "hosted-interpreter" \| null, reason: text }` | — | — |
| `route_session_turn` | `{ unit_id: text, freshness_state: "ready" \| "stale" \| "unverified" \| "prompt-only", freshness_reason: text, jit_enabled: bool, forced_route?: "hosted-interpreter" \| null, forced_reason?: text, boundary_declared: bool, live_hash_matches: bool, world_revision: int }` | `{ unit_id: text, route: "real-code" \| "hosted-interpreter", execution_kind: "real-code" \| "hosted-interpreter", ai_calls: int, reason: text, expected_world_revision: int }` | — | — |
| `advance_session_turn` | `{ world: object, world_revision: int, turn_route: "real-code" \| "hosted-interpreter", outcome_status: "returned" \| "domain_error" \| "unknown", side_effect_started: bool, next_world?: object }` | `{ accepted: bool, world: object, world_revision: int, retry_allowed: bool, fallback_allowed: bool, error_code: text \| null }` | — | — |
| `summarize_session_accounting` | `{ turns: { unit_id: text, execution_kind: "real-code" \| "hosted-interpreter", ai_calls: int, reason: text }[], provider_cached_token_pct?: int \| null }` | `{ total_turns: int, real_code_turns: int, hosted_interpreter_turns: int, ai_calls_spent: int, ai_calls_saved: int, provider_cached_token_pct: int \| null, fallback_reasons: text[] }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One mixed session from start to finish

Maya starts an interactive `try-shell` session on a warm repository with no opt-out flags, so JIT mode enables real-code routing with reason `enabled`. Her first `hanoi` turn is `ready` with a declared boundary and matching live hash, so it routes to `real-code` with `0` AI calls and advances `world_revision` from `0` to `1`. Her next move is illegal and returns `domain_error`, leaving the board and `world_revision` at `1`. Mid-session Maya edits the `payments` prompt, so `payments` flips to `hosted-interpreter` with reason `prompt-changed` and `1` AI call while advancing the same shared world to revision `2`. Her sibling `orders` unit stays `ready` and continues on `real-code` with `0` AI calls at revision `2`. **Every turn checks opt-outs and freshness independently, while both routes read and advance one shared world revision.**

## Planning runner JIT mode

### `plan_runner_jit_mode`

A session runner asks whether Code-Space JIT routing is enabled for this run or forced to the hosted interpreter.

**All six runner surfaces (`try-shell`, `try-serve`, `try-call`, `try-page`, `mcp`, and `check`) enable real-code routing by default unless an explicit opt-out, two-target parity mode, or server kill switch forces `hosted-interpreter`.**

Omitted or `null` values for `no_jit` and `interpreter_only` count as `false`. An omitted or `null` value for `server_jit_enabled` counts as `true`. An omitted or `null` `target_mode` behaves like `"interpreter"`. Read the rules below from top to bottom; the first matching row decides the answer:

| # | Condition | `jit_enabled` | `forced_route` | `reason` |
|---|---|---|---|---|
| 1 | `no_jit` is `true` | `false` | `hosted-interpreter` | `no-jit-flag` |
| 2 | `interpreter_only` is `true` | `false` | `hosted-interpreter` | `interpreter-only-flag` |
| 3 | `target_mode` is `both` | `false` | `hosted-interpreter` | `target-both-parity` |
| 4 | `server_jit_enabled` is `false` | `false` | `hosted-interpreter` | `server-jit-disabled` |
| 5 | Otherwise (any of the six surfaces, including `target_mode` set to `interpreter` or `code`) | `true` | `null` | `enabled` |

Two-target parity mode (`target_mode` set to `both`) always forces the prompt side onto `hosted-interpreter` so local code never validates itself. For example, a `check` run with `target_mode: "both"` and `server_jit_enabled: true` returns `jit_enabled: false`, `forced_route: "hosted-interpreter"`, and `reason: "target-both-parity"`.

## Routing each unit turn

### `route_session_turn`

Before running a unit turn, the runner asks whether to invoke local real code or fall back to the hosted Prompt Interpreter, and echoes `unit_id` and `expected_world_revision` equal to the incoming `world_revision`.

**Only a turn with JIT enabled, no forced route, a declared boundary, freshness state `ready`, and a matching live hash runs as `real-code` with `0` AI calls.**

```mermaid
flowchart TD
  A["A session turn arrives"] --> B{"JIT enabled and unforced?"}
  B -- No --> H["Run on hosted interpreter"]
  B -- Yes --> C{"Boundary declared?"}
  C -- No --> H
  C -- Yes --> D{"Unit ready and live hash matches?"}
  D -- No --> H
  D -- Yes --> R["Run real code with zero AI calls"]
```

Read the checks below from top to bottom; the first matching row decides `route`, `execution_kind`, `ai_calls`, and `reason`. Every fallback row sets both `route` and `execution_kind` to `hosted-interpreter` with `ai_calls: 1`. Only the final row sets both `route` and `execution_kind` to `real-code` with `ai_calls: 0`.

| # | Condition | `route` & `execution_kind` | `ai_calls` | `reason` |
|---|---|---|---|---|
| 1 | `jit_enabled` is `false`, or `forced_route` is `hosted-interpreter` | `hosted-interpreter` | `1` | `forced_reason` if non-empty, else `jit-disabled` |
| 2 | `boundary_declared` is `false` | `hosted-interpreter` | `1` | `undeclared-boundary` |
| 3 | `freshness_state` is `prompt-only` | `hosted-interpreter` | `1` | `no-code` |
| 4 | `freshness_state` is `stale` | `hosted-interpreter` | `1` | `freshness_reason` verbatim (such as `prompt-changed` or `dependency-stale`) |
| 5 | `freshness_state` is `unverified` | `hosted-interpreter` | `1` | `code-unverified` |
| 6 | `live_hash_matches` is `false` | `hosted-interpreter` | `1` | `code-hash-mismatch` |
| 7 | Otherwise (`freshness_state` is `ready`, `boundary_declared` is `true`, and `live_hash_matches` is `true`) | `real-code` | `0` | `fresh` |

When `forced_reason` is omitted, `null`, or the empty string `""`, row 1 uses `jit-disabled`. Routing each unit independently lets one edited unit fall back while untouched sibling units stay on local code. For example, after a mid-session edit marks `payments` as `stale` with `freshness_reason: "prompt-changed"` at `world_revision: 1`, `payments` routes to `hosted-interpreter` with `ai_calls: 1` and `reason: "prompt-changed"`, while sibling `orders` with `freshness_state: "ready"` routes to `real-code` with `ai_calls: 0` and `reason: "fresh"`.

## Advancing the shared world safely

### `advance_session_turn`

After a turn finishes on either `real-code` or `hosted-interpreter`, the runner submits the outcome so the session can either advance the authoritative `world` and `world_revision` or reject the transition safely.

**An unknown outcome after a side effect has already started always fails closed with `uncertain-effect`, keeping the world unchanged and forbidding both retry and fallback.**

Both routes follow the same transition rules so mixed `real-code` and `hosted-interpreter` turns share one authoritative `world` and one monotonic `world_revision`. Read the rules below from top to bottom; the first matching row decides the result:

| # | Condition | `accepted` | `world` | `world_revision` | `retry_allowed` | `fallback_allowed` | `error_code` |
|---|---|---|---|---|---|---|---|
| 1 | `outcome_status` is `unknown` and `side_effect_started` is `true` | `false` | unchanged | unchanged | `false` | `false` | `uncertain-effect` |
| 2 | `outcome_status` is `unknown` and `side_effect_started` is `false` | `false` | unchanged | unchanged | `true` | `true` | `execution-unknown` |
| 3 | `outcome_status` is `domain_error` | `true` | unchanged | unchanged | `false` | `false` | `null` |
| 4 | `outcome_status` is `returned` | `true` | `next_world` if given and non-`null`, else incoming `world` | `world_revision + 1` | `false` | `false` | `null` |

Failing closed in row 1 stops the runner from replaying or silently switching routes when an external effect may already have occurred. A `domain_error` in row 3 is a valid domain refusal, so it is accepted without mutating state or bumping the revision. For example, an illegal `hanoi move B C` at `world_revision: 1` returns `accepted: true`, leaves the board and `world_revision: 1` unchanged, and returns `error_code: null`; a timeout with `outcome_status: "unknown"` and `side_effect_started: true` at `world_revision: 2` returns `accepted: false`, `retry_allowed: false`, `fallback_allowed: false`, `error_code: "uncertain-effect"`, and keeps `world_revision: 2` unchanged.

## Summarizing turn and AI-call accounting

### `summarize_session_accounting`

At the end of a session or checkpoint, the runner passes the recorded turn list and optional provider prompt-cache percentage to get exact route counts, AI-call totals, and fallback reasons.

**Warm real-code turns are counted separately from provider prompt-cache hits, so `provider_cached_token_pct` is never added to `ai_calls_saved`.**

Compute every summary field from the `turns` array (which may be empty):

- `total_turns` is the number of entries in `turns` (`0` when empty).
- `real_code_turns` is the count of entries with `execution_kind` equal to `real-code`.
- `hosted_interpreter_turns` is the count of entries with `execution_kind` equal to `hosted-interpreter`.
- `ai_calls_spent` is the sum of `ai_calls` across all entries in `turns`, clamping any negative entry to `0` before adding.
- `ai_calls_saved` equals `real_code_turns`, because each warm `real-code` turn avoids `1` provider AI call.
- `provider_cached_token_pct` copies the input value unchanged (`null` when omitted or `null`), because provider token caching still invokes the model and does not represent zero-AI local execution.
- `fallback_reasons` is the ascending alphabetically sorted list of unique `reason` strings from entries whose `execution_kind` is `hosted-interpreter` (`[]` when there are no hosted-interpreter turns).

For example, a session with `2` `real-code` turns (`0` AI calls each) and `2` `hosted-interpreter` turns (`1` AI call each, reasons `prompt-changed` and `code-unverified`) plus `provider_cached_token_pct: 95` returns `total_turns: 4`, `real_code_turns: 2`, `hosted_interpreter_turns: 2`, `ai_calls_spent: 2`, `ai_calls_saved: 2`, `provider_cached_token_pct: 95`, and `fallback_reasons: ["code-unverified", "prompt-changed"]`.
