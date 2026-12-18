# Code-Space JIT freshness and real-code dispatch

Tracks whether owned code files in any language still match their prompts, dependencies, and verified Stories, and decides when a unit can run locally through real code instead of the hosted Prompt Interpreter.

Running compiled code after a prompt or dependency edit silently executes outdated behavior. Checking four content hashes before every dispatch and re-verifying hand-edited code keeps local execution fast while failing closed whenever code is stale, unverified, or drifted on disk.

**In short**
- Starts when `@promptdriven/runtime-client` or `pdd jit status` classifies an owned code unit, gates a `real-code` call, or summarizes workspace readiness across languages.
- Limits: tracks 4 hashes per unit (prompt, dependency closure, code, and verified Story) in git-ignored `.pdd/code-jit.json` over 4 universal boundaries (`cli`, `http`, `mcp`, `port`).
- When it says no: any stale, unverified, prompt-only, undeclared-boundary, or hash-drifted call falls back to `hosted-interpreter` with one refusal code and runs no local code.

![Inputs, outputs and dependencies of cli/code-space-jit](../../.pdd/cards/cli/code-space-jit.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_code_unit_freshness` | `{ unit_id: text, prompt_path: text, code_paths: text[], current_prompt_hash: text, current_closure_hash: text, current_code_hash?: text, record?: { prompt_hash: text, dependency_closure_hash: text, code_hash: text, last_verified_story_hash: text, verified_at: text }, current_story_hash: text }` | `{ unit_id: text, state: "ready" \| "stale" \| "unverified" \| "prompt-only", route: "real-code" \| "hosted-interpreter", reason: text, auto_verify_story: bool }` | — | — |
| `plan_execute_real_dispatch` | `{ unit_id: text, boundary: "cli" \| "http" \| "mcp" \| "port", declared_boundaries: text[], freshness_state: "ready" \| "stale" \| "unverified" \| "prompt-only", expected_code_hash: text, live_code_hash: text, auto_verify_passed?: bool }` | `{ execute: bool, route: "real-code" \| "hosted-interpreter", refusal_code: text or null, stamped_ready: bool }` | — | — |
| `summarize_code_jit_status` | `{ units: { unit_id: text, prompt_path: text, language: text, state: "ready" \| "stale" \| "unverified" \| "prompt-only", reason: text }[], real_code_calls_saved: int }` | `{ total_units: int, ready_count: int, stale_count: int, unverified_count: int, prompt_only_count: int, real_code_calls_saved: int, units: { unit_id: text, prompt_path: text, language: text, state: text, reason: text }[] }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One multi-language workspace run with Dana

Dana maintains a three-unit workspace with `auth` in JS (`src/auth.mjs`), `orders` in Python (`src/orders.py`), and `payments` in Rust (`src/payments.rs`), discovered from `Prompt:` headers and `pdd.json` code targets with local verification state stored in git-ignored `.pdd/code-jit.json`. When all four hashes for `payments` match its saved record, freshness marks `payments` as `ready` and dispatch lets `@promptdriven/runtime-client` execute it locally over `cli` instead of calling the hosted Prompt Interpreter. Dana then edits `prompts/payments.prompt.md`, which flips only `payments` to `stale` (`prompt-changed`) while `auth` and `orders` stay `ready`. Next, Dana hand-edits `src/auth.mjs` without touching its prompt, so `auth` becomes `unverified` (`code-changed`) and requests an automatic local Story check; once that check passes, dispatch stamps `auth` ready and runs it locally. Dana runs `pdd jit status` and sees 3 units sorted alphabetically (`auth`, `orders`, `payments`) with 2 ready, 1 stale, and 14 AI calls saved. **Only units whose live code still matches their verified prompt, dependencies, and Story run locally; every other unit routes to `hosted-interpreter`.**

## Tracking freshness across languages

### `classify_code_unit_freshness`

A caller inspects one owned code unit in any language (such as JS/Node, Python, Rust, Go, or Swift) and compares its live hashes against its saved `.pdd/code-jit.json` record to decide its freshness state and execution route.

**Prompt and dependency edits always mark a unit `stale` without auto-verification, while missing records or code and Story edits mark it `unverified` so local Story tests can re-check it.**

```mermaid
flowchart TD
  A["Inspect owned unit"] --> B{"Code files present?"}
  B -- No --> P["Prompt only on interpreter"]
  B -- Yes --> C{"Verified record saved?"}
  C -- No --> U["Unverified needs Story check"]
  C -- Yes --> D{"Prompt and dependencies match?"}
  D -- No --> S["Stale on interpreter"]
  D -- Yes --> E{"Code and Story match?"}
  E -- No --> U
  E -- Yes --> R["Ready for real code"]
```

Echo `unit_id` unchanged and return the first matching row from this top-to-bottom table:

| # | Condition | `state` | `route` | `reason` | `auto_verify_story` |
|---|---|---|---|---|---|
| 1 | `code_paths` is empty (`[]`), or `current_code_hash` is missing, `null`, or empty (`""`) | `prompt-only` | `hosted-interpreter` | `no-code` | `false` |
| 2 | `record` is missing or `null` | `unverified` | `hosted-interpreter` | `never-verified` | `true` |
| 3 | `current_prompt_hash` differs from `record.prompt_hash` | `stale` | `hosted-interpreter` | `prompt-changed` | `false` |
| 4 | `current_closure_hash` differs from `record.dependency_closure_hash` | `stale` | `hosted-interpreter` | `dependency-stale` | `false` |
| 5 | `current_code_hash` differs from `record.code_hash` | `unverified` | `hosted-interpreter` | `code-changed` | `true` |
| 6 | `current_story_hash` differs from `record.last_verified_story_hash` | `unverified` | `hosted-interpreter` | `story-changed` | `true` |
| 7 | All four hashes match `record` | `ready` | `real-code` | `fresh` | `false` |

Rules 3 and 4 run before rule 5 because changing a prompt or a linked contract invalidates existing code even if the code file also changed. For example, if Dana edits both `prompts/payments.prompt.md` and `src/payments.rs`, `classify_code_unit_freshness` returns `stale` with `reason` `prompt-changed` and `auto_verify_story` `false`.

## Gating real-code dispatch

### `plan_execute_real_dispatch`

Before `@promptdriven/runtime-client` invokes a unit's `real-code` runner over a declared `cli`, `http`, `mcp`, or `port` boundary, this gate checks boundary permission, freshness state, live code hash integrity, and any automatic Story verification result.

**The dispatch gate fails closed on every refusal, returning `execute` `false`, `route` `hosted-interpreter`, `stamped_ready` `false`, and one refusal code.**

Return `{ execute, route, refusal_code, stamped_ready }` from the first matching row in this strict top-to-bottom table:

| # | Condition | `execute` | `route` | `refusal_code` | `stamped_ready` |
|---|---|---|---|---|---|
| 1 | `boundary` is not an exact element of `declared_boundaries` | `false` | `hosted-interpreter` | `undeclared-boundary` | `false` |
| 2 | `freshness_state` is `prompt-only` | `false` | `hosted-interpreter` | `no-code` | `false` |
| 3 | `freshness_state` is `stale` (even when `auto_verify_passed` is `true`) | `false` | `hosted-interpreter` | `stale-unit` | `false` |
| 4a | `freshness_state` is `unverified` and `live_code_hash` differs from `expected_code_hash` | `false` | `hosted-interpreter` | `code-hash-mismatch` | `false` |
| 4b | `freshness_state` is `unverified`, `live_code_hash` matches `expected_code_hash`, and `auto_verify_passed` is `true` | `true` | `real-code` | `null` | `true` |
| 4c | `freshness_state` is `unverified`, `live_code_hash` matches `expected_code_hash`, and `auto_verify_passed` is `false`, `null`, or omitted | `false` | `hosted-interpreter` | `verification-failed` | `false` |
| 5a | `freshness_state` is `ready` and `live_code_hash` differs from `expected_code_hash` | `false` | `hosted-interpreter` | `code-hash-mismatch` | `false` |
| 5b | `freshness_state` is `ready` and `live_code_hash` matches `expected_code_hash` | `true` | `real-code` | `null` | `false` |

Rule 3 ignores `auto_verify_passed` because stale code implements an older prompt contract and must never be promoted or executed. Rules 4a and 5a catch last-moment disk edits right before execution. For example, if `payments` is `ready` on `cli` with expected hash `code-pay-1` but `live_code_hash` is `code-pay-drifted`, dispatch refuses with `code-hash-mismatch` and routes to `hosted-interpreter`.

## Reporting workspace readiness

### `summarize_code_jit_status`

`pdd jit status` calls this summary to present per-unit readiness, exact reasons, state totals, and local AI calls saved across every language in the workspace.

**Status output sorts units lexicographically by `unit_id`, counts each freshness state, and clamps negative `real_code_calls_saved` to `0`.**

- Sort `units` in ascending lexicographical (ASCII/UTF-8 code-point) order by `unit_id`, preserving each entry's exact `{ unit_id, prompt_path, language, state, reason }` fields.
- Set `total_units` to the number of entries in `units`, `ready_count` to the count with `state` `ready`, `stale_count` to the count with `state` `stale`, `unverified_count` to the count with `state` `unverified`, and `prompt_only_count` to the count with `state` `prompt-only`.
- Set `real_code_calls_saved` to `0` when the input integer is less than `0`; otherwise keep the input integer unchanged.

For example, given `payments` (`stale`, `rust`, `prompt-changed`), `auth` (`ready`, `js`, `fresh`), and `orders` (`ready`, `python`, `fresh`) with `real_code_calls_saved` `14`, the summary returns `total_units` `3`, `ready_count` `2`, `stale_count` `1`, `unverified_count` `0`, `prompt_only_count` `0`, `real_code_calls_saved` `14`, and `units` ordered `auth`, `orders`, `payments`.
