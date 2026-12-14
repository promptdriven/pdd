# Test ergonomics decision core

Plans `pdd test` ergonomics flags (`--affected --files`, plus the refused `--retry-unresolved` form and `--lf` with `--fresh` or `--cache-clear`), chooses non-passed rows from saved batches, decides when to auto-reconcile stale reservations, and checks whether a targeted companion scenario covers its Story alongside siblings.

Developers rely on fast dry runs, targeted retries, and single-file slices during tight feedback loops. Bad flag combinations, unsafe scenario paths, or unguarded single-file runs could spend unneeded AI calls, drop failed tests during retry, or mark an incomplete Story as passed.

**In short**
- Starts when `pdd test` parses ergonomics flags, classifies a saved batch, checks for stale reservations before dispatch, or grades a targeted companion scenario.
- Limits: batch IDs match `^\d{8}-\d{6}-[a-z0-9]{4}$`, auto-reconcile timeouts clamp to `[100, 60000]` ms (default `10000` ms), zero I/O, and zero AI calls.
- When it says no: bad flags or batch IDs, `--retry-unresolved`, and `--lf` with `--fresh` or `--cache-clear` exit `2` with `0` AI calls, unsafe paths move into `invalid_paths`, and any uncovered Story criterion blocks a targeted slice from passing.

![Inputs, outputs and dependencies of cli/test-ergonomics](../../.pdd/cards/cli/test-ergonomics.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `planTestErgonomicsOptions` | `{ words: text[], options }` | `{ handled: bool, mode, exit_code: int, ai_calls: int, error?, batch_id?, forwarded_options }` | — | — |
| `selectUnresolvedBatchTests` | `{ batch_id: text, rows, receipts_by_id? }` | `{ batch_id, retry_tests: text[], passed_tests: text[], skipped_count: int, all_passed: bool, invalid_paths: text[] }` | — | — |
| `planAutoReconcile` | `{ options, stale_batches, default_timeout_ms?, configured_timeout_ms? }` | `{ should_reconcile: bool, reason, stale_batches: text[], expired_count: int, within_ttl_count: int, timeout_ms: int }` | — | — |
| `classifyTargetedScenarioCriteria` | `{ explicit_scenario_paths: text[], target_test_path: text, story_criteria_ids: text[], own_checked_ids: text[], sibling_checked_ids: text[] }` | `{ is_targeted_slice: bool, own_checked_count: int, sibling_covered_ids: text[], uncovered_ids: text[], can_pass_as_targeted_slice: bool }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One recovery run from start to finish

Clara ran a 5-scenario check batch `20261125-100000-ab12` where `tests/calc.json` passed and 4 other scenarios ended as `partial`, `unknown`, `not_run`, and `failed`. She runs `pdd test --retry-unresolved 20261125-100000-ab12`. The option planner refuses it before any network call with `mode: "invalid"`, `exit_code: 2`, and `ai_calls: 0`, because the runtime client cannot retry unresolved rows and would otherwise run every Story again. The error tells her to run `pdd test --reconcile 20261125-100000-ab12`, then `pdd test --retry 20261125-100000-ab12` for unstarted checks or `pdd test --lf` for failed Stories. Batch row selection still splits the saved rows: it skips `tests/calc.json` (`skipped_count: 1`) and lists the 4 non-passed scenarios in first-seen order, but `pdd test` sends none of them. Auto-reconcile sees `--retry-unresolved` is a non-dispatch route and skips preflight work with `timeout_ms: 0`. **Every decision here is pure, never mutates caller inputs, and normalizes missing optional arrays or objects without throwing.**

## Shared ID and path guards

A valid local batch ID is a string matching `^\d{8}-\d{6}-[a-z0-9]{4}$` with no surrounding whitespace. A safe repo-relative scenario path is non-empty, has no leading `/`, no Windows drive prefix, no backslashes, no ASCII control characters, and no empty, `.`, `..`, or `.git` (case-insensitive) segments.

**Unsafe scenario paths never enter `retry_tests`; they are isolated into `invalid_paths`.**

For example: `20261125-100000-ab12` is a valid batch ID, while `"not-a-batch"` or `" 20261125-100000-ab12 "` is rejected with exit `2`; and `../escape.json` or `.git/x.json` lands in `invalid_paths`.

## Planning flags and retries

### `planTestErgonomicsOptions`

Classifies `--retry-unresolved`, `--lf` with `--fresh` or `--cache-clear`, and `--affected --files` flag combinations before authentication or network work and returns `{ handled, mode, exit_code, ai_calls, error, batch_id, forwarded_options }`.

**Read these five cases from top to bottom; the first match decides the mode and whether the caller stops with exit `2`.**

| # | Case | `mode` | Allowed flags | Failure outcome |
|---|---|---|---|---|
| 1 | `--retry-unresolved` is present, with any value | `"invalid"` | None | `handled: true`, `exit_code: 2`, `ai_calls: 0`, one `error` sentence naming `pdd test --reconcile BATCH`, `pdd test --retry BATCH`, and `pdd test --lf` |
| 2 | `--lf` is present with `--fresh`, `--cache-clear`, or both | `"invalid"` | None | `handled: true`, `exit_code: 2`, `ai_calls: 0`, one `error` sentence naming `pdd test --lf` and `pdd test --cache-clear` |
| 3 | `--affected` is `true` and `--files` is `true` | `"affected-files"` | `--affected`, `--files`, `--json`, optional screen-map path flag | Any operand in `words` or any other option → `mode: "invalid"`, `handled: true`, `exit_code: 2`, `ai_calls: 0`, one non-empty `error` sentence |
| 4 | `--affected` and `--files` are both present, with either not `true` | `"invalid"` | None | `handled: true`, `exit_code: 2`, `ai_calls: 0`, one non-empty `error` sentence |
| 5 | All other inputs | `"passthrough"` | Caller-owned | `handled: false`, `exit_code: 0`, `error: null` |

On a valid `"affected-files"` plan, `handled` is `true`, `exit_code` is `0`, `ai_calls` is `0`, and `error` is `null`. `--retry-unresolved` is refused because the runtime client cannot retry unresolved rows and would otherwise run every Story again. `--lf` with `--fresh` or `--cache-clear` is refused because both clear the test cache that `--lf` reads, which would drop `--lf` without a word.

For example: `{ words: [], options: { "--affected": true, "--files": true, "--json": true } }` returns `handled: true`, `mode: "affected-files"`, `exit_code: 0`, `ai_calls: 0`, `error: null`; whereas `{ words: [], options: { "--retry-unresolved": "not-a-batch" } }` or `{ words: [], options: { "--lf": true, "--cache-clear": true } }` returns `handled: true`, `mode: "invalid"`, `exit_code: 2`, `ai_calls: 0`, and a non-null `error`.

### `selectUnresolvedBatchTests`

Splits a saved check batch into confirmed passed tests (`passed_tests`) and non-passed tests needing retry (`retry_tests`), returning `{ batch_id, retry_tests, passed_tests, skipped_count, all_passed, invalid_paths }`. While `--retry-unresolved` is refused, `pdd test` sends none of the `retry_tests`.

**A row counts as passed only when its effective state is `"passed"`, `note_code` is not `"criteria-not-checked"`, `failed_check_count` is `0`, and `refusal_count` is `0`.**

To find each row's effective state: look up the row's latest `request_ids` entry in `receipts_by_id`. A terminal receipt (`"passed"`, `"failed"`, or `"refused"`) overrides an open state (`sending`, `queued`, `running`, `waiting`, `unknown`, `partial`), except when `note_code` is `"criteria-not-checked"`, `failed_check_count > 0`, or `refusal_count > 0`. Without an applicable terminal receipt, use non-empty `recovery_state`, else `state`.

Valid-path rows that pass go into `passed_tests`; every other valid-path row goes into `retry_tests` in first-seen deduplicated order. If the same `test` path appears twice and either occurrence is non-passed, the non-passed status wins and moves it to `retry_tests`. `skipped_count` equals the length of `passed_tests`. `all_passed` is `true` only when both `retry_tests` and `invalid_paths` are empty.

For example: `tests/other.json` has `state: "unknown"` and `request_ids: ["req-2"]`, and `receipts_by_id["req-2"]` is `"passed"` with `0` failed checks and `0` refusals. Its effective state resolves to `"passed"`, so it moves into `passed_tests` and `retry_tests` stays empty (`all_passed: true`).

## Auto-reconciliation and targeted slices

### `planAutoReconcile`

Decides whether a new check batch should reconcile stale reservations first and computes its bounded wait timeout, returning `{ should_reconcile, reason, stale_batches, expired_count, within_ttl_count, timeout_ms }`.

**Non-dispatch routes and clean repositories with zero stale reservations trigger zero reconciliation work.**

Check these three cases from top to bottom:

1. Any non-dispatch flag is active (`--files`, `--explain-bindings`, `--read`, `--retry`, `--retry-unresolved`, `--reconcile`, `--reconcile-stale`, `--request`, `--screen`, `--drawing`, `--look`, `--lint`, `--bind-criteria`, `--target`, or the screen-map path flag) → `should_reconcile: false`, `reason: "non-dispatch-mode"`, `stale_batches: []`, `expired_count: 0`, `within_ttl_count: 0`, `timeout_ms: 0`.
2. Filter `stale_batches` to valid batch IDs where `expired_count + within_ttl_count > 0`, deduplicate, and sort in ASCII order. If none remain → `should_reconcile: false`, `reason: "no-stale-reservations"`, `stale_batches: []`, `expired_count: 0`, `within_ttl_count: 0`, `timeout_ms: 0`.
3. Otherwise choose `timeout_ms` from positive finite `configured_timeout_ms`, else positive finite `default_timeout_ms`, else `10000`, clamped to `[100, 60000]`, and return `should_reconcile: true`, `reason: "stale-reservations-present"`, the sorted `stale_batches` IDs, summed `expired_count`, summed `within_ttl_count`, and `timeout_ms`.

For example: with `stale_batches` containing `20261125-205000-st01` (`within_ttl_count: 1`) and `20261120-100000-st02` (`expired_count: 2`), `default_timeout_ms: 10000`, and `configured_timeout_ms: null`, the plan returns `should_reconcile: true`, `stale_batches: ["20261120-100000-st02", "20261125-205000-st01"]`, `expired_count: 2`, `within_ttl_count: 1`, and `timeout_ms: 10000`.

### `classifyTargetedScenarioCriteria`

Checks whether a single explicitly targeted companion scenario may pass when sibling scenarios cover the remaining Story criteria, returning `{ is_targeted_slice, own_checked_count, sibling_covered_ids, uncovered_ids, can_pass_as_targeted_slice }`.

**A targeted slice passes only when it is explicitly targeted, checks at least one Story criterion itself, and leaves zero Story criteria uncovered across itself and its siblings.**

`is_targeted_slice` is `true` only when `explicit_scenario_paths` contains `target_test_path`. Deduplicate `story_criteria_ids` keeping their original order and partition them into:

- criteria in `own_checked_ids` (counted in `own_checked_count`);
- criteria not in `own_checked_ids` but in `sibling_checked_ids` (`sibling_covered_ids`);
- criteria in neither list (`uncovered_ids`).

`can_pass_as_targeted_slice` is `true` only when `is_targeted_slice` is `true`, `story_criteria_ids` is non-empty, `own_checked_count > 0`, and `uncovered_ids` is empty.

For example: targeting `tests/split.a.json` on criteria `["AC1", "AC2"]` with `own_checked_ids: ["AC1"]` and `sibling_checked_ids: ["AC2"]` returns `can_pass_as_targeted_slice: true` and `sibling_covered_ids: ["AC2"]`; clearing `sibling_checked_ids` to `[]` flips `can_pass_as_targeted_slice` to `false` with `uncovered_ids: ["AC2"]`.
