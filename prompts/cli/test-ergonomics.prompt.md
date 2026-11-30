# Test ergonomics decision core

Provide pure deterministic option planning, unresolved batch row selection, auto-reconciliation preflight planning, and single-scenario sibling-criteria classification for `pdd test`. Perform zero filesystem, Git, network, or AI I/O and never mutate caller inputs.

## Dependencies

None.

## Domain decisions

### Shared invariants and format guards

- All four decision operations accept missing or `undefined` optional fields fail-closed without throwing on malformed input (normalizing non-arrays to `[]` and non-objects to `{}`), and never mutate inputs.
- **Batch ID format (`isValidBatchId`):** Valid local batch IDs match `^\d{8}-\d{6}-[a-z0-9]{4}$`. Reject non-strings, whitespace-padded strings, and malformed values with exit code `2`.
- **Safe scenario path (`isSafeScenarioPath`):** Accept only non-empty strings without leading `/`, Windows drive prefix (`^[A-Za-z]:`), `\`, ASCII control characters (`\x00-\x1f`, `\x7f`), or empty, `.`, `..`, or `.git` (case-insensitive) segments. Place unsafe paths in `invalid_paths` and never enqueue them for retry.

### Option precedence and compatibility (`planTestErgonomicsOptions`)

Inspect `{ words, options }` (`words`: string operands array; `options`: parsed CLI flags mapped to boolean, string, or number values) in order:

| Order | Condition | `mode` | Allowed flags | Failure outcome |
|---|---|---|---|---|
| 1 | `--retry-unresolved` present | `"retry-unresolved"` | `--retry-unresolved`, `--json`, `--details`, `--timeout`, `--batch-timeout`, `--max-calls`, `--max-total-calls`, `--no-restart-replacement`, `--fresh`, `--cache-clear` | Exit `2` on invalid batch ID, any operand in `words`, or disallowed option |
| 2 | `--affected` is `true` and `--files` is `true` | `"affected-files"` | `--affected`, `--files`, `--json`, `--app-map` | Exit `2` on any operand in `words` or disallowed option |
| 3 | `--affected` and `--files` both present (not `undefined`) with either not `true` | `"invalid"` | None | Exit `2` |
| 4 | All other inputs | `"passthrough"` | Caller-owned | `handled: false`, `exit_code: 0` |

- Reject combining `--retry-unresolved` with `--affected` or `--files` as `"invalid"` (exit `2`).
- Return a fresh record: `"affected-files"` sets `ai_calls` to `0`; `"retry-unresolved"` sets `batch_id` and puts all allowed flags except `--retry-unresolved` into `forwarded_options` (normalizing `--json` boolean); `"invalid"` sets `handled: true`, `exit_code: 2`, `ai_calls: 0`, and a single non-empty diagnostic sentence in `error`.

### Unresolved batch row selection (`selectUnresolvedBatchTests`)

```mermaid
flowchart TD
  R["Inspect row"] --> S{"Safe path?"}
  S -- "No" --> I["Record invalid path"]
  S -- "Yes" --> E["Resolve effective state"]
  E --> P{"Passed cleanly?"}
  P -- "No" --> T["Add to retry tests"]
  P -- "Yes" --> D{"Later non-passed duplicate?"}
  D -- "Yes" --> T
  D -- "No" --> K["Keep in passed tests"]
```

Each row in `rows` has `{ test, state, recovery_state, note_code, request_ids, failed_check_count, refusal_count }` (optional fields default to `null`, `0`, or `[]`). `receipts_by_id` optionally maps a request ID to a terminal receipt state (`"passed"`, `"failed"`, `"refused"`, `"unknown"`, `"not_run"`, etc.).

- **Receipt override:** If the row's latest request ID (last element of `request_ids`) maps in `receipts_by_id` to `"passed"`, `"failed"`, or `"refused"`, that receipt state overrides stale open states (`"sending"`, `"queued"`, `"running"`, `"waiting"`, `"unknown"`, `"partial"`).
  - Never override when `note_code` is `"criteria-not-checked"`, `failed_check_count > 0`, or `refusal_count > 0`.
- **Fallback state:** Without an applicable receipt override, use `recovery_state` when it is a non-empty string, else `state`.
- **Passed rule:** A row is **passed** only when effective state is `"passed"`, `note_code` is not `"criteria-not-checked"`, `failed_check_count` is `0`, and `refusal_count` is `0`.
- Every other row (`"partial"`, `"unknown"`, `"not_run"`, `"not run"`, `"failed"`, `"refused"`, `"sending"`, `"queued"`, `"running"`, `"waiting"`, `"ready"`, or missing/unrecognized) is **non-passed** and enters `retry_tests` (first-seen order, deduplicated).
- Across duplicate `test` paths in `rows`, any non-passed occurrence wins over an earlier passed occurrence.
- Set `skipped_count` to `passed_tests` length and `all_passed` to `true` only when both `retry_tests` and `invalid_paths` are empty.

### Auto-reconciliation preflight planning (`planAutoReconcile`)

Each item in `stale_batches` is `{ batch_id, expired_count, within_ttl_count }` for prior unresolved batches of the current repository.

- **Non-dispatch flags:** `--files`, `--app-map`, `--explain-bindings`, `--read`, `--retry`, `--retry-unresolved`, `--reconcile`, `--reconcile-stale`, `--request`, `--screen`, `--drawing`, `--look`, `--lint`, `--local`, `--emit-v1`, `--write`, `--bind-criteria`, `--target`.

Evaluate in order:

| Condition | `should_reconcile` | `reason` | Output fields |
|---|---|---|---|
| Any non-dispatch flag is present (neither `undefined` nor `false`) | `false` | `"non-dispatch-mode"` | `stale_batches: []`, `expired_count: 0`, `within_ttl_count: 0`, `timeout_ms: 0` |
| No valid `batch_id` remains with `expired_count + within_ttl_count > 0` | `false` | `"no-stale-reservations"` | `stale_batches: []`, `expired_count: 0`, `within_ttl_count: 0`, `timeout_ms: 0` |
| Otherwise | `true` | `"stale-reservations-present"` | Deduplicated ASCII-sorted `batch_id` list, summed non-negative integer `expired_count` and `within_ttl_count`, clamped `timeout_ms` |

- Parse `timeout_ms` from positive finite `configured_timeout_ms`, else `default_timeout_ms`, else `AUTO_RECONCILE_DEFAULT_TIMEOUT_MS`, clamped to integer `[AUTO_RECONCILE_MIN_TIMEOUT_MS, AUTO_RECONCILE_MAX_TIMEOUT_MS]`.

### Single-scenario sibling-criteria classification (`classifyTargetedScenarioCriteria`)

All inputs are string arrays except `target_test_path` (string):

- `is_targeted_slice` is `true` only when `explicit_scenario_paths` contains `target_test_path`.
- Deduplicate `story_criteria_ids` preserving order. Let `ownSet` be its members in `own_checked_ids` and `siblingSet` its members in `sibling_checked_ids`.
- `sibling_covered_ids` are members of `story_criteria_ids` outside `ownSet` and inside `siblingSet`; `uncovered_ids` are members outside both `ownSet` and `siblingSet`.
- `can_pass_as_targeted_slice` is `true` only when `is_targeted_slice` is `true`, `story_criteria_ids` is non-empty, `ownSet` is non-empty, and `uncovered_ids` is empty.

## Operations

Owned module: `src/core/test-ergonomics.mjs`

| Constant | Value |
|---|---|
| `AUTO_RECONCILE_DEFAULT_TIMEOUT_MS` | `10000` |
| `AUTO_RECONCILE_MIN_TIMEOUT_MS` | `100` |
| `AUTO_RECONCILE_MAX_TIMEOUT_MS` | `60000` |

| Operation | Input | Output | Errors |
|---|---|---|---|
| `isValidBatchId` | `value` | Boolean | None |
| `isSafeScenarioPath` | `value` | Boolean | None |
| `planTestErgonomicsOptions` | `{ words, options }` | `{ handled, mode, exit_code, ai_calls, error, batch_id, forwarded_options }` | None |
| `selectUnresolvedBatchTests` | `{ batch_id, rows, receipts_by_id }` | `{ batch_id, retry_tests, passed_tests, skipped_count, all_passed, invalid_paths }` | None |
| `planAutoReconcile` | `{ options, stale_batches, default_timeout_ms, configured_timeout_ms }` | `{ should_reconcile, reason, stale_batches, expired_count, within_ttl_count, timeout_ms }` | None |
| `classifyTargetedScenarioCriteria` | `{ explicit_scenario_paths, target_test_path, story_criteria_ids, own_checked_ids, sibling_checked_ids }` | `{ is_targeted_slice, own_checked_count, sibling_covered_ids, uncovered_ids, can_pass_as_targeted_slice }` | None |
