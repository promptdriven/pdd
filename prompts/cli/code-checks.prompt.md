# Local code check evaluator

Evaluates compiled scenario checks and `$step_result` input references locally against observed step results, errors, inputs, worlds, and calls. Preserves exact arbitrary-precision integers (`BigInt`), reports real measured values, and returns honest `not run` status when an observation surface or operator is unavailable.

## Dependencies

- Read the [Prompting guide](../../skills/pdd/references/prompting.md) before changing this contract. Exact-integer helpers (`exactValue`, `parseScenarioJson`) are imported via `src/runtime-seam.mjs`.

## Domain decisions

### Scope, exact `BigInt`, and pointer safety

- Evaluates checks and resolves `$step_result` references only; never simulates worlds or external ports.
- Parse JSON strings in `json_path` via `parseScenarioJson` plus duplicate-key rejection, compare equality via `exactValue`, and evaluate numeric bounds and `integer_relation` with exact `BigInt` arithmetic so integers above `2^53 - 1` never lose precision.
- Every evaluated check reports the real observed value at the check's target and pointer, never fabricating `actual` equal to `expected` on passing checks.
- Traverse RFC 6901 JSON Pointers safely: objects only via `Object.hasOwn`, arrays only via canonical non-negative integer indices, rejecting malformed `~` escapes.

### Official operators and fail-closed surfaces

| Group | Operators (`SUPPORTED_CHECK_OPS`) | Rules |
|---|---|---|
| Equality & sets | `equals`, `not_equals`, `one_of`, `all_in` | Exact `BigInt`-aware comparison via `exactValue` |
| Strings | `contains`, `not_contains`, `equals_ignore_case` | `contains`/`not_contains` are string-only; `equals_ignore_case` uses Unicode case-folding (`ß`/`ẞ` to `ss`) |
| Presence & count | `exists`, `count` | `count` counts Unicode code points (strings), positive entries (`calls` maps), length (arrays), or keys (objects) |
| Bounds | `at_least`, `at_most`, `lt`, `lte`, `gt`, `gte` | `measure` `"value"` or `"length"` (code-point length on strings) with exact `BigInt` |
| Relations | `integer_relation` | `eq`, `le`, `ge` over `{ integer, field, ref_target + ref_path, sum, product }`, accepting string integer literals and exact integers |

- HTML DOM checks (`check.html`) and unknown operators fail closed with an explicit unsupported status for honest `not run`.
- When targeting `world` with `worldAvailable` not `true`, targeting `calls` with `callsAvailable` not `true`, or using `ref_target` on an unavailable target (`--ports real`), return `{ status: 'not run', reason }` rather than failing falsely or faking a pass.
- **Step input refs (`$step_result`):** Resolve nested `{"$step_result": {"step_id", "path"}}` inside `step.input` from prior completed non-error step results; refuse root-level `$step_result` and missing or failed prior steps.

## Operations

Owned module: `src/core/code-checks.mjs`. Exports frozen `SUPPORTED_CHECK_OPS` (the 16 canonical check operators above).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `resolveJsonPointer` | `value`, `pointer` | `{ found: true, value }` or `{ found: false, missing?, invalid? }` | None | None |
| `parseStrictScenarioJson` | `text` | `{ ok: true, value }` or `{ ok: false, reason }` | `parseScenarioJson` | None |
| `resolveStepInputRefs` | `input`, `priorStepResults` | `{ ok: true, value }` or `{ ok: false, reason }` | None | None |
| `checkSupportError` | `check` | `null` or concise refusal string | None | None |
| `evaluateCodeCheck` | `check`, `observation` | Check result record | `exactValue`, `parseScenarioJson` | None |

- `observation` fields: `result`, `error`, `hasError`, `input`, `world`, `calls`, `worldAvailable`, `callsAvailable`.
- Result fields: `criterion_id`, `path`, `status`, `expected`, `actual`, plus optional `target` (omitted when `'result'`), `op` (omitted when `'equals'`), `json_path`, and `reason`.
