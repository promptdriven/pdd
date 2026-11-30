# Local code check evaluator

Own `src/core/code-checks.mjs`. Evaluate compiled scenario checks and `$step_result` input references locally against observed step results, errors, inputs, worlds, and calls while preserving exact arbitrary-precision integers (`BigInt`) and honest `not run` status when an observation surface is absent.

## Domain decisions

- **Zero port simulation duplication.** This module evaluates checks and resolves `$step_result` references only. It never simulates worlds or external ports.
- **Exact `BigInt` everywhere.** Parse JSON strings inside `json_path` with `parseScenarioJson` (plus duplicate-key rejection), compare equality via `exactValue`, and compare numeric bounds and `integer_relation` expressions with exact `BigInt` arithmetic so integers above `2^53 - 1` never lose precision.
- **Real measured `actual` values.** Every evaluated check reports the real observed value at the check's target and pointer, never fabricating `actual = expected` on passing checks.
- **All 16 official operators.** Support `equals`, `not_equals`, `one_of`, `all_in`, `contains` (string-only), `not_contains` (string-only), `equals_ignore_case` (Unicode case-folding including `ß`/`ẞ` → `ss`), `exists`, `count` (Unicode code points on strings, positive-value entry count on `calls` maps, length on arrays, key count on objects), `at_least`, `at_most`, `lt`, `lte`, `gt`, `gte` (`measure: "value" | "length"`, with code-point string length), and `integer_relation` (`eq`, `le`, `ge` over `{ integer, field, ref_target + ref_path, sum, product }`, accepting string integer literals as well as exact integers).
- **Fail-closed unsupported checks.** HTML DOM checks (`check.html`) and unknown operators return explicit unsupported status so callers report honest `not run`.
- **Honest unavailable targets (`--ports real`).** When a check targets `world` without a world snapshot bridge (`worldAvailable !== true`) or targets `calls` without a calls observer (`callsAvailable !== true`)—or uses `ref_target` pointing to an unavailable target—return `{ status: 'not run', reason }` rather than failing falsely or faking a pass.
- **Prototype-safe RFC 6901 JSON Pointer.** Traverse objects only via `Object.hasOwn` and arrays only via canonical non-negative integer indices; reject malformed `~` escapes.
- **`$step_result` resolution.** Resolve nested `{"$step_result": {"step_id", "path"}}` objects inside `step.input` from prior completed non-error step results; refuse root-level `$step_result` and missing or failed prior steps.

## Public contract

- `SUPPORTED_CHECK_OPS`: frozen array of the 16 canonical check operators.
- `resolveJsonPointer(value, pointer)` returns `{ found: true, value }` or `{ found: false, missing?: true, invalid?: true }`.
- `parseStrictScenarioJson(text)` rejects duplicate JSON object keys and returns `{ ok: true, value }` (with exact `BigInt`) or `{ ok: false, reason }`.
- `resolveStepInputRefs(input, priorStepResults)` returns `{ ok: true, value }` or `{ ok: false, reason }`.
- `checkSupportError(check)` returns `null` when supported or a concise refusal string when unsupported.
- `evaluateCodeCheck(check, observation)` evaluates one check against `{ result, error, hasError, input, world, calls, worldAvailable, callsAvailable }` and returns `{ criterion_id, path, status, expected, actual, ...(target !== 'result' ? { target } : {}), ...(op !== 'equals' ? { op } : {}), ...(json_path ? { json_path } : {}), ...(reason ? { reason } : {}) }`.

## Dependencies

- Read the [Prompting guide](../../skills/pdd/references/prompting.md) before changing this contract. Exact-integer helpers (`exactValue`, `parseScenarioJson`) are imported via `src/runtime-seam.mjs`.
