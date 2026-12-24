# Local code check evaluator

Evaluates all 16 official scenario check operators and resolves `$step_result` input references purely in memory against observed step results, errors, inputs, worlds, and port calls.

Floating-point rounding can hide off-by-one bugs on large integers, and faking a pass when a code target cannot expose world state or port calls turns tests into false confidence. Exact arbitrary-precision math and honest `not run` verdicts keep local code checks faithful to Story cases.

**In short**
- Starts whenever local code testing resolves a step's `$step_result` inputs or grades checks against observed step outputs.
- Limits: runs 100% in memory across all 16 official operators with arbitrary-precision integers and strict duplicate-key JSON parsing.
- When it says no: unsupported checks, DOM checks, or unavailable `world` or `calls` surfaces return `status: "not run"` with a clear `reason`, never a fake pass or fail.

![Inputs, outputs and dependencies of cli/code-checks](../../.pdd/cards/cli/code-checks.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_json_pointer` | `{ value, pointer: text }` | `{ found: bool, value?, missing?: bool, invalid?: bool }` | — | — |
| `resolve_step_input_refs` | `{ input, prior_step_results }` | `{ ok: bool, value?, reason? }` | — | — |
| `check_support_error` | `{ check }` | `{ error?: text }` | — | — |
| `evaluate_code_check` | `{ check, observation }` | `{ criterion_id, path, status, expected, actual?, target?, op?, json_path?, reason? }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One grading pass with Mila

Mila's scenario runs step `create`, which returns `{"id": "ord-9", "total_cents": 9007199254740993}`. Step `fetch` puts `{"$step_result": {"step_id": "create", "path": "/id"}}` inside its input, and `resolve_step_input_refs` replaces it with `"ord-9"`. Next the evaluator parses `total_cents` with arbitrary-precision integers so `9007199254740993` stays exact instead of rounding to `9007199254740992`, checks `equals`, and grades it `passed`. A second check inspects `world` while `world_available` is `false`, so the evaluator grades it `not run` with an honest reason instead of faking pass or fail.

## Resolving pointers and step inputs

### `resolve_json_pointer`

Traverses `value` using a strict RFC 6901 JSON Pointer and returns `{ found, value?, missing?, invalid? }`.

**Objects match own keys only, arrays accept only canonical non-negative indices, and malformed `~` escapes return `invalid: true`.**

For example: pointer `/items/01` on an array has a leading zero so it returns `found: false` and `missing: true`, while pointer `/a~2b` has an invalid `~2` escape so it returns `found: false` and `invalid: true`.

### `resolve_step_input_refs`

Resolves nested `{"$step_result": {"step_id", "path"}}` references inside `step.input` from prior completed non-error step results.

**Root-level `$step_result` objects and references to missing or failed prior steps are refused with `ok: false` and a clear `reason`.**

For example: if step `create` failed with an error, a later step referencing `{"$step_result": {"step_id": "create", "path": "/id"}}` returns `ok: false` instead of reading an undefined value.

## Checking support and grading all 16 operators

### `check_support_error`

Checks whether a scenario check uses a supported local operator and target before grading runs.

**HTML DOM checks and unknown operators are reported as unsupported so they return `not run` rather than guessing.**

For example: a check using an unknown operator `matches_fuzzy` or a DOM selector returns `{ error }` naming why it is unsupported locally.

### `evaluate_code_check`

Grades one compiled scenario check purely in memory against `observation` (never simulating worlds or external ports) and returns `{ criterion_id, path, status, expected, actual?, target?, op?, json_path?, reason? }` with status `passed`, `failed`, or `not run`.

**The evaluator always reports the real measured `actual` value, uses exact arbitrary-precision integers, and returns `not run` whenever `world` or `calls` is unavailable.**

String payloads parsed via `json_path` use strict JSON parsing that rejects duplicate keys and keeps arbitrary-precision integers beyond IEEE-754 safe range so `equals` and `integer_relation` never round. All 16 official operators are supported:

- Equality and membership: `equals`, `not_equals`, `one_of`, `all_in`, `equals_ignore_case` (Unicode case folding including `ß` and `ẞ` to `ss`), and `exists`.
- Strings: `contains` and `not_contains` (strings only).
- Counts and order: `count` (Unicode code points on strings, positive entries on `calls`, array length, or object key count), `at_least`, `at_most`, `lt`, `lte`, `gt`, and `gte` (supporting `measure: "value"` or `"length"`).
- Integer math: `integer_relation` (`eq`, `le`, `ge` over `integer`, `field`, `ref_target` + `ref_path`, `sum`, and `product`).

When a check (or an `integer_relation` `ref_target`) inspects `world` with `world_available: false`, or `calls` with `calls_available: false`, it returns `status: "not run"` with a clear `reason` instead of fabricating pass or fail.

The canonical `CheckOp` enum and pure `evaluate_code_check` live in `pdd-core` (re-exported by `pdd-runtime`) and also power offline `StaticVerdict` (`Holds | CannotHold | Unknown`) analysis so offline lint and local execution share one exact 16-operator implementation.

For example: a `count` check runs on `"café"` (4 Unicode code points) expecting `4` and passes, while a check on `calls` when `calls_available` is `false` returns `status: "not run"` with a reason explaining that port calls were not captured.
