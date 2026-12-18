# Client JIT vector eligibility diagnostics

Decides whether a prompt operation has usable Client JIT validation vectors, explains why a passing Story produced `no-vectors`, and computes the final outcome and exit code of a `pdd jit compile` run.

A passing stateful CLI Story often asserts partial fields such as `/stdout`, leaving `pdd jit compile` to return `no-vectors` without an explanation and exit `0` even when nothing compiled. Actionable diagnostics and honest compile exit codes tell developers how to qualify a Story step or add explicit vector files while keeping compiler validation strict and spending zero generator calls on uncompilable operations.

**In short**
- Starts when `pdd jit status` or `pdd jit compile` checks discovered operations and their Story steps.
- Limits: explicit vectors in `tests/client-jit/*.json` always win; stateful Story vectors come only from the first step (`first: true`) and must fix the whole outcome and whole `world` with `equals` checks and zero `$` references.
- When it says no: returns a structured diagnostic naming the blocking step, missing whole targets, empty-pointer examples, and `tests/client-jit/*.json`, allows `0` generator calls, and exits `1` on targeted `pdd jit compile`.

![Inputs, outputs and dependencies of cli/client-jit-vectors](../../.pdd/cards/cli/client-jit-vectors.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `diagnose_operation_vectors` | `{ path: text, operation: text, explicit_vector_count: int, reads_world: bool, writes_world: bool, steps: { scenario_path: text, step_id: text, first: bool, has_plain_object_input: bool, has_dollar_ref: bool, checks: { target: text, path: text, op: text, value_is_object?: bool }[] }[] }` | `{ eligible: bool, vector_source: "vectors" \| "stories" \| null, usable_vector_count: int, diagnostic: { code: text, scenario_path: text or null, step_id: text or null, missing_targets: text[], examples: text[], alternative: text, message: text } or null }` | — | — |
| `evaluate_compile_outcome` | `{ targeted: bool, operations: { path: text, operation: text, status: "ready" \| "no-vectors" \| "ineligible" \| "rejected" \| "backoff" \| "busy" \| "budget" \| "revoked" \| "queue-full", diagnostic?: object, error_message?: text }[] }` | `{ ok: bool, exit_code: int, generator_calls_allowed: int, results: { path: text, operation: text, status: text, reason?: text, vector_diagnostic?: object }[] }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## From a passing Story to a local JIT vector

Ken writes a stateful CLI prompt `prompts/hanoi.prompt.md` and a Story scenario `tests/hanoi.json` whose first step `board-init` passes by checking `result` at `"/stdout"`. He runs `pdd jit compile prompts/hanoi.prompt.md`, which finds `0` explicit vectors and `0` usable Story vectors. Instead of reporting silent success, this module flags `missing-whole-result-and-world` on `board-init`, shows the empty-pointer `""` examples for `result` and `world`, and points to `tests/client-jit/*.json`. Targeted `pdd jit compile` allows `0` generator calls and exits `1` with `ok: false`. Ken updates `board-init` to assert whole `result` and whole `world` with `equals` checks, and the next run reports `eligible: true` from `stories` with `1` usable vector. **Partial field checks stay valid Story tests, yet Client JIT validation requires whole-outcome and whole-world equality checks or explicit vector files before any generator runs.**

## Diagnosing vectors and reporting compile outcomes

### `diagnose_operation_vectors`

Checks whether a prompt operation can be validated locally from explicit vector files or Story steps, and explains the first actionable blocker when none qualify.

**Explicit vector files always take priority, and Story-derived vectors never relax whole-result or whole-world equality checks.**

```mermaid
flowchart TD
  A["Inspect operation vectors"] --> B{"Explicit vectors present?"}
  B -- Yes --> R1["Use explicit vectors"]
  B -- No --> C{"Any usable Story step?"}
  C -- Yes --> R2["Use Story vectors"]
  C -- No --> D{"Any Story steps exist?"}
  D -- No --> N1["Report no Story steps"]
  D -- Yes --> E["Pick diagnostic step"]
  E --> N2["Report first blocking rule"]
```

Check explicit vectors first. When `explicit_vector_count` is greater than `0`, return `eligible: true`, `vector_source: "vectors"`, `usable_vector_count` equal to `explicit_vector_count`, and `diagnostic: null`.

Otherwise, evaluate each step in `steps`. A step supplies a usable Story vector if and only if every condition below holds:

- `has_plain_object_input` is `true` and `has_dollar_ref` is `false`.
- When `reads_world` is `true` or `writes_world` is `true`, `first` is `true` (only the first step of a stateful Story can supply an independent vector because later steps depend on prior mutated world state).
- `checks` is non-empty, and every check has `op` equal to `"equals"` and targets only:
  - whole `result` (`target` is `"result"` and `path` is `""` or `"/"`),
  - `error` (`target` is `"error"` and `path` is `""`, `"/"`, or `"/code"`), or
  - whole `world` (`target` is `"world"`, `path` is `""` or `"/"`, and `value_is_object` is `true`).
- The step asserts either whole `result` or `error` (not both, and not neither).
- When `writes_world` is `true`, the step also asserts whole `world` (`target` is `"world"`, `path` is `""` or `"/"`, and `value_is_object` is `true`).

When at least `1` step in `steps` is usable, return `eligible: true`, `vector_source: "stories"`, `usable_vector_count` equal to the number of usable steps, and `diagnostic: null`.

When `0` steps are usable, return `eligible: false`, `vector_source: null`, `usable_vector_count: 0`, and a `diagnostic` object built from the first actionable reason, always setting `alternative` to `"tests/client-jit/*.json"`:

- When `steps` is empty, return `code: "no-story-steps"`, `scenario_path: null`, `step_id: null`, `missing_targets: []`, `examples: []`, `alternative: "tests/client-jit/*.json"`, and a `message` explaining that no Story steps invoke this operation and pointing to `tests/client-jit/*.json`.
- Otherwise, pick one diagnostic step: when `reads_world` is `true` or `writes_world` is `true`, choose the first step in `steps` with `first` equal to `true` (or the first step in `steps` if none has `first` equal to `true`); when both are `false`, choose the first step in `steps`. Set `scenario_path` and `step_id` from that diagnostic step.

Classify the diagnostic step in this strict top-to-bottom order:

| # | Blocking condition on the diagnostic step | `code`, `missing_targets`, `examples`, and `message` |
|---|---|---|
| 1 | `reads_world` or `writes_world` is `true`, and `first` is `false` | `code: "state-dependent-step"`, `missing_targets: []`, `examples: []`, `message` naming `step_id` and `scenario_path`, explaining that stateful operations can only derive Story vectors from the first step (later steps depend on prior mutated world state), and suggesting `tests/client-jit/*.json`. |
| 2 | `has_plain_object_input` is `false` or `has_dollar_ref` is `true` | `code: "dynamic-input"`, `missing_targets: []`, `examples: []`, `message` naming `step_id` and `scenario_path`, explaining that input must be a literal JSON object without `$` references, and suggesting `tests/client-jit/*.json`. |
| 3 | `checks` is empty | `code: "missing-checks"`, `missing_targets: ["result", "world"]` when `writes_world` is `true` else `["result"]`, `examples` matching `missing_targets`, and `message` naming `step_id` and `scenario_path`, the missing whole-target equalities using `""`, the examples, and `tests/client-jit/*.json`. |
| 4 | Any other unusable check set | Compute whole-target coverage and classify using the rules below. |

For row 4, let whole-outcome coverage be true when at least one check has `op: "equals"` on whole `result` (`""` or `"/"`) or `error` (`""`, `"/"`, or `"/code"`), let whole-world coverage be true when at least one check has `op: "equals"` on whole `world` (`""` or `"/"` with `value_is_object: true`), and let non-equals be true when any check has `op` other than `"equals"`.

- Build `missing_targets` in order: include `"result"` when whole-outcome coverage is false; include `"world"` when `writes_world` is `true` and whole-world coverage is false.
- Build `examples` as text strings matching `missing_targets` in the same order:
  - for `"result"`: `["result", "", "=", {"exit_code": 0, "stdout": "...", "stderr": ""}]`
  - for `"world"`: `["world", "", "=", {...}]`
- Pick `code` in order:
  - `missing_targets` is `["result", "world"]` → `"missing-whole-result-and-world"`
  - `missing_targets` is `["result"]` → `"missing-whole-result"`
  - `missing_targets` is `["world"]` → `"missing-whole-world"`
  - non-equals is true → `"non-equals-check"`
  - otherwise (for example, partial field checks alongside whole checks, or asserting both `result` and `error` on the same step) → `"partial-field-checks"`
- Write `message` naming `step_id` and `scenario_path`, the missing whole-target equality or equalities using empty JSON pointer `""`, the short example or examples, `tests/client-jit/*.json`, and noting that partial checks remain valid Story tests.

For example: `prompts/hanoi.prompt.md#main` (`reads_world: true`, `writes_world: true`, `explicit_vector_count: 0`) with initial step `board-init` in `tests/hanoi.json` checking only `result` at `"/stdout"` returns `eligible: false`, `vector_source: null`, `usable_vector_count: 0`, `code: "missing-whole-result-and-world"`, `missing_targets: ["result", "world"]`, both empty-pointer examples, and `alternative: "tests/client-jit/*.json"`.

### `evaluate_compile_outcome`

Summarizes a `pdd jit compile` run across discovered operations, counts allowed generator calls, attaches vector diagnostics, and chooses `ok` and `exit_code`.

**A targeted compile that produces `no-vectors` never reports `ok: true` or exit `0`, and `no-vectors` or `ineligible` operations always allow zero generator calls.**

Compute each output field as follows:

- `generator_calls_allowed`: count only operations in `operations` whose `status` is neither `"no-vectors"` nor `"ineligible"`. Operations with status `"no-vectors"` or `"ineligible"` add `0` because the compiler never invokes a generator for them.
- `results`: preserve the order of `operations`, emitting `{ path, operation, status }` for each entry:
  - when `status` is `"no-vectors"` and `diagnostic` is present, attach `reason` set to `diagnostic.message` and `vector_diagnostic` set to `diagnostic`;
  - otherwise, when `status` is not `"ready"` and `error_message` is present, attach `reason` set to `error_message`;
  - omit `reason` and `vector_diagnostic` when not applicable.
- `ok` and `exit_code`:
  - when `operations` is empty: return `ok: false`, `exit_code: 1` when `targeted` is `true`, and `ok: true`, `exit_code: 0` when `targeted` is `false`;
  - when `targeted` is `true` and `operations` is non-empty: return `ok: true`, `exit_code: 0` only when every operation has `status: "ready"`, and return `ok: false`, `exit_code: 1` whenever any operation has `status: "no-vectors"` or any other non-`"ready"` status;
  - when `targeted` is `false` and `operations` is non-empty: return `ok: true`, `exit_code: 0` when every operation has `status: "ready"` or `status: "no-vectors"` (still preserving `reason` and `vector_diagnostic` on `"no-vectors"` rows), and return `ok: false`, `exit_code: 1` when any operation has `"ineligible"`, `"rejected"`, `"backoff"`, `"busy"`, `"budget"`, `"revoked"`, or `"queue-full"`.

For example: a targeted run for `prompts/hanoi.prompt.md#main` with `status: "no-vectors"` returns `ok: false`, `exit_code: 1`, `generator_calls_allowed: 0`, and attaches `reason` and `vector_diagnostic` on `results[0]`, whereas an untargeted workspace run with `prompts/calc.prompt.md#add` (`ready`) and `prompts/hanoi.prompt.md#main` (`no-vectors`) returns `ok: true`, `exit_code: 0`, `generator_calls_allowed: 1`, and keeps `reason` and `vector_diagnostic` on the `no-vectors` row.
