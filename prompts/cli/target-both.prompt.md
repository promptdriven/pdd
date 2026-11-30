# Both targets

Run the same Story cases on declared code and on the PDD interpreter, then compare every step and criterion check by check to expose behavioral divergence directly (#3741). This lets `pdd test --target both` prove that the prompt, as the interpreter reads it, and the code agree without losing precision on large integers.

## Dependencies

- [Compiled Story checks](compiled-test.prompt.md) provides `executeCodeTestReport`, `runCompiledTest`, and `writeLocalReport`.
- [Runtime seam](runtime-seam.prompt.md#public-contract) provides `check`, `exactValue`, `parseScenarioJson`, and `stringifyScenarioJson`.

## Domain decisions

### Execution order and exact integers

- Run the code target first (`0` AI calls), forwarding `options['--ports']` when provided; a selection error stops before calling the interpreter.
- Without an injected `codeTest` spy, read the exact-`BigInt` in-memory code report and save `.pdd/code-test/latest.json`.
- Parse any serialized report text (injected `codeTest` or interpreter `--json` output) with `parseScenarioJson`—never raw `JSON.parse`—so integers above `2^53 - 1` never round.
- Invoke the interpreter with the same Story words, `--json: true`, and `--no-jit: true`, forwarding only `--fresh`, `--max-calls`, and `--timeout`.

### Structural JIT guard and check matching

- Refuse any interpreter row reporting `jit_local` as `true` or an `execution_kind` (when present) other than `"interpreter"`: mark its checks `not compared` (`side: "interpreter"`) with an explicit reason so compiled code is never compared against local JIT output.
- Match checks in order when repeated by scenario file, `step_id`, `criterion_id`, real `check.target` (`"result"`, `"world"`, `"calls"`, `"error"`, or `"input"`—never hardcoding `"result"`), `path`, and optional `json_path`.
- Code side: preserve real measured `actual` for every operator (`equals`, `not_equals`, `at_least`, `at_most`, `one_of`, `contains`, `count`, `integer_relation`, etc.); map individual `status: "not run"` checks (such as unbridged `world`/`calls` checks under `--ports real`) directly to `not compared` (`side: "code"`).
- Interpreter side: failed checks carry measured `actual`. On a passing row without per-check `actual`, infer `actual` from `check.expected` only when `op` is `"equals"`; for other operators, keep explicit `actual` if present, else `{ status: "passed" }` without fabricating `actual`.
- Never agree by default: unrun checks or steps, interpreter rows whose state is neither `"passed"` nor `"failed"`, or `"failed"` rows that omit failed checks or fail to cover all ran code checks become `not compared` with `side` and `reason`.

### Classification and rollups

```mermaid
flowchart TD
  S["Compare check"] --> R{"Both ran?"}
  R -- "No" --> NC["Not compared"]
  R -- "Yes" --> O{"Same outcome?"}
  O -- "No" --> D["Disagree"]
  O -- "Yes" --> F{"Both failed differently?"}
  F -- "Yes" --> D
  F -- "No" --> A["Agree"]
```

Assign the first matching group:

| Order | Condition | Group |
|---|---|---|
| 1 | Either side did not run it | `not compared` |
| 2 | One side passed and the other failed | `disagree` |
| 3 | Both failed with different `actual` values (exact `BigInt`-safe comparison) | `disagree` |
| 4 | Otherwise (both passed, or both failed with the same value) | `agree` |

- Story status is `disagree` if any check disagrees, else `not compared` if anything was not compared or zero checks were compared, else `agree`.
- Report interpreter rows for unselected scenarios in one extra `not compared` entry with `story: null`.

### Exit codes and output formats

Evaluate `runTargetBoth` exit codes in order:

| Condition | Exit code |
|---|---|
| Code run exited `2` | `2` |
| No code report produced | `3` |
| Interpreter produced no rows and exited neither `0` nor `1` | Print report and return interpreter exit code |
| `commit` known, at least one compared check, `disagree` is `0`, `not_compared` is `0`, and every Story passed on both targets | `0` |
| Otherwise | `1` |

- JSON output uses `stringifyScenarioJson` (exact `BigInt`s) with `target: "both"`, `commit`, `dirty`, `summary`, `interpreter`, and `stories`; each check carries `scenario`, `step_id`, `criterion_id`, `target`, `path`, optional `op`/`json_path`, `expected`, `group`, `code`, and `interpreter`.
- Text output preserves the summary header, per-Story line, per-disagreement line (`as expected` for passed `equals`, `passed (ACTUAL)` or `passed` for passed non-`equals`, `missing` when `actual` is absent), and per-not-compared lines.

## Operations

Owned module: `src/core/target-both.mjs`

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `compareTargets` | `codeReport`, `interpreterReport` (exact-`BigInt` in-memory reports) | `{ stories, summary }` | `exactValue` | None |
| `runTargetBoth` (async) | `{ root, words, options, json }`, `{ stdout, stderr, env, check, codeTest, spawn }` | Exit code (integer) | `executeCodeTestReport`, `runCompiledTest`, `writeLocalReport`, `check`, `parseScenarioJson`, `stringifyScenarioJson`, `exactValue` | None |
