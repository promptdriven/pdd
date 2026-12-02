# Both targets

Own `src/core/target-both.mjs`. `pdd test --target both` runs the same Story cases on the declared code and on the PDD interpreter, then reports every step and criterion where the two give different results. A difference means the prompt, as the interpreter reads it, and the code do not do the same thing on that input (#3741).

## Domain decisions

- **Why both.** `pdd test` shows the prompt meets the Story; `pdd test --target code` shows the code meets the same cases. Running both on the same vectors and comparing check by check exposes behavioral divergence directly.
- **Code first, in memory (no stdout `JSON.parse` BigInt loss).** Run the code target first (`0` AI calls). When no custom `codeTest` spy is injected, consume the exact-`BigInt` in-memory report directly from `executeCodeTestReport` (and save `.pdd/code-test/latest.json` via `writeLocalReport`). Whenever reading serialized report text (injected `codeTest` or interpreter `--json` output), always parse with `parseScenarioJson`—never raw `JSON.parse`—so integers above `2^53 - 1` never round or collapse. A selection error (exit 2) stops before calling the interpreter.
- **Interpreter run with structural JIT guard.** Call the runtime seam's `check` with the same Story words, `--json: true`, and `--no-jit: true`, forwarding only `--fresh`, `--max-calls`, and `--timeout`. Refuse any interpreter row that reports `jit_local === true` or an `execution_kind` other than `'interpreter'` (when `execution_kind` is present): mark all its checks `not compared` (`side: 'interpreter'`) with an explicit reason so `--target both` never silently compares compiled code against local JIT compiled output.
- **Preserving all check targets and real measured `actual` values.** Match checks by scenario file, `step_id`, `criterion_id`, real `check.target` (`result`, `world`, `calls`, `error`, or `input`—never hardcoding `'result'`), `path`, and optional `json_path`, in order when repeated.
  - On the code side, preserve the real measured `actual` value for every check operator (`equals`, `not_equals`, `at_least`, `at_most`, `one_of`, `contains`, `count`, `integer_relation`, etc.), and map individual `status: 'not run'` checks (such as unbridged `world`/`calls` checks under `--ports real`) directly to `not compared` (`side: 'code'`).
  - On the interpreter side, a failed check carries its measured `actual` value. When an interpreter row passes without explicit per-check `actual` measurements, infer `actual: check.expected` **only** for `op === 'equals'`; for every non-`equals` operator, never fabricate `actual = check.expected` (preserve any explicit measured actual if present, otherwise report `{ status: 'passed' }` without fabricating `actual`).
- **Never agree by default.** A step or check either side did not run, an interpreter row whose state is not `passed`/`failed`, or a `failed` interpreter row that fails to name every failed check or cover all ran code checks is `not compared` with side and reason, never agreeing.

Each check lands in the first group whose condition holds, checked in this order:

| Order | Condition | Group |
|---|---|---|
| 1 | either side did not run it | not compared |
| 2 | one side passed and the other failed | disagree |
| 3 | both failed with different actual values (exact `BigInt`-safe value comparison) | disagree |
| 4 | otherwise (both passed, or both failed with the same value) | agree |

A Story is `disagree` when any check disagrees, otherwise `not compared` when anything in it was not compared or it has no compared check, otherwise `agree`. Interpreter rows for scenarios the code run did not select are reported in one extra entry with `story: null`, as `not compared`.

## Public contract

- `compareTargets(codeReport, interpreterReport)` compares exact-`BigInt` reports in memory and returns `{ stories, summary }`.
- `runTargetBoth({root, words, options, json, verbose}, {stdout, stderr, env, check, codeTest, spawn})` is async and returns the exit code.
  - Forward `options['--ports']` to the code run when provided.
  - Exit `2` when the code run exits `2`; exit `3` when no code report is produced. When the interpreter run produces no rows and exits with neither `0` nor `1`, print the report and return the interpreter's exit code. Otherwise exit `0` only when `commit` is known, at least one check was compared, `disagree === 0`, `not_compared === 0`, and every Story passed on both targets; else exit `1`.
  - JSON output uses `stringifyScenarioJson` (preserving exact `BigInt`s) and preserves `target: "both"`, `commit`, `dirty`, `summary`, `interpreter`, and `stories` (each check carrying `scenario`, `step_id`, `criterion_id`, `target`, `path`, optional `op`/`json_path`, `expected`, `group`, `code`, `interpreter`).
  - Text output uses real singular/plural counts (`plural()` — e.g., `4 checks compared`, `2 interpreter calls`, never `check(s)`/`call(s)`), preserves the per-Story line and per-disagreement line (displaying `as expected` for passed `equals` checks, `passed (ACTUAL)` or `passed` for passed non-`equals` checks, `missing` when actual is absent), and groups repeated identical `(side, reason)` `not compared` items per Story unless `verbose` is `true`.

## Dependencies

- [Compiled Story checks](compiled-test.prompt.md) provides `executeCodeTestReport`, `runCompiledTest`, and `writeLocalReport`.
- [Runtime seam](runtime-seam.prompt.md#public-contract) supplies `check`, `exactValue`, `parseScenarioJson`, and `stringifyScenarioJson`.
