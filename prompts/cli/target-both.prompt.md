# Both targets

Runs the same Story scenarios on declared local code (`--target code`) and on the hosted Prompt Interpreter (`--no-jit`), then compares every check with exact-integer equality to surface any divergence (`pdd test --target both`).

Code and prompts drift apart when one side accepts an edge case, formats a number differently, or quietly compares against a local JIT copy instead of the Prompt Interpreter. Running both targets and matching every check side by side proves both implementations agree on every result.

**In short**
- Starts when a person runs `pdd test --target both` (with optional `--json`, `--verbose`, `--fresh`, `--max-calls`, or `--timeout`).
- Limits: runs local code first with `0` AI calls, forces `--no-jit` on the interpreter side, and keeps exact arbitrary-precision integers without float rounding.
- When it says no: exits `2` on bad test selection before contacting the interpreter, exits `3` when no code report exists, and exits `1` on any disagreement or uncompared check.

![Inputs, outputs and dependencies of cli/target-both](../../.pdd/cards/cli/target-both.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `compare_targets` | `{ code_report, interpreter_report }` | `{ stories, summary: { agree: int, disagree: int, not_compared: int } }` | — | — |
| `run_target_both` | `{ root: text, words: text[], options, json: bool, verbose: bool }` | `{ exit_code: int }` | `selection_error`, `no_code_report` | `compiled-test.execute_code_test_report`, `runtime.check` |

## External ports

- `runtime.check`

## Dependencies

- [Compiled Story checks](compiled-test.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)
- [Verification records](verification-records.prompt.md)

</details>

## One two-target check from start to finish

Ben runs `pdd test --target both ledger` at commit `a1b2c3d4`. First the runner executes `tests/ledger.json` against the local compiled code with zero AI calls and collects `6` passing checks, keeping large integers exact in memory. Next it calls the hosted Prompt Interpreter with `--json` and `--no-jit`, verifying every returned row came from `"interpreter"` rather than a local JIT run. It matches all `6` checks by scenario, step, criterion, target, and path, confirms `agree: 6`, `disagree: 0`, and `not_compared: 0`, and exits `0`. **Exit `0` happens only when every Story passes on both targets and every check was compared cleanly.**

## Comparing code and interpreter checks

### `compare_targets`

Pairs checks from `code_report` and `interpreter_report` and returns `{ stories, summary: { agree, disagree, not_compared } }`.

**Any interpreter row marked `jit_local: true` or with `execution_kind` other than `"interpreter"` is placed in `not compared` (`side: "interpreter"`), never silently compared against compiled code.**

All integer values from serialized interpreter JSON stay exact arbitrary-precision integers without floating-point rounding. Checks pair by `(scenario, step_id, criterion_id, target, path, json_path?)` across all targets (`result`, `world`, `calls`, `error`, and `input`). A code-side `not run` check maps to `not compared`. When a passed interpreter check omits an explicit measured `actual`, the comparator infers `actual = expected` only for `equals`; it never fabricates `actual` for any other operator.

Read these four rules from top to bottom for every check; the first true row decides its group:

| # | Case | Group |
|---|---|---|
| 1 | Either side did not run the check, or the interpreter row state is neither `passed` nor `failed` | `not compared` |
| 2 | One side passed and the other failed | `disagree` |
| 3 | Both sides failed, with different exact `actual` values | `disagree` |
| 4 | Both sides passed, or both sides failed with identical exact `actual` values | `agree` |

For example: code fails a check with `actual: 9007199254740993` while the interpreter fails the same check with `actual: 9007199254740992`. Rule 3 fires first and marks the check `disagree`.

## Coordinating the two-target run

### `run_target_both`

Runs local compiled code checks first, invokes the hosted Prompt Interpreter with `--no-jit`, compares both reports, prints text or JSON output, and returns `{ exit_code }`.

**Local code selection runs first with zero AI calls so a bad test name stops before contacting the Prompt Interpreter.**

Only `--fresh`, `--max-calls`, and `--timeout` forward to `runtime.check`, alongside mandatory `--json` and `--no-jit: true`. Under `--json`, output preserves exact integers and sets `target: "both"`. In plain text, repeated `not compared` items with the same `(side, reason)` are grouped unless `--verbose` is set.

After both targets pass and all checks agree, save eligible verification records with scope `both`. Neither half of the combined run saves a record independently.

It says no or stops with non-zero exit codes as follows:

- test selection fails on the local code pass → `selection_error` (exit `2`, zero interpreter calls)
- local code produces no report → `no_code_report` (exit `3`)
- interpreter returns zero rows with a non-`0` and non-`1` exit code (such as `5` for auth unavailable) → forwards that exact interpreter exit code
- commit is unknown, zero checks were compared, `disagree > 0`, `not_compared > 0`, or any Story failed on either target → exit `1`

For example: Ben passes `pdd test --target both unknown-story`. Local selection stops with `selection_error` and exit `2` before any network request is made.
