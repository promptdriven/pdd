# Compiled Story checks

Runs Story and companion scenario JSON cases locally against declared CLI, HTTP, and MCP code targets with zero AI or Prompt Interpreter calls.

Developers need fast offline proof that real compiled code satisfies the same Story cases that passed in Prompt Space. Marking unrunnable steps honestly as `not run` keeps skipped assertions from masquerading as passes.

**In short**
- Starts when a person runs `pdd test --target code`, or when parity and blind-build runners ask for local code results.
- Limits: zero AI calls, zero Prompt Interpreter calls, never follows symlinks outside the repository, and defaults to `--ports sim`.
- When it fails: exits `1` on failed checks or partial `not run` Stories, `2` outside Git or on bad selections, and `5` when zero selected Stories could run on code.

![Inputs, outputs and dependencies of cli/compiled-test](../../.pdd/cards/cli/compiled-test.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `execute_code_test_report` | `{ root: text, words: text[], implementation_root?, dry: bool, ports: "sim" \| "real", skip_prompt_delta?: bool }` | `{ exit: int, report, runs, error? }` | `git_required`, `selection_error` | `story-test-plan.plan`, `story-test-plan.summarize`, `code-binding.resolve_code_binding`, `code-checks.evaluate_code_check`, `code-transports.run_cli_step`, `code-transports.create_http_session`, `code-transports.create_mcp_session` |
| `run_compiled_test` | `{ root: text, words: text[], json: bool, verbose: bool, ports: "sim" \| "real", skip_prompt_delta?: bool }` | `{ exit_code: int }` | `git_required`, `selection_error` | `execute_code_test_report`, `fs.write` |

## External ports

- `fs.write`
- `git.root`

## Dependencies

- [Verification records](verification-records.prompt.md)
- [Story test plan](story-test-plan.prompt.md)
- [Code target binding resolver](code-binding.prompt.md)
- [Local code check evaluator](code-checks.prompt.md)
- [Language-agnostic code transports](code-transports.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One local code test from start to end

Dev runs `pdd test --target code place-order` in his Git repository. The runner batches preflight checks across the selected scenario, compiles Short JSON, and resolves the HTTP code binding for the local Go server. It starts one loopback server for the scenario, passes step 1's created `order_id` into step 2 through `$step_result`, and grades every check with exact integer precision. After closing the server, it saves `.pdd/code-test/latest.json`, prints the passing summary, and exits `0`.

## Selection, port modes, and exit codes

All runs require a Git repository and never follow symlinks outside the repository root. **Every step that cannot honestly execute against code is marked `not run`, never silently counted as a pass.**

The exit code follows the first matching outcome from top to bottom:

| # | Outcome | Exit code |
|---|---|---|
| 1 | Outside a Git repository, or explicit selection is empty, unknown, or untested | `2` |
| 2 | Zero selected Stories could execute on code | `5` |
| 3 | Any check fails, or a Story has partial `not run` steps | `1` |
| 4 | Every selected Story passes (even on a 0-commit repo, noting null commit on `stderr`) | `0` |

Port mode controls which scenarios can run locally:

- Default `sim` mode marks steps with non-empty `initial_world`, `simulation`, `simulation_overrides`, declared external calls, or `world`/`calls` checks honestly as `not run`.
- Opt-in `real` mode runs `cli`, `http`, and `mcp` steps against real external services, grading `result`, `error`, and `input` checks normally while marking unbridged `world` or `calls` checks honestly as `not run` (retaining both passed and `not run` rows).

For example: Maya runs `pdd test --target code` in default `sim` mode on a Story whose only scenario simulates an external payment port. Zero Stories execute on code, so every step is marked `not run` and the command exits `5`.

## Running and saving reports

### `execute_code_test_report`

Runs selected scenarios in memory and returns `{ exit, report, runs, error? }` without printing or writing files, so `target-both` and `blind-build` can compare exact-integer results. **Preflight runs in one batched pass across selected scenarios, and every HTTP or MCP server started for a scenario is always closed when that scenario finishes.**

- Executes only the selected scenarios in the shared plan. The plan reads sibling definitions for Story coverage. The shared summary reports results by criterion name. A passing file can exit `0` with a partial Story when the Story has full planned coverage. `kind: native-only` targets and malformed or stale scenarios stay honestly `not run`.
- When `skip_prompt_delta` is `true` (`--skip-prompt-delta`), skips selected scenarios declaring `"phase": "prompt-pr"` without failing Story coverage so brownfield native CI can replay baseline scenarios against unchanged code. Reports skipped paths in `skipped_prompt_delta` and text output, omits `code` verification records for Stories with skipped delta companions, and exits `5` only if zero baseline scenarios remain to run.
- Resolves `cli`, `http`, `mcp`, and `door` bindings through `resolve_code_binding` (`shell: false`). A `door` binding stays honestly `not run` until a door kernel runtime is attached.
- Resolves nested `$step_result` references from earlier passing steps and reuses one HTTP or MCP session per `(binding, cwd)` inside each scenario.
- Populates `runs` with every runnable `cli` and `http` step.

It says no when:

- `root` is not inside a Git repository → `git_required` (exit `2` with an actionable hint)
- an explicit selection matches no known or tested Story → `selection_error` (exit `2`)

For example: `place-order` has 3 HTTP steps sharing the same server binding. Step 2 reads `$step_result` from step 1 on the same running server, and the server shuts down cleanly after step 3.

### `run_compiled_test`

Calls `execute_code_test_report`, saves `.pdd/code-test/latest.json`, prints either plain text or JSON, and returns `{ exit_code }`. **Saved reports preserve exact arbitrary-precision integers, refuse symlinks, and make zero AI or Prompt Interpreter calls.**

Before writing `.pdd/code-test/latest.json`, it verifies that neither `.pdd` nor the report path is a symlink. If `.pdd/.gitignore` is absent, the generated rules ignore local reports and leave `cards/` and `records/` visible to Git. An existing ignore file is left as written. The saved JSON includes `target: "code"`, `commit`, `dirty`, `ai_calls: 0`, optional `ports`, and `stories`. Text output groups identical step skip reasons together unless `verbose` is `true`.

After the selected code run passes, save eligible verification records with scope `code` for prompts with complete passing Story coverage. A scenario with a skipped step contributes no verification evidence. Report generation and its exit codes remain the same for failed and dry runs.

It says no when:

- `root` is outside Git → `git_required`
- an explicit selection is empty, unknown, or untested → `selection_error`

For example: 4 steps in a Story are skipped for the same reason (`initial_world` set in `sim` mode). With `verbose: false`, text output collapses them into one grouped skip note; with `verbose: true`, each step prints on its own line.
