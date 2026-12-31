# Check Story scenarios offline

Validates Story scenarios and their simulation bindings before they reach the Prompt Interpreter.

A malformed test should fail locally with a fix that identifies the scenario and the offending value.

**In short**
- Starts when offline lint selects a Story scenario.
- Uses the local Story, scenario, declared calls, and seed files with zero network or AI calls.
- When it says no, lint reports a diagnostic at the file and line where the author can fix the problem.

![Inputs, outputs and dependencies of cli/scenario-hygiene](../../.pdd/cards/cli/scenario-hygiene.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `lint_scenario` | Scenario file and repository snapshot | [LintFinding](../../contracts/lint-and-prove.md#lintfinding) list | — | `scenario-compile.compileScenario` |
| `check_negative_probe_retention` | `{ story_path: text, base_scenarios: object[], head_scenarios: object[], surviving_criteria: text[] }` | `{ findings: LintFinding[] }` | — | — |
| `check_scenario_size` | `{ path: text, step_count: int, authored_lines: int, compiled_lines?: int }` | `{ findings: LintFinding[] }` | — | — |

## Dependencies

- [Scenario compiler](scenario-compile.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## Checking a ledger test with Priya

Priya runs `pdd lint tests/ledger.json`. The scenario calls an external `stock.get` port with a key-value fixture. Its local `$seed` file supplies an object at `/stock`. Lint finds an exact check for the Story criterion and the run passes.

## Checking scenario data

### `lint_scenario`

**An invalid scenario is rejected before it can run.** Check named Short JSON and compatible legacy scenarios against the paired Story. Use the Story plan to bind and compile each scenario before checking its seeds, selectors, and simulation. Keep syntax errors, compilation errors, and check errors tied to the file the scenario author can edit.

**Lint never guesses what a test will do.** It gives no finding when sample data looks unused, a change looks impossible, a control name is not in a prompt, or a simulated service gets an input name that its prompt does not list. For example, a test that loads a shared `$seed` file and reads only one part of it passes.


- Report a missing local `$seed` as `seed-file-missing`. Validate the resolved initial world's container types against its simulation bindings, including arrays and object containers.
- Check required external calls against scenario bindings. An operation-specific Calls section can name several required ports, including through an explicit peer call. When an interface table lists several ports for different branches, a positive call assertion identifies the required port. On a branch that must never call a declared external port, an explicit zero-call check (`["calls", "<port>.<op>", "=", 0]`, or `"<peer_stem>.<port>.<op>"` for a peer port) asserts the dependency stays unused for that step and lets lint accept the omitted binding. Report a missing or misspelled required binding as `invalid-simulation-binding` with a hint explaining both simulation bindings and zero-call assertions (used only when the Story forbids the call) and linking `stories.md#checks-and-transitions`.
- Validate HTML selectors, simulation binding pointers, and result pointers. A pointer that cannot select a value from its specified result template reports `impossible-result-value-pointer`. Reject SVG-only text tags (`text`, `tspan`) inside HTML scenario selectors as `svg-tag-in-html-selector` (`error`, suppressible via `"lint_suppress": ["svg-tag-in-html-selector"]`) whenever `selector-tag-conflict` has not already reported a tag mismatch on that check.
- Reject a step that runs an operation while its own simulation sends a port to the same operation (`self-bound-port-prompt`), and simulation bindings that call each other in a circle (`port-prompt-recursion-cycle`). Both are errors. Turn one off with `"lint_suppress": ["<code>"]` in the test or `<!-- pdd-lint-disable <code> -->` in the prompt.
- A merge patch that sets a key to `null` removes the key and warns with `patch-null-deletes-key`. A pointer assignment can store an actual null.
- Compute accurate 1-based JSON line numbers from authored scenario files for scenario lint and preflight findings using typed JSON path segments (preventing dotted-key collisions) and section-scoped spans (preventing step checks from matching identical pointers in `input`), and attach specific fix hints (including leading-`/` suggestions for seed pointers and nearest-match or `.prompt.md` hints for `entry-missing`).
- Warn with `large-story-closure` (`warn`, suppressible via `"lint_suppress": ["large-story-closure"]`) when a scenario's transitive `.prompt.md` closure (bounded by any `pdd-boundary` fenced block in the owning Story) exceeds the advisory limit of `6` prompts.
- Check each scenario against two independent advisory size limits (`15` steps and `1000` authored lines on disk, never counting expanded compiled v1 text) via `check_scenario_size`. When either or both limits are exceeded, emit one `scenario-oversized` warning quoting the exceeded step count and/or authored line count and advising the author to split genuinely large multi-flow scenarios into `<slug>.<variant>.json` sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (and never creating `.delta.json` Prompt-PR forks).

### `check_negative_probe_retention`

Compares base-ref scenarios against head-ref scenarios for one Story during `pdd lint --diff` and emits `dropped-negative-probes` errors whenever editing a scenario silently removes all negative or security probes on a surviving Story criterion.

**Surviving Story criteria that had negative or security checks at the base ref must retain at least one negative probe on head.**

A check or step counts as a negative probe for criterion `C` when any of these hold on a step referencing `C`:

1. an `error` check (`["error", ...]` or `target: "error"`) or `expected_error`
2. a forbidden side-effect call count (`["calls", <port>, "=", 0]` or compiled `target: "calls"` with `equals` / `=` `0`)
3. a `simulation_overrides` fault injection whose `criterion_id` equals `C`
4. an explicit refusal outcome (`result` `/exit_code` with `!= 0` or `=` a positive integer `1..255`, `/status` with `>= 400` or `=` a `4xx`/`5xx` integer, or `/ok` `= false`)

Rules:

- Evaluate only criteria listed in `surviving_criteria` (preserving `surviving_criteria` order). Criteria removed from the Story are not in `surviving_criteria` and produce zero findings.
- For each criterion `C` in `surviving_criteria`, inspect the union of `base_scenarios` and the union of `head_scenarios`.
- If `base_scenarios` contains `>= 1` negative probe for `C` and `head_scenarios` contains `0` negative probes for `C`, emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `code: "dropped-negative-probes"`, `severity: "error"`, `category: "Story hygiene"`, `path: story_path`, `line: 1`, and a message naming `C` and telling the author to restore the negative probe in the Story's scenario file rather than deleting or deferring it.
- Keeping at least one negative probe on `C` (even if refactored, or tagged inline with `"target": "prompt"` inside the same single `tests/<name>.json`) passes with zero findings.

For example: if `base_scenarios` checks `["calls", "vault.write", "=", 0]` and `["error", "/code", "=", "path_traversal"]` for surviving criterion `"deny-traversal"`, and `head_scenarios` deletes both checks while keeping `"deny-traversal"`, `check_negative_probe_retention` emits one `dropped-negative-probes` error naming `"deny-traversal"`.

### `check_scenario_size`

Checks one scenario file against the independent advisory step and authored line limits during offline `pdd lint` and returns `{ findings }`.

**Size warnings always measure the authored scenario file on disk, never the expanded compiled v1 document.**

- The independent advisory limits are `15` steps (`step_count > 15`) and `1000` authored lines (`authored_lines > 1000`, counting lines of the authored scenario file ignoring one trailing `\n` or `\r\n`). Ignore `compiled_lines` when deciding whether to warn.
- When `step_count <= 15` and `authored_lines <= 1000`, return `{ findings: [] }`.
- When one or both limits are exceeded, return exactly one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `path`, `line: 1`, `code: "scenario-oversized"`, `category: "scenario"`, `severity: "warn"`, `rerun: "pdd lint"`, and `fix: "Split genuinely large multi-flow scenarios into <slug>.<variant>.json sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (never create .delta.json Prompt-PR forks)."`.
- Set `message` to:
  - `"Scenario <path> has <step_count> steps (advisory limit: 15)."` when only `step_count > 15`
  - `"Scenario <path> has <authored_lines> lines (advisory limit: 1000)."` when only `authored_lines > 1000`
  - `"Scenario <path> has <step_count> steps (advisory limit: 15) and <authored_lines> lines (advisory limit: 1000)."` when both limits are exceeded

For example: a compact scenario at `tests/flow.json` with `step_count: 1`, `authored_lines: 103`, and `compiled_lines: 1365` returns `{ findings: [] }`, whereas an oversized control with `step_count: 1`, `authored_lines: 1004`, and `compiled_lines: 1365` returns one `warn` finding with `code: "scenario-oversized"` and message `"Scenario tests/flow.json has 1004 lines (advisory limit: 1000)."`.
