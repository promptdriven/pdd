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

- Report a missing local `$seed` as `seed-file-missing`. Validate the resolved initial world's container types against its simulation bindings, including arrays and object containers.
- Check required external calls against scenario bindings. An operation-specific Calls section can name several required ports, including through an explicit peer call. When an interface table lists several ports for different branches, a positive call assertion identifies the required port. Report a missing or misspelled required binding as `invalid-simulation-binding`.
- Validate HTML selectors, simulation binding pointers, and result pointers. A pointer that cannot select a value from its specified result template reports `impossible-result-value-pointer`.
- A merge patch that sets a key to `null` removes the key and warns with `patch-null-deletes-key`. A pointer assignment can store an actual null.
- Check Story-union negative-probe retention with `dropped-negative-probes`: warn when an explicit single-file selection targets a `"phase": "prompt-pr"` companion while an unselected baseline sibling carries negative probes, when `product/map.md` or `product/plan.md` links a single companion scenario file while omitting a baseline sibling with negative probes, or when a `--diff` change removes all negative probes for an unchanged Story criterion that had negative probes at the base ref.
- Whenever an oversized scenario warning fires above 15 steps or 1000 lines, instruct the author to split into companion scenario files (`<slug>.<variant>.json`) within the Story union rather than dropping Prompt-Space assertions or negative probes to Code Space.
