# Plan and report Story tests

Links each Story promise to the checks that exercise it and reports which promises passed in one run.

Several files can exercise the same Story. Reading all companions together lets a developer run one file at a time while keeping missing evidence visible.

**In short**
- Starts when `pdd lint`, `pdd test`, or `pdd migrate` reads the selected Story tests.
- Uses one snapshot of the repository and makes zero file writes or network calls.
- Reports unresolved names and missing exact checks before they can count as evidence.

![Inputs, outputs and dependencies of cli/story-test-plan](../../.pdd/cards/cli/story-test-plan.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan` | `{ snapshot: { stories, scenarios, prompts }, selection: text[], options? }` | `{ stories, selected_files: text[], findings, warnings }` | `duplicate-criterion`, `unknown-criterion`, `unchecked-criteria` | `test-selection.matchTests`, `scenario-compile.compileScenario` |
| `summarize` | `{ plan, results }` | `{ exit_code: int, stories }` | — | — |

## Dependencies

- [Test selection by name](test-selection.prompt.md)
- [Scenario compiler](scenario-compile.prompt.md)
- [Scenario format](../../contracts/lint-and-prove.md#scenariospec)
- [Lint findings](../../contracts/lint-and-prove.md#lintfinding)

</details>

## A Story with two companion files

Kai names two promises `return-red` and `return-blue` in `user_stories/echo.md`. He checks red in `tests/echo.json` and blue in `tests/echo.blue.json`. Offline lint reads both files and confirms coverage. Kai then runs just the red file with `--scenario-only`: his file passes with exit `0` while his Story stays `partial` and `return-blue` remains visible as omitted. Without `--scenario-only`, a hosted run on one companion file preserves exit `5` instead of silently passing a partial Story. **A full Story pass requires results from all of its planned work in the same run.**

### `plan`

A caller supplies Story text and scenario documents keyed by repository-relative path, with the required prompt sources. The plan retains all companion files, the selected paths, the ordered steps and checks, source locations, required inputs and findings. A Story row reports `path`, `members`, `covered`, and `uncovered`. Criterion name lists follow the Story’s order. File lists follow lexical path order. For this example the selected list is `["tests/echo.json"]` and the Story’s member list is `["tests/echo.blue.json", "tests/echo.json"]`.

**Exact checks in any valid companion count toward the Story’s coverage.** For hosted execution, include the criterion rows used by each companion’s checks and overrides. Keep their references consistent after translating legacy Long v1 IDs, even for a subset. A setup step, supplemental check or simulation override by itself adds no coverage. Keep the existing requirement for a companion to have an exact check. A Story selection runs all companions. A file selection reads its siblings for coverage and runs only the selected file.

Names identify promises within one Story and match literally. Reordering criteria changes the display order and preserves each check’s link. Report a duplicate name as `duplicate-criterion` and a dangling check as `unknown-criterion` with its source. Report a missing exact check as `unchecked-criteria` with the affected name. Ambiguous filenames retain the existing pairing refusal.

Valid older numbered Short JSON, long v1, and legacy scoped files keep their existing criterion links and participate in the same union. Report one non-blocking warning `Run pdd migrate to switch to named criteria` per invocation using any such input. During this transition, preserve existing legacy exemption behavior. Report the gap if conversion to named criteria would remove its only coverage.

### `summarize`

A caller supplies results from the current run, identified by planned file, step, and check location. Match each result to its plan once and keep missing files and checks visible.

**A failed check makes its criterion fail even if another file passed a check for the same name.** A failed HTML assertion counts as `failed` even when its location is a selector instead of a JSON path. Otherwise a criterion is incomplete while a required check is missing or no exact check passed. Offline `pdd lint <file>` (without `--remote`) continues reading sibling companion files for full Story coverage. For hosted `pdd test` and `pdd lint --remote`, an unflagged explicit single-companion run that omits criteria covered only by unselected siblings enforces the strict default: it preserves nonzero exit `5` with `partial` status and omitted criteria visible instead of rewriting exit `5` to `0`, and guides the caller to run the full Story or pass `--scenario-only`. When `--scenario-only` is passed and all in-scope checks pass, the run exits `0` while keeping the Story `partial` and omitted sibling criteria visible. A failure, refusal or real coverage gap exits nonzero. An empty test run never passes. Only an unflagged full successful Story run can count as a reusable full result; `--scenario-only` and `partial` runs never populate pass caches or verification records.
