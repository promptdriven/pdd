# Targeted scenario criteria and authored preflight

Checks which Story criteria a selected scenario and its siblings cover for local code tests.

A developer can run one companion file and still see when the entire authored suite leaves a criterion uncovered.

**In short**
- Starts with an explicitly selected scenario or the discovered authored tests for a Story.
- A targeted slice needs at least one of its own checks on a Story criterion and complete coverage across the companions.
- The classifier reports uncovered IDs. Authored preflight returns file refusals and any required Story coverage problems.

![Inputs, outputs and dependencies of cli/test-ergonomics](../../.pdd/cards/cli/test-ergonomics.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_targeted_scenario_criteria` | `{explicit_scenario_paths, target_test_path, story_criteria_ids, own_checked_ids, sibling_checked_ids}` | `{is_targeted_slice, own_checked_count, sibling_covered_ids, uncovered_ids, can_pass_as_targeted_slice}` | — | — |
| `scenario_checked_criterion_ids` | A compiled scenario document | Set of criterion IDs | — | — |
| `preflight_authored_suites` | Discovered project, selected tests, explicit-selection predicate, union flag, preflight cache | `{files, stories}` problem maps | — | — |

## Dependencies

- [Test discovery and selection](test-selection.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## Checking a companion file

Clara explicitly selects `tests/split.a.json` with `pdd test --target code`. It checks `AC1` and its sibling checks `AC2`. The classifier reports one own check and `["AC2"]` as covered by the sibling. It finds no uncovered IDs. **The targeted file may pass on its own when it checks part of the Story and its siblings cover the rest.**

### `classify_targeted_scenario_criteria`

**Explicit selection requires an exact match on a nonempty target path.** Drop empty and duplicate Story IDs, keeping the first occurrence of each. Count unique Story IDs checked by the selected scenario in `own_checked_count`. In Story order, list IDs checked only by siblings in `sibling_covered_ids` and IDs checked by neither in `uncovered_ids`. Ignore checked IDs outside the Story.

Return `can_pass_as_targeted_slice: true` only for an explicit slice with nonempty Story criteria, at least one own criterion and zero uncovered criteria. If Clara removes the sibling check, `uncovered_ids` becomes `["AC2"]` and the answer becomes `false`.

### `scenario_checked_criterion_ids`

**Compiled scenario checks contribute each string `criterion_id` once.** Look at the `checks` array in each entry of the `steps` array. Ignore missing or non-array collections and checks without a string ID. An empty string is still a string at this stage.

### `preflight_authored_suites`

**Authored suites get per-file refusals and, when requested, a Story-level union coverage check.** Group selected tests with a Story path by that path. Skip each group with no document containing authored coverage. Preflight every selected file in the remaining groups, allowing missing interface declarations and applying the full preflight checks. Collect criterion coverage across the files in each group. Include a `files` entry for every such file, even when it has zero refusals. With union checking enabled, emit a `stories` entry for each incomplete union, except when a Story group contains exactly one explicitly selected file. A group yielding no coverage reports no union problem.
