# Plan and validate parallel Prompt Space slice waves

As a developer building a multi-part product in Prompt Space, I want `pdd lint` and `pdd status --slices --json` to validate the `Needs` dependency graph and disjoint `Owns` paths in `product/plan.md ## Runs` and output deterministic topological waves, so that any coding agent can author independent slices in parallel without conflicts or per-project hardcoding.

## Acceptance criteria

1. **schedule-disjoint-waves** When `product/plan.md ## Runs` lists two independent Wave 1 slices with disjoint `Owns` patterns and a Wave 2 journey slice needing both, offline `pdd lint` exits `0` and `pdd status --slices --json` exits `0` with `slices.valid: true`, `slices.has_owns: true`, Wave 1 containing both slices in order, Wave 2 containing the journey slice, per-slice `verify_commands`, `frozen_stage0_paths`, and `rollup_commands` including `pdd test --journeys --no-open`.
2. **backward-compatible-without-owns** When `product/plan.md ## Runs` omits the `Owns` column, offline `pdd lint` exits `0` with zero slice errors and `pdd status --slices --json` exits `0` with `slices.has_owns: false`, `slices.valid: true`, empty `owns` lists, and valid topological waves.
3. **reject-concurrent-owns-overlap** When two unordered runs declare overlapping `Owns` patterns (`prompts/web/` vs `prompts/web/cart.prompt.md` or `prompts/api/order*` vs `prompts/api/orders.prompt.md`), offline `pdd lint` exits `1` with `slice-owns-overlap` and `pdd status --slices --json` exits `1` with `slices.valid: false` and `slices.waves: []`, while an ordered run that lists an earlier run in `Needs` may overlap that ancestor without error.
4. **reject-frozen-stage0-and-empty-owns** When a run claims a frozen Stage 0 path (`contracts/orders.md` or `.pdd/cards/`), leaves `Owns` blank/`-` while the `Owns` column exists, or uses an unsafe path (`../escape`), offline `pdd lint` exits `1` with `slice-claims-frozen-stage0`, `slice-empty-owns`, or `slice-invalid-owns-path`.
5. **reject-dag-cycles-and-unknown-needs** When `product/plan.md ## Runs` contains a `Needs` cycle, an unknown `Needs` reference, or a duplicate `Run` ID, offline `pdd lint` exits `1` with `slice-dependency-cycle`, `slice-unknown-need`, or `slice-duplicate-run` and `pdd status --slices --json` exits `1` with `slices.valid: false` and `slices.waves: []`.
6. **status-slices-flags-and-absence** `pdd status --slices` without `product/plan.md` exits `0` with `slices.present: false` and prints `No parallel slice plan found in product/plan.md (## Runs).`, while combining `--slices` with `--files` refuses with `invalid_flags`.

## Rules to check

- Broken or overlapping slice plans always fail closed with `valid: false` and `waves: []`. Forbidden: returning runnable waves when any DAG or `Owns` error exists, or emitting ownership errors on legacy plans without an `Owns` column.
- `pdd status --slices` requires a Git repository (`git_required`, exit `2`) and rejects conflicting mode flags (`--files`, `--changed`, `--all`, `--from`, `--branch`, `--check`, or explicit paths) with `invalid_flags` (exit `2`) before scanning files.

```pdd-boundary
prompts/cli/slice-plan.prompt.md
prompts/cli/repo-hygiene-lint.prompt.md
prompts/cli/status.prompt.md
```
