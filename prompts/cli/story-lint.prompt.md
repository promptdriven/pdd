# Story structural lint

Checks Story Markdown files offline for valid path scope and acceptance criteria, and verifies that companion scenario files cover every numbered Story criterion.

If a Story has no acceptance criteria or if companion scenarios skip a criterion, tests can turn green without checking what the person asked for. Running these structural checks offline catches gaps right away while leaving subjective prose review to `pdd lint --ai`.

**In short**
- Starts when offline `pdd lint` or `pdd test --target code` checks Story files and their paired scenarios.
- Limits: Story paths at most `1000` characters, finding `excerpt` capped at `140` characters, zero I/O, and zero AI calls.
- When it says no: paired Stories with zero criteria fail with `story-missing-criteria`, bad scopes say no with `invalid-criteria-scope`, and missing Story coverage fails with `unchecked-criteria`.

![Inputs, outputs and dependencies of cli/story-lint](../../.pdd/cards/cli/story-lint.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `is_lintable_story_path` | `{ path: text }` | `{ lintable: bool }` | — | — |
| `lint_story` | `{ text: text, path?, criteria_hygiene: bool, has_paired_scenario: bool }` | `{ ok: bool, path: text, problems: LintFinding[] }` | — | `scenario-compile.extractStoryCriteria` |
| `validate_story_coverage` | `{ story_path: text, criteria, scenarios }` | `{ ok: bool, uncovered: text[], problems: LintFinding[] }` | `unchecked-criteria`, `invalid-criteria-scope` | `scenario-compile.compileScenario` |

## Dependencies

- [Short scenario compiler](scenario-compile.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One Story lint from start to finish

Kai splits `user_stories/ledger.md` (with `2` numbered acceptance criteria) across two companion scenarios: `tests/ledger.a.json` checks criterion `1` and `tests/ledger.b.json` checks criterion `2`. Offline lint confirms `user_stories/ledger.md` is a lintable Story path, parses both criteria cleanly using the shared criteria parser, and merges coverage across the two companion scenarios by criterion text. Every criterion is covered by an exact step check, so both `lint_story` and `validate_story_coverage` return `ok: true` with zero problems. **All checks stay pure and offline with zero disk, GitHub, Prompt Interpreter, or AI calls.**

## Checking which files count as Stories

### `is_lintable_story_path`

Decides whether a path is a lintable Story file and returns `{ lintable }`.

**Only canonical repo-relative `.md` files inside `user_stories/` or `pdd/stories/` (excluding `PLAN.md` and `README.md`) are linted as Stories.**

A lintable path must be at most `1000` characters long, use `/` separators, and have no empty, `.`, `..`, `.git`, or control-character segments. Exclusions for `PLAN.md` and `README.md` are case-insensitive.

For example: `user_stories/checkout/refunds.md` returns `lintable: true`, while `user_stories/README.md`, `docs/notes.md`, and `../user_stories/a.md` return `lintable: false`.

## Structural checks on one Story

### `lint_story`

Validates one Story's structure offline and returns `{ ok, path, problems }` using [LintFinding](../../contracts/lint-and-prove.md#lintfinding) entries.

**Missing criteria break offline lint only when a scenario targets the Story; early drafts without a scenario get a non-blocking warning.**

The linter strips Markdown code fences and HTML comments while preserving original line numbers, then reads criteria via `extractStoryCriteria`. When zero criteria exist:

- `has_paired_scenario` is `true` → emits `story-missing-criteria` with severity `error` (`ok: false`).
- `has_paired_scenario` is `false` → emits `story-no-criteria` with severity `warn` (`ok: true`) so planning notes and drafts never break lint.

The finding points to the acceptance heading line when present, or the first non-empty line otherwise, capping `excerpt` at `140` characters. Subjective review (vagueness, scope, or implementation leaks) belongs in `pdd lint --ai`, not offline regex checks.

For example: `user_stories/draft.md` with no acceptance heading and `has_paired_scenario: false` emits one `story-no-criteria` warning and keeps `ok: true`, while setting `has_paired_scenario: true` turns it into a `story-missing-criteria` error with `ok: false`.

## Checking companion scenario coverage

### `validate_story_coverage`

Compiles each companion scenario for a Story and verifies that all numbered Story acceptance criteria are checked across the suite, returning `{ ok, uncovered, problems }`.

**Companion scenarios merge their coverage by resolved criterion text even when two files use different local criterion IDs, and only scenarios that pass local compilation contribute coverage.**

The validator checks per-file `criteria_scope` and `check_exemptions` rules:

- `criteria_scope`, when declared, must be a non-empty array with no duplicate IDs after binding, no unknown IDs, and an exact step check in that file for every scoped ID.
- `check_exemptions`, when declared, must hold unique `criterion_id` values with a non-blank `reason`; every scenario still requires at least one exact step check, and any ID listed in `criteria_scope` always requires an exact step check.

It says no when:

- `criteria_scope` is empty, duplicates a bound ID, names an unknown ID, or omits an exact step check for a scoped ID → `invalid-criteria-scope`
- one or more numbered Story criteria remain uncovered across all valid companion scenarios → `unchecked-criteria` (listing the uncovered criteria in `uncovered`)

For example: `user_stories/ledger.md` has criteria `1` and `2`, `tests/ledger.a.json` scopes `["1"]` and checks `1`, and `tests/ledger.b.json` fails local compilation. Because failed scenarios cannot contribute coverage, criterion `2` stays uncovered and `validate_story_coverage` reports `unchecked-criteria` with `uncovered: ["2"]`.
