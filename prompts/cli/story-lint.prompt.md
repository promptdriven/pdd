# Story structural lint

Checks Story Markdown files offline for valid path scope and acceptance criteria, and verifies that the Story’s companion scenarios cover every acceptance criterion.

If a Story has no acceptance criteria or if companion scenarios skip a criterion, tests can turn green without checking what the person asked for. Running these structural checks offline catches gaps right away while leaving subjective prose review to `pdd lint --ai`.

**In short**
- Starts when offline `pdd lint` or `pdd test --target code` checks Story files and their paired scenarios.
- Limits: Story paths at most `1000` characters, finding `excerpt` capped at `140` characters, zero I/O, and zero AI calls.
- When it says no: paired Stories with zero criteria fail with `story-missing-criteria`, and missing Story coverage fails with `unchecked-criteria`.

![Inputs, outputs and dependencies of cli/story-lint](../../.pdd/cards/cli/story-lint.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `is_lintable_story_path` | `{ path: text }` | `{ lintable: bool }` | — | — |
| `lint_story` | `{ text: text, path?, criteria_hygiene: bool, has_paired_scenario: bool }` | `{ ok: bool, path: text, problems: LintFinding[] }` | — | `scenario-compile.extractStoryCriteria` |
| `validate_story_coverage` | `{ story_path: text, criteria, scenarios }` | `{ ok: bool, uncovered: text[], problems: LintFinding[] }` | `unchecked-criteria`, `invalid-criteria-scope` | `story-test-plan.plan` |

## Dependencies

- [Story test plan](story-test-plan.prompt.md)
- [Short scenario compiler](scenario-compile.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One Story lint from start to finish

Kai splits `user_stories/ledger.md` across two companion scenarios. `tests/ledger.a.json` checks `add-credit` and `tests/ledger.b.json` checks `show-balance`. Offline lint confirms `user_stories/ledger.md` is a lintable Story path, parses both criteria cleanly using the shared criteria parser, and uses the shared planner to assess coverage across both companions. Every criterion is covered by an exact step check, so both `lint_story` and `validate_story_coverage` return `ok: true` with zero problems. **All checks stay pure and offline with zero disk, GitHub, Prompt Interpreter, or AI calls.**

## Checking which files count as Stories

### `is_lintable_story_path`

Decides whether a path is a lintable Story file and returns `{ lintable }`.

**Only canonical repo-relative `.md` files inside `user_stories/` or `pdd/stories/` (excluding `PLAN.md` and `README.md`) are linted as Stories.**

A lintable path must be at most `1000` characters long, use `/` separators, and have no empty, `.`, `..`, `.git`, or control-character segments. Exclusions for `PLAN.md` and `README.md` are case-insensitive.

For example: `user_stories/checkout/refunds.md` returns `lintable: true`, while `user_stories/README.md`, `docs/notes.md`, and `../user_stories/a.md` return `lintable: false`.

## Structural checks on one Story

### `lint_story`

Validates one Story's structure offline and returns `{ ok, path, problems }` using [LintFinding](../../contracts/lint-and-prove.md#lintfinding) entries.

**Missing criteria fail offline lint when a scenario pairs with the Story.**

The linter strips Markdown code fences and HTML comments while preserving original line numbers, then reads criteria via `extractStoryCriteria`. When zero criteria exist:

- `has_paired_scenario` is `true` → emits `story-missing-criteria` with severity `error` (`ok: false`).
- `has_paired_scenario` is `false` → returns `ok: true` with no findings.

The finding points to the acceptance heading line when present, or the first non-empty line otherwise, capping `excerpt` at `140` characters. Subjective review (vagueness, scope, or implementation leaks) belongs in `pdd lint --ai`, not offline regex checks.

A developer who adds `tests/draft.json` to a Story without an acceptance heading sees a `story-missing-criteria` error with `ok: false`.

## Checking companion scenario coverage

### `validate_story_coverage`

Checks the shared plan for uncovered criteria and reports their names as `uncovered`.

**Coverage comes from exact checks across all of a Story’s valid companions, including siblings of a directly selected file.** When a criterion has no exact check across the Story, report `unchecked-criteria` with its name. Existing numbered Short JSON, long v1, and legacy scoped scenarios retain compatibility and produce the shared migration warning once per invocation.
