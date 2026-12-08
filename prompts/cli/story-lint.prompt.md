# Story structural lint

Own `src/story-lint.mjs`. Run deterministic structural checks on authored Story files offline using the single shared criteria parser (`extractStoryCriteria` from `src/shared/story-criteria.mjs`, shared with `src/scenario-compile.mjs`) so `pdd lint` and `pdd test` never disagree. Semantic review for role specificity, vague criteria, criterion count, length, or leaked implementation details belongs in AI lint (`pdd lint --ai`), never offline prose regexes. Never call GitHub, Herdr, the PDD interpreter or a model, and never write a file.

## Scope

`isLintableStoryPath(path)` returns `true` when `path` is a canonical repository-relative `.md` path (at most 1,000 characters, `/` separators, no empty, `.`, `..`, `.git` or control-character segments) inside a `user_stories` or `pdd/stories` folder at any depth, except `PLAN.md` and `README.md` (any letter case).

## Problems

When `criteriaHygiene` is enabled (`true` by default in `lintStory`), strip Markdown fenced code blocks and HTML comments (preserving line numbers) and extract criteria via `extractStoryCriteria` from `src/shared/story-criteria.mjs` (accepting `##`/`###` acceptance headings with optional trailing `:`, numbered lists, or bulleted lists under an acceptance heading).

When zero criteria are extracted:
1. If `hasPairedScenario` is `true` (default when omitted in direct `lintStory()` calls for backwards compatibility; passed explicitly by `lintRepoProject` based on whether any scenario JSON targets the Story): emit `story-missing-criteria` (`severity: 'error'`).
2. If `hasPairedScenario` is `false` (no scenario JSON targets the Story, such as `user_stories/NOTES.md` or an early draft Story): emit `story-no-criteria` (`severity: 'warn'`), so non-scenario Story notes never hard-fail offline lint.

Report at the acceptance heading line when present, otherwise the first non-empty line (or line 1). Each problem is `{path, line, code, severity, message, fix, excerpt}`, where `excerpt` is the trimmed offending line cut to at most 140 characters.

## Public contract

- `isLintableStoryPath(path)`: return `true` when `path` is a lintable Story path as above.
- `lintStory(text, {path = 'user_stories/story.md', criteriaHygiene = true, hasPairedScenario = true} = {})`: pure. Return `{ok, path, problems}`, with `ok` equal to `!problems.some(p => p.severity === 'error')` when `hasPairedScenario` is `false`, or `problems.length === 0` when `hasPairedScenario` is `true` (keeping `ok: problems.length === 0` for direct `lintStory` calls with default `hasPairedScenario: true`).
- `lintStories(entries = [], {criteriaHygiene = false, hasPairedScenario = true} = {})`: pure. Accept `{path, text, hasPairedScenario?}` rows, skip rows where `!isLintableStoryPath(path)`, lint the rest with `{path: entry.path, criteriaHygiene, hasPairedScenario: entry.hasPairedScenario ?? hasPairedScenario}` in order, and return `{ok, problems}`.
- `formatStoryLint(result)`: pure. Return `''` when `!result` or `result.ok` or `!result.problems?.length`. Otherwise return plain text starting with `Story quality check failed:`, listing each `  PATH:LINE [CODE] MESSAGE` and `    > EXCERPT`, and ending with one rewrite instruction.

## Dependencies

- [Short scenario compiler](scenario-compile.prompt.md): shared `src/shared/story-criteria.mjs` (`extractStoryCriteria`, `normalizeLineEndings`).

## Scenario coverage

- Local preflight binds scenario criterion IDs to the numbered criteria of the named Story using the resolved criterion texts. Coverage combines the same Story criteria across files even when local IDs differ.
- A present `criteria_scope` is a nonempty array of nonblank strings. Positional strings follow the scenario compiler's binding rules. Refuse duplicates after binding, IDs that do not name a resolved Story criterion, and any scoped ID without an exact step check in that file. Additional exact checks can contribute coverage.
- A present `check_exemptions` is an array of objects with a unique `criterion_id` naming a resolved Story criterion and a nonblank string `reason`. A valid exemption accounts for that criterion in Story coverage. Every file still needs an exact step check, and a scoped ID always needs its own exact check.
- Only scenarios that pass local preflight contribute coverage. For a Story-wide check, report `unchecked-criteria` with the Story path and each uncovered numbered criterion. For an explicitly selected authored companion, validate the selected file's declarations and checks locally.
- [Story guide](../../skills/pdd/references/stories.md): authoring rules.
