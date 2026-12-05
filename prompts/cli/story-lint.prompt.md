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
- [Story structure](../../skills/pdd/references/stories.md#2-story-structure): authoring rules for Story files.
