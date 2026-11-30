# Story structural lint

Run deterministic offline structural checks on authored Story files so every Story declares a non-empty `## Acceptance criteria` section, with zero network, GitHub, Herdr, interpreter, model calls, or file writes. Leave semantic review (role specificity, vague criteria, criterion count, length, leaked implementation details) to AI lint (`pdd lint --ai`), never offline prose regexes.

## Dependencies

None.

## Domain decisions

### Path eligibility and line scanning

- **Lintable paths (`isLintableStoryPath`):** return `true` for canonical repo-relative `.md` paths (at most `1,000` chars, `/` separators, no empty, `.`, `..`, `.git`, or control-char segments) inside `user_stories` or `pdd/stories` at any depth, except `PLAN.md` and `README.md` (any case).
- **Line normalization:** scan with 1-based line numbers normalizing LF `\n`, CRLF `\r\n`, lone CR `\r`, and optional UTF-8 BOM via `normalizeLineEndings` (`src/shared/story-criteria.mjs`).
- **Formatting exclusions:** treat Markdown fenced blocks (```` ``` ```` or `~~~`, closed by same mark and at least opening length) and HTML comments (`<!-- … -->`, including multi-line) strictly as formatting while preserving line numbers.

### Problem rules and formatting

- **`story-missing-criteria`:** when `criteriaHygiene` is enabled (`true` default in `lintStory`, `false` default in `lintStories`), flag Stories lacking `## Acceptance criteria` (`## Acceptance`) or having zero numbered (`1.`, `1)`) or top-level bullet (`-`, `*`, `+`) items outside fences/comments.
- **Line & record:** report at the heading line when present, else first non-empty line (or line `1`). Each problem is `{ path, line, code, message, fix, excerpt }`, with `excerpt` being the trimmed offending line cut to at most `140` chars.
- **`formatStoryLint(result)`:** return `''` when `result` is falsy, `result.ok` is true, or `result.problems` is absent/empty. Else return plain text starting with `Story quality check failed:`, listing each `  PATH:LINE [CODE] MESSAGE` and `    > EXCERPT`, ending with one rewrite instruction.

## Operations

Module: `src/story-lint.mjs` (all operations pure).

| Operation | Input | Output |
|---|---|---|
| `isLintableStoryPath` | `path` | `boolean` |
| `lintStory` | `text`, `{ path = 'user_stories/story.md', criteriaHygiene = true } = {}` | `{ ok, path, problems }` (`ok` true when `problems` empty) |
| `lintStories` | `entries = []`, `{ criteriaHygiene = false } = {}` | `{ ok, problems }` (skips non-lintable rows; lints rest in order) |
| `formatStoryLint` | `result` | Formatted string or `''` |

## Caller navigation

- [Story guide](../../skills/pdd/references/stories.md): authoring rules that this check enforces locally.
- Local lint and verification callers: run `lintStories` or `lintStory` on authored Story files.
