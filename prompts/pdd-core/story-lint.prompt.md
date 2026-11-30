# Story quality and structural lint

Own `crates/pdd-core/src/core/story_lint.rs`. Run deterministic offline structural and clarity checks on authored `user_stories/**/*.md` files so every Story names a real actor, declares concrete bounded `## Acceptance criteria`, and links only existing Git-visible prompts. Pure module: zero filesystem I/O, zero network or AI calls.

## Domain decisions

- **Story path eligibility (`is_lintable_story_path`):**
  - Return `true` only when `path` passes `canonical_repo_path`, ends in `.md`, contains a `user_stories` or `pdd/stories` directory segment at any depth, and has a basename other than `PLAN.md` or `README.md` (case-insensitive).
- **Formatting preservation & section scope:**
  - Strip HTML comments (`<!-- ... -->`, including multi-line) to spaces while preserving line breaks and exact 1-based line numbers.
  - Track Markdown code fences (`` ``` `` or `~~~`, closed only by the same delimiter character of length `>=` opening length with only trailing whitespace; single-line inline backtick spans never open a fence) and skip lines inside fences for clarity checks.
  - Inspect `# ` title lines, opening intro lines before the first `## `, `## Acceptance criteria` (`## Acceptance`, case-insensitive), and `## What must not change` (`## Must not change`, case-insensitive). Skip other `## ` sections for clarity rules.
- **Runner command stripping & grounding anchors:**
  - Before evaluating `story-vague-criterion`, strip quoted/backticked runner commands (`node`, `npm`, `pnpm`, `yarn`, `pytest`, `cargo`, `go`, `pdd`, `pdd-core`) so CLI command strings neither create false vague hits nor falsely ground a line.
  - A criterion line is grounded if it contains a quoted UI literal (`"..."` or boundary-isolated `'...'`) outside stripped runner commands OR a concrete outcome anchor (`exits? with (code|status) <N>`, `HTTP <NNN>`, `status (code )?<N>`, `<N> times?`, `saves nothing`).
- **Story diagnostic rules (strictly linear-time scanning — zero backtracking regexes):**

| Code | Severity | Scope | Trigger | Reported line |
| --- | --- | --- | --- | --- |
| `story-missing-criteria` | `error` | Whole file (`criteria_hygiene: true`) | Missing `## Acceptance criteria` (`## Acceptance`) heading, or `0` numbered (`1.`/`1)`) and `0` top-level bullet (`-`/`*`/`+`) items outside fences/comments | Heading line, or first non-empty line (`>= 1`) |
| `story-broken-prompt-ref` | `error` | Whole file (when `visible_files` supplied) | Relative Markdown link to another prompt file outside code fences, OR entry inside a `` ```pdd-boundary `` fence, that resolves to a `.prompt.md` path absent from `visible_files` | Matching line |
| `story-generic-role` | `warn` | Title, intro, criteria, must-not-change | Unqualified `As a/an/the (end[- ])?(user\|system\|caller)` before `,`/`;`/`.`/EOL/`I want\|can\|need` | Matching line |
| `story-vague-criterion` | `warn` | `## Acceptance criteria` | Unquoted vague filler (`works? correctly`, `handled? gracefully`, `properly handled`, `as expected`, `seamlessly`, `gracefully`, `properly`, `correctly`) with no UI literal or grounded outcome anchor | Matching line |
| `story-bloated-criteria` | `warn` | `## Acceptance criteria` (`criteria_hygiene: true`) | `> 6` acceptance items (numbered items if any exist, else top-level bullets, ignoring wrapped continuations) | Line of 7th item |
| `story-too-long` | `warn` | Whole file (`criteria_hygiene: true`) | `> 35` lines after trimming trailing blank lines | Line `36` |

- **Output sorting & formatting:**
  - Sort `problems` ascending by `(line, code)`.
  - Each problem has `{ path, line, code, severity, message, fix, excerpt }` where `excerpt` is the trimmed offending line truncated to `<= 140` characters (appending `…` when truncated).
  - `ok` is `true` iff `problems` is empty.

## Public contract

- `is_lintable_story_path({ path }) -> { lintable: boolean }`
- `lint_story({ path, text, criteria_hygiene, visible_files }) -> { ok: boolean, path: string, problems: StoryLintProblem[] }`
- `format_story_lint({ result }) -> { formatted: string }`

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`.

## Moving-target parity notes

- Normalize CRLF and CR line endings before scanning Story headings and acceptance criteria, using pure linear-time character/slice parsers with zero compiled regexes.
