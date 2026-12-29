# File owner lookup

Finds each file’s owning prompt from its top-of-file owner line, entirely offline.

Guessing ownership from filenames or prose comments creates false links and sends agents to edit the wrong prompt. Reading only explicit declarations inside a fixed top-of-file window keeps ownership fast, deterministic, and trustworthy.

**In short**
- Starts when a person runs `pdd owner`, when status checks map files to prompts, or when offline lint checks for test files claiming prompt owners.
- Limits: reads only complete lines inside the first 4,096 UTF-8 bytes (skipping lines over 1,100 characters) in files that can hold an owner comment.
- When it says no: exits `2` outside a Git repository (`git_required`) or when a requested path falls outside the repo (`path_outside_repo`).

![Inputs, outputs and dependencies of cli/file-owner](../../.pdd/cards/cli/file-owner.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `header_entries` | `{ content: text }` | `{ entries: [{ prompt: text, line: int, hash?: text }] }` | — | — |
| `resolve_owners` | `{ paths: text[], all_paths: text[], heads, prompts }` | `{ schema_version: "pdd.owner.v1", files }` | — | — |
| `find_test_prompt_violations` | `{ root: text, prompt_paths: text[], check_paths: text[] }` | `{ ok: bool, violations: LintFinding[] }` | — | `git.files`, `fs.read` |
| `run_owner` | `{ cwd: text, paths: text[], json: bool }` | `{ exit_code: int, stdout, stderr }` | `git_required`, `path_outside_repo` | `git.files`, `fs.read` |

## External ports

- `git.files`
- `fs.read`

## Dependencies

- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One owner lookup from start to end

Omar runs `pdd owner orders/billing.rs` inside his Git checkout. The lookup reads the first 4,096 bytes of the file, finds `// Prompt: prompts/orders/billing.prompt.md` on line 1, and checks that the prompt exists in the repo. It prints `orders/billing.rs: prompts/orders/billing.prompt.md (header)` and exits `0` without making any network or AI call.

## Explicit ownership rules

**Only an owner line in the file’s top-of-file comment window confers ownership.** Prose mentions and filename stem matches can suggest an owner. They leave `owner` as `null` and `owners` empty. JSON, plain text, CSV, and binary files are unowned. Any leftover `pdd-bindings.json` file at the repository root is ignored — it never confers ownership, never produces `test-file-claim` errors, and never blocks `pdd owner` or `pdd lint`.

When only a hint exists, output can suggest adding a `// Prompt:` header and leaves `owner` as `null`.

## Parsing headers and resolving owners

### `header_entries`

Scans the first `4096` UTF-8 bytes of a file in linear time and returns canonical `Prompt:` ownership entries with 1-based line numbers. **Code examples inside Markdown fences and non-canonical paths are always ignored.**

- Read only complete lines within the first `4096` UTF-8 bytes; drop a truncated final line and skip any line longer than `1100` characters.
- Track Markdown fence delimiter characters (`` ` `` or `~`) and fence lengths of `3` or more so nested examples in documentation never claim ownership.
- Recognize `Prompt: <path>.prompt.md` and legacy `Generated from <path>.prompt.md` in comments introduced by `//`, `#`, `--`, `;`, `%`, `!`, `/* */`, `*`, `<!-- -->`, `{/* */}`, `"""`, or `'''`. CSS uses `/* Prompt: prompts/site.prompt.md */`. TOML, systemd `.service` and `.timer` units, and Caddyfile use `# Prompt: prompts/config.prompt.md`. Front matter keys alone convey no ownership.
- Drop any non-canonical path: absolute paths, backslashes, control characters, `.`, `..`, or paths entering `.git`.

For example: line 2 of a Rust file reads `// Prompt: prompts/orders.prompt.md`, and line 12 inside a doc-comment ` ``` ` fence shows `// Prompt: prompts/example.prompt.md`. `header_entries` returns only line 2 (`prompts/orders.prompt.md`).

### `resolve_owners`

Returns the `pdd.owner.v1` ownership map from file headers, where each entry in `files` has `{ path, owner, owners, source, certain }`. **Each distinct `header` prompt appears in line order, with `owner` set to the first entry (and `source: "header"`) or `null` (with `source: null` and `owners: []`).**

A missing owning prompt or an unreadable file head sets `certain` to `false`. For example, if the owner line in `src/main.rs` names a missing `prompts/main.prompt.md`, the map lists that prompt from `header` with `certain: false`.

### `find_test_prompt_violations`

Scans requested paths and reports blocking `test-file-claim` [LintFinding](../../contracts/lint-and-prove.md#lintfinding) errors whenever a test file carries an explicit `header` prompt owner. **Mixing a test-prompt path with a normal prompt never hides an ordinary misplaced-owner finding.**

Each finding uses the owner line’s exact line number.

For example: `tests/orders.test.mjs` has `// Prompt: prompts/orders.prompt.md` on line 1. `find_test_prompt_violations` returns `ok: false` with a `test-file-claim` error pointing to `tests/orders.test.mjs` line `1`.

### `run_owner`

Resolves prompt owners for all requested paths in a single repository scan and formats either plain lines or `pdd.owner.v1` JSON. **Each path prints `<path>: <owner> (<source>)` or `<path>: no owner` and exits `0` on clean lookup.**

It says no (exit `2`) when:

- `cwd` is outside a Git repository → `git_required`, printing `pdd owner needs a Git repository.\nFix: run it inside your project, or run \`git init\`.` to `stderr`
- any requested path resolves outside the repository root → `path_outside_repo`

For example: Omar runs `pdd owner ../outside.rs` from his repository root. `run_owner` refuses with `path_outside_repo` and exits `2`.
