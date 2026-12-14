# Changed-file ownership map

Maps touched repository files to their owning `.prompt.md` contracts, counts unified diff lines and changed top-level symbols, filters non-product noise from `unowned`, and evaluates offline structural drift (`--check`).

When code changes without reviewing its prompt—or when an owning prompt disappears—contracts quietly drift from reality. Fast offline mapping with strict path and symlink guards catches real structural breaks without false alarms or AI calls.

**In short**
- Starts when a person runs `pdd status --changed` or asks for a changed-file ownership check.
- Limits: strictly read-only with zero AI or network calls; rejects `--from` refs past 256 characters, config files past 1 MiB, and probes the first 8 KiB for binary files.
- When it says no: running outside Git, mixing incompatible scopes, unsafe paths, or invalid bindings exit `2`; `--check` exits `1` only on structural drift (`deleted`, `prompt-missing`, `prompt-stale`).

![Inputs, outputs and dependencies of cli/changed-map](../../.pdd/cards/cli/changed-map.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `analyze_changed_map` | `{ cwd: text, files?: text[], from?: text, all: bool, branch: bool }` | `{ ok: bool, exit_code: int, report?, error? }` | `git_required`, `invalid_scope`, `unsafe_path`, `invalid_bindings` | `file-owner.resolve_owners`, `git.exec`, `fs.read` |
| `evaluate_changed_map` | `{ cwd: text, files?: text[], from?: text, all: bool, branch: bool, check: bool }` | `{ ok: bool, exit_code: int, report?, error? }` | `git_required`, `invalid_scope`, `unsafe_path` | `analyze_changed_map` |
| `extract_diff_summary` | `{ diff_text: text }` | `{ added: int, removed: int, changed_symbols }` | — | — |
| `reminder_for_module` | `{ path: text, owner: text, status: text }` | `{ reminder?: text }` | — | — |

## External ports

- `git.exec`
- `fs.read`

## Dependencies

- [File owner lookup](file-owner.prompt.md)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One branch check with Hannah

Hannah edits `src/orders.rs` without changing `prompts/orders.prompt.md` and runs `pdd status --changed --check`. PDD reads the Git diff offline, resolves the owning prompt from the `// Prompt:` header, and counts the added lines, removed lines, and changed symbols. It marks `src/orders.rs` as `changed` with an advisory reminder to verify its prompt. Because no module is deleted, missing its prompt, or stale, `--check` passes with exit `0`.

## Scope modes, safety guards, and status order

**Implicit scans filter out non-product noise while unsafe paths, broken config files, and structural ownership drift fail closed.**

Explicit `files` cannot be combined with `--from`, `--branch`, or `--all` (exit `2`). A `--from` ref must be at most 256 characters with no whitespace, control characters, `...`, or leading `-`. `--branch` diffs `merge-base(defaultBranch, HEAD)..HEAD` plus the working tree. Default working-tree mode widens automatically to `branch` on a clean committed branch ahead of the default branch (`scope.widened_from = "working-tree"`), and working-tree `--check` widens to `--all` when zero owned modules appear in the working tree. An empty scope exits `0` with `ok: true`.

Paths with a leading `-`, backslashes, control characters, `..`, escaping roots, symlinks (`O_NOFOLLOW`), or secret paths exit `2`. Symlinked, oversized (over 1 MiB), or invalid `pdd-bindings.json`, `pdd.json`, or `pdd-workspace.json` files also exit `2`. Binary probing inspects the first 8 KiB: explicit or owned binary files exit `2`, while unowned binaries are skipped during repo scans. Implicit repo scans skip `fixtures/` and `examples/` before ownership lookup unless bound in `pdd-bindings.json`, and keep tests, docs, prompts, Stories, fixtures, examples, `.github/**`, `.pdd/**`, dotfiles, manifests, lockfiles, and ignored globs out of `unowned`, reporting only genuine unowned production source files.

Read module statuses from top to bottom. The first matching row decides `status` and `--check`:

| # | Condition | Module `status` | `--check` |
|---|---|---|---|
| 1 | Bound module deleted on disk | `deleted` | fail (exit `1`) |
| 2 | Owning `.prompt.md` missing or unreadable | `prompt-missing` | fail (exit `1`) |
| 3 | Legacy `sha256` header disagrees | `prompt-stale` | fail (exit `1`) |
| 4 | Both code and owning prompt changed | `reconciled` | pass (exit `0`) |
| 5 | Code changed without owning prompt | `changed` | pass (exit `0`) |
| 6 | Owning prompt changed without code | `prompt-changed` | pass (exit `0`) |
| 7 | Valid header or binding, neither changed | `current` | pass (exit `0`) |

A missing prompt on one module records `prompt-missing` without stopping the rest of the scan. For example: a repo has one file with a deleted prompt (`prompt-missing`) and one code-only edit (`changed`); both appear in the report, and `--check` exits `1` because of the `prompt-missing` entry.

## Analyzing, grading, and summarizing changes

### `analyze_changed_map`

Computes the read-only ownership map across the selected scope with zero AI, network, or write calls.

**Running outside Git, mixing incompatible scope flags, or reading an unsafe path or invalid config file exits `2`.**

For example: Hannah passes `files: ["src/orders.rs"]` together with `branch: true`; `analyze_changed_map` says no with `invalid_scope` and exit `2`.

It says no when:

- `cwd` is outside a Git repository → `git_required`
- incompatible scope options are combined or `--from` is invalid → `invalid_scope`
- a path fails traversal, control-character, symlink, secret, or explicit binary checks → `unsafe_path`
- `pdd-bindings.json`, `pdd.json`, or `pdd-workspace.json` is symlinked, larger than 1 MiB, or invalid → `invalid_bindings`

### `evaluate_changed_map`

Turns the ownership map into `drifted` errors and advisory `reminders` in the `pdd.changed-map.v1` envelope.

**Under `check: true`, only `drifted` items (`deleted`, `prompt-missing`, `prompt-stale`) or structural ownership violations exit `1`, while code-only (`changed`) and prompt-only (`prompt-changed`) reminders exit `0`.**

For example: Hannah edits only `prompts/orders.prompt.md`; the module gets status `prompt-changed` with a reminder, `drifted` stays empty, and `evaluate_changed_map` with `check: true` exits `0`.

It says no when:

- `cwd` is outside a Git repository → `git_required`
- scope options are invalid → `invalid_scope`
- a path fails security or binary checks → `unsafe_path`

### `extract_diff_summary`

Counts `added` lines, `removed` lines, and `changed_symbols` directly from unified diff text.

**It parses unified diff text purely in memory with zero Git or filesystem calls.**

For example: a unified diff adds 4 lines inside `fn place_order`, removes 1 line, and adds 0 other hunks; the summary reports `added: 4`, `removed: 1`, and `changed_symbols` naming `place_order`.

### `reminder_for_module`

Builds the advisory reminder text for a single module from its `path`, `owner`, and `status`.

**Only `changed` and `prompt-changed` modules receive a reminder; every other status returns no reminder.**

- `changed`: `Verify <owner> still matches <path> (OK for pure bugfixes or split prompt/code PRs).`
- `prompt-changed`: `<owner> changed; regenerate or verify <path> (OK when the edit does not change behavior).`

For example: `status` is `reconciled` for `src/orders.rs`; `reminder_for_module` returns no reminder because both code and prompt changed together.
