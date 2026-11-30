# Read-only prompt drift and symbol-change inspection (`pdd-core update`)

Own `crates/pdd-core/src/core/update.rs` and `crates/pdd-core/src/core/diff_symbols.rs`. Export `extractDiffSummary`, `analyzeUpdate`, and `runUpdate` to compare code files against their owning prompts and changed top-level symbols using local Git metadata and working-tree files only — strictly read-only with zero file writes, zero network calls, and zero AI calls.

## Domain decisions

- **Strictly read-only offline contract:**
  - Never write `.pdd/sync/` sidecars, `.prompt.md` files, source headers, or `pdd-bindings.json`. `report.updated` is **always `[]`**.
  - Reject `--write` before any Git/FS call with `exitCode: 2` and 4-part diagnostic starting with `Location: pdd update --write`.
  - Reject `--check` combined with `--write` before any Git/FS call with `exitCode: 2` and exact error `"Cannot combine --check and --write."`.
  - Reject combining mutually exclusive scope selectors (`FILE...`, `--from`, `--branch`, `--all`) before any Git/FS call with `exitCode: 2`.
- **Scoped target selection:**
  - `files` (`FILE...`): scope strictly to those canonical repo-relative regular files (detecting untracked explicit files so new files report full additions and symbols).
  - `from` (`--from RANGE`): accept `<base>..<head>` or `<base>` (normalized to `<base>..HEAD`). Reject empty strings, length `> 256`, whitespace, control chars, `...`, multiple `..`, or any segment starting with `-` with `exitCode: 2` before calling Git.
  - `branch` (`--branch`): `merge-base(defaultBranch, HEAD)..HEAD` (via `resolve_default_base_ref`) merged with working-tree changes.
  - `all` (`--all`): all Git-tracked non-secret regular files merged with working-tree status (`trackedOnly` distinguishes unmodified tracked entries from working-tree changes).
  - Default working-tree scope: merge `git diff --name-status -z -M HEAD` (when `HEAD` exists) with `git status --porcelain=v1 -z -uall`, ignoring `.pdd/**`. On a clean committed branch ahead of the default branch (`0` non-`.pdd` working-tree entries and `merge-base != HEAD`), widen automatically to `branch` (`scope.widened_from = "working-tree"`). Under default working-tree `--check`, when `modules` and `prompts` are both empty, widen to `all` (`scope.widened_from = "working-tree"`).
  - Outside a Git repository: stderr `"pdd update works inside a Git repository.\n"`, `exitCode: 2`. Empty scope returns `exitCode: 0`, `ok: true`, and empty arrays.
- **Security, secret isolation, binary probing, and fail-closed bindings:**
  - Validate every path with `canonical_repo_path` / `resolve_user_path`; reject symlinks, escaping paths, and secret paths (`is_secret_path`, `exitCode: 2`; in `--all`, skip non-canonical/secret entries safely and record eligible unowned symlinks/non-regular entries as `"symlink (skipped)"` / `"non-regular entry (skipped)"`).
  - Fail closed (`exitCode: 2`) when `pdd-bindings.json` is a symlink, unreadable, `> 64 KiB`, invalid JSON, or fails `pdd.bindings.v1` schema, or when `pdd.json` / `pdd-workspace.json` is a symlink.
  - Probe binary files via an 8 KiB prefix NUL-byte check: reject explicit or owned binary files (`exitCode: 2`); record eligible unowned binary files under `unowned[]` with reason `"binary file (skipped)"`. Cap full text reads at `10 MiB`.
- **Unified diff & symbol extractor (`extractDiffSummary`):**
  - Count added (`+`) and removed (`-`) lines skipping `+++ ` and `--- ` file headers.
  - Extract changed top-level symbols across JS/TS (`export ... function/const/let/var/class/interface/type/enum`, top-level `function`), Python (`def`, `async def`, `class`), Go (`func`), and Rust (`pub(...) fn/struct/enum/trait/type/const`, top-level `fn/struct/enum/trait/type/const`) using linear-time non-backtracking parsers.
  - Classify each symbol as `"added"` (only in `+` lines), `"removed"` (only in `-` lines), or `"updated"` (in both `+` and `-` lines), sorted ascending by `symbol`.
- **Ownership classification & `--check` verdict:**
  - Resolve ownership via [File owner lookup](owner.prompt.md). Audit every `pdd-bindings.json` entry in `--all` scope or whenever `pdd-bindings.json` is touched; mark missing bound files `deleted`.
  - Fail with `exitCode: 1` on active misplaced test prompts (`is_test_prompt_path`), missing/unreadable owning prompts for active modules, or prompt-less `pdd-bindings.json` entries.
  - Classify `(module, owner)` pairs in strict precedence (`prompt-stale` > `deleted` > `changed` > `reconciled` > `current`):

| Status | Condition | `--check` verdict | Report bucket |
| --- | --- | --- | --- |
| `deleted` | Bound module in `pdd-bindings.json` missing on disk | Fail (`exitCode: 1`, `ok: false`) | `drifted[]` |
| `prompt-stale` | Legacy `(sha256: ...)` / `sha256=` header disagrees with current prompt | Fail (`exitCode: 1`, `ok: false`) | `drifted[]` |
| `changed` | Hashless owned module changed in scope without owning prompt changing | Pass (`exitCode: 0`, advisory) | `reminders[]` |
| `reconciled` | Owned module and owning prompt both changed in scope | Pass (`exitCode: 0`) | *(clean)* |
| `current` | Valid hashless header, matching legacy hash, or valid binding with no change | Pass (`exitCode: 0`) | *(clean)* |

  - Filter `unowned[]` in implicit scopes via `is_implicit_unowned_excluded` (using `pdd.json` ignore globs when present); report explicit `FILE...` unowned targets directly.
  - Populate `reminders[]` entries with `{ path, owner, status: "changed", message: "Verify <owner> still matches <path> (OK for pure bugfixes or split prompt/code PRs)." }`.
  - In plan mode (`check: false`), return `exitCode: 0`, `ok: true`. In check mode (`check: true`), return `exitCode: 1`, `ok: false` iff `drifted.length > 0` or a structural ownership failure occurred; otherwise `exitCode: 0`, `ok: true`.
  - **Human text output & `EPIPE`:** when `json: false`, print concise sections for scope (`Scope: <kind>[ (<range>)]`), `Drifted:` (when non-empty), `Reminders:` (when non-empty), `Unowned:` (when non-empty), and `Clean: no prompt drift detected.` when all three are empty. Handle `EPIPE` on stdout cleanly with exit code `0`.

## Public contract

- `extractDiffSummary({ diffText }) -> { added: integer, removed: integer, changed_symbols: { kind: "added" | "removed" | "updated", symbol: string }[] }`
- `analyzeUpdate({ cwd, files, from?, all, branch, check, write }) -> { ok: boolean, exitCode: 0 | 1 | 2, error: string | null, root: string | null, report: UpdateSyncReport | null }`:
  - `UpdateSyncReport`: `{ schema_version: "pdd.update-sync.v1", ok: boolean, mode: "plan" | "check", scope: { kind: "files" | "from" | "branch" | "all" | "working-tree", range: string | null, widened_from?: "working-tree", files: string[] }, prompts: PromptGroup[], modules: ModuleRow[], unowned: { path: string, reason: string }[], drifted: { path: string, owner: string, status: string }[], reminders: { path: string, owner: string, status: string, message: string }[], updated: [] }`.
- `runUpdate({ cwd, files, from?, all, branch, check, write, json }) -> { exit_code: 0 | 1 | 2, stdout: string, stderr: string }`:
  - Uses injected read ports `git.entries`, `git.diff`, and `fs.readFile`.

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `resolve_user_path`, `is_secret_path`, `is_test_owned_path`, `is_test_prompt_path`, `is_implicit_unowned_excluded`, `matches_glob`, `resolve_default_base_ref`.
- [File owner lookup](owner.prompt.md): `resolveOwners`, `prompt_header_hash`, `header_hash_state`.

## Moving-target parity notes

- When an owning prompt changes while its owned code file is untouched, classify the module as `prompt-changed` and emit the reminder `"<owner> changed; regenerate or verify <path> (OK when the edit does not change behavior)."`.
- Emit the full `pdd.update-sync.v1` module record (`path`, `owner`, `owners`, `source`, `certain`, `status`, `prompt_sha256`, `header_state`, `diff_stats`, `changed_symbols`, `deleted`, `renamed_from`, `note`) and always include `prompts` and `modules` arrays even when empty.
