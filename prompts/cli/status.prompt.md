# Offline repository status, files inventory, changed-code inspection, and staleness warnings

Shows a fast, offline view of a repository's prompts, Stories, tests, orphans, setup block, configured verification paths, file inventory, changed-code drift, and Git-only prompt-to-code staleness warnings.

Developers run `pdd status` constantly to check what is tracked and whether prompts or code fell behind each other. If status called the network, wrote lockfiles, ran slow preflights, or blocked CI on harmless formatting edits, it would feel sluggish and create merge conflicts.

**In short**
- Starts when a person runs `pdd status`, `pdd status --files`, `pdd status --changed`, or `pdd status --stale` (with optional `--from`, `--branch`, `--all`, `--check`, or `--json`).
- Limits: 100% offline, read-only, 0 AI calls, 0 checked-in lockfiles or header hashes, human overview shows up to `20` discovery warnings, and `--files` groups sections above `20` entries unless `--all` is set.
- When it says no: exits `2` on conflicting flags, escaping paths, or outside Git (except `--stale`, which fails open with `0` stale pairs and exit `0`), and exits `1` when `--check` detects drift.

![Inputs, outputs and dependencies of cli/status](status.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `inspect_status` | `{ cwd: text, paths?: text[], files: bool, changed: bool, stale: bool, from?: text, branch: bool, all: bool, check: bool }` | `{ schema_version: "pdd.status.v1", root, has_pdd_block: bool, counts, prompts, stories, tests, orphans, verify, changed_map?, stale?, stale_checked_pairs? }` | `git_required`, `invalid_flags`, `path_outside_repo` | `changed-map.evaluate_changed_map`, `file-owner.resolve_owners`, `git.root`, `git.exec`, `fs.read` |
| `run_status` | `{ cwd: text, paths?: text[], files: bool, changed: bool, stale: bool, from?: text, branch: bool, all: bool, check: bool, json: bool }` | `{ exit_code: int, stdout, stderr }` | `git_required`, `invalid_flags` | `inspect_status` |

## External ports

- `git.root`
- `git.exec`
- `fs.read`

## Dependencies

- [Changed-file ownership map](changed-map.prompt.md)
- [File owner lookup](file-owner.prompt.md)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [VerifyPath](../../contracts/lint-and-prove.md#verifypath)
- [RepoInstructionBlock](../../contracts/setup.md#repoinstructionblock)

</details>

## One status check from start to finish

Hannah runs `pdd status` inside `~/work/pocket`. It finds the Git root, spots the 4-line PDD block in `AGENTS.md`, and counts `12` prompts, `8` Stories, `8` tests, and `0` orphans without touching the network or running scenario preflight. It reads `pdd.json`, prints `Repo init: ready (AGENTS.md)` and the configured verify paths, and exits `0`. Next she runs `pdd status --stale`, which compares Git commit history for every bound prompt and code file without reading or writing any lockfile, warns if either side moved ahead, and still exits `0`. **Status never writes files, never calls AI models, and never touches the network.**

## Collecting repository status

### `inspect_status`

Validates the Git workspace and flags, scans the repository read-only, and returns the `pdd.status.v1` payload (`root`, `has_pdd_block`, `counts`, `prompts`, `stories`, `tests`, `orphans`, `verify`, `discovery_warnings`, optional `changed_map`, and optional `stale` with `stale_checked_pairs`).

**Passing `--from`, `--branch`, or `--check` automatically turns on `--changed`, and conflicting mode flags stop immediately before scanning.**

It says no in this order:

| # | Case | Answer |
|---|---|---|
| 1 | `--files` is combined with `--changed`, `--from`, `--branch`, `--check`, or explicit `paths` | `invalid_flags` |
| 2 | `--stale` is combined with `--files`, `--changed`, `--from`, `--branch`, or `--check` | `invalid_flags` |
| 3 | `--all` is passed when neither `--files` nor `--changed` (explicit or implied) is active | `invalid_flags` |
| 4 | `cwd` is outside any Git repository and `--stale` is not set | `git_required` |
| 5 | Any explicit path in `paths` escapes the repository root | `path_outside_repo` |

For example: passing `--files --branch` or `--stale --check` says no with `invalid_flags`, and passing `../other-repo` says no with `path_outside_repo`.

In overview mode, `has_pdd_block` checks repo-root `CLAUDE.md` and `AGENTS.md` (including in-repo symlinks resolving to regular files). It loads `pdd.json` `verify` safely and preserves the full `discovery_warnings` list in the returned payload. In changed mode, it delegates directly to `evaluate_changed_map` and includes `changed`, `changed_map`, and optional `check: { ok, exit_code, drifted, reminders }`.

In stale mode (`--stale`), it discovers every bound `(prompt, code)` pair from `pdd-bindings.json` (`pdd.bindings.v1`) and top-of-file `Prompt:` / `Generated from` headers (excluding test files, fixtures, and examples), optionally filtered to pairs matching explicit `paths`. Using read-only Git history (topological commit order with optional index locks disabled) and uncommitted working-tree state alone — with zero lockfiles (`pdd.lock.json`) and zero hashes in `pdd-bindings.json` or headers — it compares the latest commit order of each pair:

- Same latest commit (or both modified in the working tree) → in sync (not reported).
- Prompt has a newer commit (or uncommitted modification while code is clean) and none of its owned code files were updated as recently → `prompt-newer-than-code`.
- Code has a newer commit (or uncommitted modification while prompt is clean) → `code-newer-than-prompt`.

Each entry in `stale` carries `{ prompt, code, direction, prompt_commit, code_commit }`, where uncommitted files report `"working-tree"` and clean committed files report their short commit SHA (or `null` when older than a shallow/history boundary). Outside a Git repository or when `HEAD` has zero commits yet, `--stale` fails open with `stale: []` and `stale_checked_pairs: 0`.

## Rendering output and exit codes

### `run_status`

Formats the inspected status as plain text or `pdd.status.v1` JSON and returns `{ exit_code, stdout, stderr }`.

**When piped into a short reader such as `head`, a broken pipe (`EPIPE`) closes cleanly with exit code `0`.**

Human output follows four clean views:

- Overview mode prints `Repo init: ready (<file>)` or `Repo init: optional (run pdd init to add the 4-line PDD block)`, hides the `Verify paths` line when neither `verify.paths`, `verify.test`, nor config errors exist, and prints at most `20` discovery warnings followed by a `+M more` hint pointing to `--json` and `pdd lint`.
- Files mode (`--files`) prints `Prompts`, `Stories`, `Tests`, and non-empty `Orphans`. Without `--all`, any section with more than `20` entries groups alphabetically by parent folder with counts and suggests `--files --all` or `--json`.
- Changed mode (`--changed`) prints the changed-code ownership map and drift reminders.
- Stale mode (`--stale`) prints each stale pair with its direction (`prompt-newer-than-code` or `code-newer-than-prompt`) and commit markers as an advisory warning, noting that behavioral verification stays `pdd test --target both` and `pdd prove`. When zero pairs are stale (or outside Git / unborn `HEAD`), it prints a clean zero-stale summary.

Exit codes: `0` on clean success and always `0` on `--stale` (warning-only, never a hard CI blocker), `1` when `--check` detects drift or a structural error occurs, and `2` on `git_required` (writing `pdd status needs a Git repository.\nFix: run it inside your project, or run \`git init\`.` to `stderr`), `invalid_flags`, or an escaping path.

For example: a repository where `prompts/calc.prompt.md` was edited in a newer commit than `src/calc.js` prints a `prompt-newer-than-code` warning under `pdd status --stale`, emits that pair in `stale` under `pdd status --stale --json`, creates zero lockfiles, and exits `0`.
