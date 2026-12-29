# Offline repository status, files inventory, and changed-code inspection

Shows a fast, offline view of a repository's prompts, Stories, tests, orphans, setup block, configured verification paths, file inventory, changed-code drift, and parallel slice wave plan.

Developers run `pdd status` constantly to check what is tracked and whether code changes left prompts behind. If status called the network, ran slow preflights, or accepted conflicting flags, it would feel sluggish and hide real drift.

**In short**
- Starts when a person runs `pdd status`, `pdd status --files`, `pdd status --changed`, `pdd status --slices`, or `pdd status --graph` (with optional `--no-git` for `--graph`, or `--from`, `--branch`, `--all`, `--check`, or `--json`).
- Limits: 100% offline, read-only, 0 AI calls, human overview shows up to `20` discovery warnings, and `--files` groups sections above `20` entries unless `--all` is set.
- When it says no: exits `2` outside Git or on conflicting flags or escaping paths, and exits `1` when `--check` detects drift or `--slices` finds an invalid slice plan.

![Inputs, outputs and dependencies of cli/status](../../.pdd/cards/cli/status.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `inspect_status` | `{ cwd: text, paths?: text[], files: bool, changed: bool, slices?: bool, from?: text, branch: bool, all: bool, check: bool }` | `{ schema_version: "pdd.status.v1", root, instruction_file?, has_pdd_block: bool, instruction_files, counts, prompts, stories, tests, orphans, verify, staleness, discovery_warnings, sparse_excluded_paths?, changed_map?, slices?: SlicePlan }` | `git_required`, `invalid_flags`, `path_outside_repo` | `changed-map.evaluate_changed_map`, `file-owner.resolve_owners`, `verification-records.inspect_staleness`, `slice-plan.plan_slices`, `git.root`, `git_files.list`, `fs.read` |
| `run_status` | `{ cwd: text, paths?: text[], files: bool, changed: bool, slices?: bool, from?: text, branch: bool, all: bool, check: bool, json: bool }` | `{ exit_code: int, stdout, stderr }` | `git_required`, `invalid_flags` | `inspect_status` |

## External ports

- `git.root` takes `{ cwd }` and returns `{ root }` (or `null` when outside Git).
- `git_files.list` takes `{ root }` and returns `{ files, sparse_exclusions }` relative to the Git root.
- `fs.read` takes `{ path }` with an absolute file path and returns `{ value }` (`{ kind: "file", content: text }` or `null`).

## Dependencies

- [Changed-file ownership map](changed-map.prompt.md)
- [File owner lookup](file-owner.prompt.md)
- [Verification records](verification-records.prompt.md)
- [Parallel slice planner](slice-plan.prompt.md)
- [StalenessWarning](../../contracts/verification-records.md#stalenesswarning)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [VerifyPath](../../contracts/lint-and-prove.md#verifypath)
- [SlicePlan](../../contracts/lint-and-prove.md#sliceplan)
- [RepoInstructionBlock](../../contracts/setup.md#repoinstructionblock)

</details>

## One status check from start to finish

Hannah runs `pdd status` inside `~/work/pocket`. It finds the Git root, spots the 4-line PDD block in `AGENTS.md`, and counts `12` prompts, `8` Stories, `8` tests, and `0` orphans without touching the network or running scenario preflight. It reads `pdd.json`, prints `Repo init: ready (AGENTS.md)` and the configured verify paths, and exits `0`. Next she runs `pdd status --changed --check`, which delegates to the changed-file map and confirms zero prompt drift. **Status never writes files, never calls AI models, and never touches the network.**

## Collecting repository status

### `inspect_status`

Validates the Git workspace and flags, scans the repository read-only, and returns the `pdd.status.v1` payload (`root`, `instruction_file`, `has_pdd_block`, `instruction_files`, `counts`, `prompts`, `stories`, `tests`, `orphans`, `verify`, `discovery_warnings`, the `staleness` warning list, optional `changed_map`, and optional `slices`).

**Passing `--from`, `--branch`, or `--check` automatically turns on `--changed`, and conflicting mode flags stop immediately before scanning.**

It says no in this order:

| # | Case | Answer |
|---|---|---|
| 1 | `cwd` is outside any Git repository (applies to every mode, including `--slices`) | `git_required` |
| 2 | `--slices` is combined with `--files`, `--changed`, `--from`, `--branch`, `--check`, `--all`, or explicit `paths` | `invalid_flags` |
| 3 | `--files` is combined with `--changed`, `--from`, `--branch`, `--check`, or explicit `paths` | `invalid_flags` |
| 4 | `--all` is passed when neither `--files` nor `--changed` (explicit or implied) is active | `invalid_flags` |
| 5 | Any explicit path in `paths` escapes the repository root | `path_outside_repo` |

For example: passing `--slices --files` or `--files --branch` says no with `invalid_flags`, and passing `../other-repo` says no with `path_outside_repo`.

In overview mode, status always inspects both repo-root `CLAUDE.md` and `AGENTS.md` (including in-repo symlinks resolving to regular files) without stopping after `CLAUDE.md`. It preserves backward-compatible `instruction_file` and `has_pdd_block` while returning per-file `instruction_files` entries (`{ file, status, has_pdd_block }`, where `status` is `current`, `outdated`, `absent`, `missing`, `malformed`, `unreadable`, or `outside_repo` compared against canonical `PDD_BLOCK`). Any leftover `pdd-bindings.json` at the repository root is ignored and never blocks `pdd status`. It loads `pdd.json` `verify` safely and preserves the full `discovery_warnings` list in the returned payload. In changed mode, it delegates directly to `evaluate_changed_map` and includes `changed`, `changed_map`, and optional `check: { ok, exit_code, drifted, reminders }`. In slices mode (`slices: true`), after passing the workspace and flag guards above, it keeps the standard `pdd.status.v1` repository envelope (`counts`, `prompts`, etc.), reads `<root>/product/plan.md` safely inside the repository root via `fs.read` (ignoring out-of-repo symlinks just like `has_pdd_block`), unwraps `value.content` (or `""` when `value` is `null`), calls `slice-plan.plan_slices` with `{ plan_text: content, plan_path: "product/plan.md" }`, and attaches the returned [SlicePlan](../../contracts/lint-and-prove.md#sliceplan) verbatim as `slices` (with `present: false` and `valid: true` when `product/plan.md` is absent or has no `## Runs` table).

The overview and file inventory omit absent tracked paths that Git marks `skip-worktree`, preserve unignored untracked documents, and keep discovery diagnostics for genuine missing sources. If a materialized Story requires an excluded prompt or test, its discovery diagnostic explains how to include the required path. The text and JSON views disclose the sparse checkout scope and the count of excluded tracked paths. JSON reports the count in `sparse_excluded_paths` when paths are excluded.

For overview status, including `--json`, compare the current files with verification records for the discovered prompts in scope. Return `staleness: []` when there are no warnings. Sort warnings by prompt path and emit each prompt's warnings in the order defined by the verification records prompt.

## Rendering output and exit codes

### `run_status`

Formats the inspected status as plain text or `pdd.status.v1` JSON and returns `{ exit_code, stdout, stderr }`.

**When piped into a short reader such as `head`, a broken pipe (`EPIPE`) closes cleanly with exit code `0`.**

Human output follows four clean views:

- Overview mode prints `Repo init: ready (<file>)` (appending `(run pdd init)` only for missing `AGENTS.md`, outdated blocks, or existing files with no PDD block printed as `<file> has no PDD block`, and separate manual repair notes without `run pdd init` for malformed markers, outside-repo symlinks, or unreadable files) or `Repo init: optional (run pdd init to add the 4-line PDD block)`, hides the `Verify paths` line when neither `verify.paths`, `verify.test`, nor config errors exist, and prints at most `20` discovery warnings followed by a `+M more` hint pointing to `--json` and `pdd lint`.
- Files mode (`--files`) prints `Prompts`, `Stories`, `Tests`, and non-empty `Orphans`. Without `--all`, any section with more than `20` entries groups alphabetically by parent folder with counts and suggests `--files --all` or `--json`.
- The overview prints each staleness warning with its prompt path and action. These warnings preserve exit code `0` on a successful status inspection.
- Changed mode (`--changed`) prints only the changed-code ownership map, drift reminders, any matched `Touched verify paths`, and any `verify config error` lines, omitting the full repository overview, discovery warnings, and overview staleness lines (while `--json` keeps the full `pdd.status.v1` payload).
- Slices mode (`--slices`) prints `No parallel slice plan found in product/plan.md (## Runs).` with exit `0` when `slices.present` is `false`. When `slices.valid` is `true` and `slices.present` is `true`, it prints the frozen Stage 0 paths, each `Wave <N>` with its runs (`run`, `part`, `stories`, `needs`, `owns`, and `verify_commands`), and the `Rollup:` commands, exiting `0` (noting when `Owns` is omitted). When `slices.valid` is `false`, text mode prints each slice finding (`product/plan.md:<line> [<code>] <message>`) to `stderr` with empty `stdout` and exit `1`, while `--json` prints the `pdd.status.v1` JSON payload (including `slices.valid: false`, `slices.waves: []`, and `slices.findings`) to `stdout` with empty `stderr` and exit `1`.

In graph mode (`pdd status --graph [--no-git] [--json]`), the CLI routes directly to [Architecture graph](arch-graph.prompt.md) offline without requiring Git, taking no targets and accepting only `--no-git` and `--json`. Combining `--graph` with targets or other status flags exits `2` (`pdd status --graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json.`), and passing `--no-git` without `--graph` exits `2` (`Use --no-git with pdd status --graph.`).

Exit codes: `0` on clean success, `1` when `--check` detects drift, `--slices` finds an invalid slice plan (`slices.valid: false`), or a structural error occurs, and `2` on `git_required` (writing `pdd status needs a Git repository.\nFix: run it inside your project, or run \`git init\`.` to `stderr`), `invalid_flags`, or an escaping path.

For example: a repository with `27` prompts under `prompts/cli/` and `prompts/ui/` groups them by folder count under `pdd status --files`, lists all `27` under `pdd status --files --all`, and exits `1` under `pdd status --check` if a changed code file drifted from its prompt.
