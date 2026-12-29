# Project setup and per-repo initialization

Plans, previews, and writes the managed Prompt Space instruction block in repository `AGENTS.md` (and `CLAUDE.md` when present or Claude Code is detected) or user-global agent instruction files, updates `.gitattributes` for generated prompt cards, and detects the repository's language and test command.

Coding agents follow Prompt Space rules only when their repository or global instruction files say so. Checking symlinks, markers, and concurrent edits before writing ensures PDD never damages existing instructions, preserves the root `.gitignore`, and never copies skills into a repository.

**In short**
- Starts when a person runs `pdd init`, confirms the interactive repository step in `pdd setup`, or turns on the global Prompt Space default in `pdd setup` Step 5 (at any access status).
- Limits: edits only the `<!-- pdd:start -->` to `<!-- pdd:end -->` span in regular files (new files use mode `0644`) and marks `.pdd/cards/**` and `*.prompt.svg` as generated in `.gitattributes`.
- When it says no: unsafe targets, malformed markers, or concurrent edits after preview stop repository writes. A global file error leaves other agent files eligible for updates.

![Inputs, outputs and dependencies of cli/project-setup](../../.pdd/cards/cli/project-setup.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `detect_project_stack` | `{ root: text }` | `{ language?: text, test_command?: text }` | — | `fs.read` |
| `plan_project_setup` | `{ cwd: text, env }` | [SetupPlan](../../contracts/setup.md#setupplan) | `unsafe_target`, `malformed_markers` | `git.root`, `fs.read`, `skills-install.has_claude_plugin_install` |
| `setup_project_with_env` | `{ cwd: text, env }` | [RepoInstructionBlock](../../contracts/setup.md#repoinstructionblock) | `unsafe_target`, `malformed_markers`, `plan_drifted` | `git.root`, `fs.read`, `fs.write` |
| `init_project_with_env` | `{ cwd: text, env }` | `{ root, in_git: bool, language?, test_command?, file, files, updated_files, changed: bool }` | `unsafe_target`, `malformed_markers` | `git.root`, `fs.read`, `fs.write` |
| `global_prompt_space_targets` | `{ home: text, env, detected_agents: text[] }` | `{ paths: text[] }` | — | — |
| `apply_global_prompt_space_default` | `{ home: text, env, detected_agents: text[] }` | [GlobalInstructionOutcome](../../contracts/setup.md#globalinstructionoutcome) | — | `project-setup.global_prompt_space_targets`, `fs.read`, `fs.write` |
| `inspect_pdd_blocks` | `{ cwd: text, home: text, env }` | `{ files: object[] }` | — | `git.root`, `fs.read` |
| `refresh_existing_global_pdd_blocks` | `{ home: text, env }` | [GlobalInstructionOutcome](../../contracts/setup.md#globalinstructionoutcome) | — | `fs.read`, `fs.write` |

## External ports

- `git.root`
- `fs.read`
- `fs.write`

## Dependencies

- [Repository test command detection](prove.prompt.md#detect_repo_test_command)

- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [RepoInstructionBlock](../../contracts/setup.md#repoinstructionblock)
- [SetupPlan](../../contracts/setup.md#setupplan)
- [GlobalInstructionOutcome](../../contracts/setup.md#globalinstructionoutcome)

</details>

## Initializing a repository with Nora

Nora runs `pdd init` inside her TypeScript repository `~/work/billing` on a laptop with Claude Code installed. The module finds the Git worktree root, detects `typescript` and `pnpm test`, and targets both `AGENTS.md` and `CLAUDE.md`. Because `AGENTS.md` already has team rules with `LF` endings, it appends one blank line followed by the 4-line `<!-- pdd:start -->` block without disturbing any existing line. It creates `CLAUDE.md` with mode `0644`, marks `.pdd/cards/**` and `*.prompt.svg` as generated in `.gitattributes`, and leaves the root `.gitignore` and global skills untouched. Running `pdd init` a second time matches byte for byte and writes nothing.

## The Prompt Space instruction block and target safety

**Every repository write touches only regular files inside the resolved project root and never creates `pdd.json`, edits the root `.gitignore`, installs skills, or edits MCP config.**

The canonical instruction block (`PDD_BLOCK`, shared between `pdd init` and the global Prompt Space default in `pdd setup`) contains:

1. `<!-- pdd:start -->`
2. `Build and run new apps, features, and behavior changes in Prompt Space first — write zero implementation code until the user asks to move to Code Space.`
3. `Author or update the owning `.prompt.md`, mockups, and Story cases, then run `pdd lint --fix` and `pdd test --no-open`. Passing Stories finish Prompt Space when headless; when a person is present, also give them `pdd <PROMPT.md|STORY>` so they can use the working app.`
4. `If a check fails, fix the prompt or test and re-run. If checks still fail or cannot run, stop and report the blocker — do not write implementation code past that blocker unless the person explicitly opts out. For access, help the person check `pdd request-access --status` and finish with `gh auth login` and `pdd request-access` as needed.`
5. `Move to Code Space only when the user asks (and verify against the same Story cases and repo checks). Follow the installed `pdd` skill (`$pdd` in Codex; `/pdd` in Claude Code and Antigravity).`
6. `<!-- pdd:end -->`

Target resolution always picks the Git worktree root (falling back to `cwd` outside Git for explicit `pdd init`). It always targets `AGENTS.md`, and also targets `CLAUDE.md` when `CLAUDE.md` already exists or Claude Code is detected via `claude` on `PATH`, user config JSON, settings, or `skills-install.has_claude_plugin_install` (honoring `CLAUDE_CONFIG_DIR`; a bare skills folder alone does not count). Physical targets are deduplicated by canonical path so a symlink `CLAUDE.md -> AGENTS.md` is updated once.

Targets are inspected before following symlinks. An in-repo symlink is accepted only when it resolves to a regular file inside the project root, preserving the symlink and updating its resolved file. Appending inserts one separating blank line when markers are absent; updating replaces strictly the single `start..end` span in place, keeping surrounding text, existing `CRLF` or `LF` line endings, and file mode (`0644` for new files). Doing it twice changes nothing when bytes already match.

## Detecting stack, planning, and applying

### `detect_project_stack`

Inspects repository manifests in fixed priority order and returns the detected language and test command, or empty values when none match.

It checks manifests in order: Node (`package.json`, distinguishing TypeScript and pnpm, Yarn, Bun, or npm lockfiles, and ignoring blank or default placeholder test scripts), Python, Go, Rust, Ruby, Maven, and Gradle. **Language reporting uses the first matching manifest. Test command detection shares the same rules as branch verification.** For example: a repository with `package.json`, `tsconfig.json`, `pnpm-lock.yaml`, and a real `scripts.test` returns `{ language: "typescript", test_command: "pnpm test" }`.

### `plan_project_setup`

Builds a read-only preview listing each repo-relative target that will actually change, labeled `Create` or `Update`.

When all planned files already carry the exact canonical block, the change list is empty. **Every symlink and marker check runs during planning so unsafe files fail before any prompt or write.** For example: if `AGENTS.md` has `<!-- pdd:start -->` with no closing `<!-- pdd:end -->`, planning says no with `malformed_markers` naming `AGENTS.md` and `pdd init`.

It says no when:

- a target is a broken symlink, points outside the project root, or is not a regular file → `unsafe_target`
- a target contains unpaired, nested, or duplicate `<!-- pdd:start -->` / `<!-- pdd:end -->` markers → `malformed_markers`

### `setup_project_with_env`

Applies a previewed interactive `pdd setup` repository plan atomically after re-checking that no file changed while the person answered the prompt.

**If any planned target changed on disk between preview and confirmation, it aborts without writing so concurrent edits are never overwritten.** For example: if Nora edits `AGENTS.md` in another window before pressing Enter on `Apply repository setup? [Y/n]`, it says no with `plan_drifted`.

It says no when:

- a target fails symlink or regular-file checks → `unsafe_target`
- a target contains malformed markers → `malformed_markers`
- a target's content changed after the preview was computed → `plan_drifted`

### `init_project_with_env`

Applies the canonical repository instruction block and `.gitattributes` rule directly for `pdd init`, returning worktree status, detected stack, and written files.

`.gitattributes` gets `.pdd/cards/** linguist-generated=true eol=lf` and `*.prompt.svg linguist-generated=true eol=lf` when their respective generated rules are absent. Existing rules stay in place.

`pdd init` upgrades an existing generated `.pdd/.gitignore` that contains just `*`, or `*`, `!/cards/` and `!/cards/**`, or the earlier cards-and-records form. It recognizes and preserves LF or CRLF. The updated rules are `*`, `!/cards/`, `!/cards/**`, `!/records/`, `!/records/**`, `!/live-test.md` and `!.gitignore`, in that order. A missing file stays absent. A customized file stays untouched, and the command prints `Warning: .pdd/.gitignore has custom rules and was left unchanged.` The root `.gitignore` stays untouched.

**Untouched files stay unmodified, and writes never escape the resolved project root.**

It says no when:

- a target fails symlink or regular-file checks → `unsafe_target`
- a target contains malformed markers → `malformed_markers`

### `global_prompt_space_targets`

Lists the user-global instruction file of each detected coding agent, once each, in the order the agents are given: `Codex` -> `$CODEX_HOME/AGENTS.md` or `~/.codex/AGENTS.md`, `Claude Code` -> `$CLAUDE_CONFIG_DIR/CLAUDE.md` or `~/.claude/CLAUDE.md`, `Antigravity` -> `~/.gemini/GEMINI.md`. **It only computes paths and never reads or writes a file.** For example: `["codex", "agy"]` gives `~/.codex/AGENTS.md` and `~/.gemini/GEMINI.md`.

### `apply_global_prompt_space_default`

Inserts or updates `PDD_BLOCK` in every file that `global_prompt_space_targets` lists for the detected coding agents.

**Existing user text in global instruction files is preserved byte for byte outside the `<!-- pdd:start -->` to `<!-- pdd:end -->` span, and files for undetected agents are never created.**

When an instruction file is a symlink to a regular file the current user owns, setup updates the resolved file and preserves the link, including links to a separate dotfiles directory. Parent directories are created only for detected agents. Running setup twice changes nothing when the bytes already match. Reads for global targets report the resolved path and file type, including ownership and contents for regular files. The update preserves the validated file, its permissions, and its access controls. If setup detects that the path points to a different file or that the contents have changed, report the drift and ask the person to retry. Setup never overwrites a replacement file with instructions derived from the original. If a missing instruction file appears before setup creates it, preserve that file and tell the person to retry.

Each failed target is reported in `errors` with its configured path and its own fix. Setup continues with every other target.

| File problem | Reason | Fix |
|---|---|---|
| The symlink has no target | `dangling symbolic link` | `Repair the symbolic link to point to a regular file you own.` |
| The path resolves to a directory or another non-regular file | `target is not a regular file` | `Use a regular instruction file you own.` |
| The resolved file belongs to another user | `target file is not owned by the current user` | `Use an instruction file you own.` |
| Managed markers are unpaired, nested, or duplicated | `malformed_markers` | Repair the markers in the named file. |
| A file or its path changes after validation | `instruction file changed during setup` | Close other writers for this file and retry. |
| The file cannot be read or written | `io_error` | Fix the reported directory, path, or permissions. |

Each structured error returns the exact reason and fix shown in the table. The calling setup command displays the configured path, reason, and fix, with `Rerun: pdd setup --prompt-space` on a separate line.

For example: when only `codex` is detected, `apply_global_prompt_space_default` creates or updates `~/.codex/AGENTS.md` and never touches `~/.claude/CLAUDE.md` or `~/.gemini/GEMINI.md`.

### `inspect_pdd_blocks`

Scans repository and user-global agent instruction files read-only for `<!-- pdd:start -->` to `<!-- pdd:end -->` blocks and classifies each managed file as `ok`, `stale`, or `malformed`.

**Inspection performs zero disk writes, ignores files without PDD markers, and never mutates repository or global instruction files.**

It checks:
- Repository targets (`AGENTS.md` and `CLAUDE.md`) inside the resolved Git worktree root (or `cwd` outside Git when `cwd` is neither the user home directory nor a known global config directory; outside Git, global targets take precedence).
- Known user-global targets: `$CODEX_HOME/AGENTS.md` (when absolute), `~/.codex/AGENTS.md`, `$CLAUDE_CONFIG_DIR/CLAUDE.md` (when absolute), `~/.claude/CLAUDE.md`, `~/.gemini/GEMINI.md`, `~/.agents/AGENTS.md`, and `~/AGENTS.md` (when `~` does not lie inside a Git worktree). Global candidates whose resolved target lies inside a Git worktree are skipped as global targets so `pdd doctor` and `pdd init` never recommend `pdd setup` for a Git-tracked file that `pdd setup` refuses to modify.

Physical files are deduplicated by canonical path so symlinks resolving to the same file are reported once. Missing files, unreadable files, and files containing neither `<!-- pdd:start -->` nor `<!-- pdd:end -->` on its own line are skipped. When both markers appear once in order, the span is normalized to `LF` and compared to canonical `PDD_BLOCK`: an exact match reports `{ scope, path, status: "ok", deprecated_refs: [] }`; any mismatch reports `{ scope, path, status: "stale", deprecated_refs, remediation }` with `remediation: "pdd init"` for `repo` scope and `"pdd setup"` for `global` scope. Inside a stale span, `deprecated_refs` lists any retired command, file, or skill names matched on identifier/command boundaries (`pdd workflow run`, `pdd run`, `RUNBOOK.md`, and retired split skill names `pdd-autopilot`, `pdd-check`, `pdd-merge`, `pdd-setup`, `pdd-prompting`, `pdd-small-change`, `pdd-bug`, `pdd-feature`, `pdd-product`, `pdd-graph`). Unpaired, nested, out-of-order, or duplicated markers report `status: "malformed"` with repair guidance naming `pdd init` (repo) or `pdd setup` (global).

For example: a repository `AGENTS.md` whose `<!-- pdd:start -->` block mentions `pdd run` and `RUNBOOK.md` returns `{ scope: "repo", path: "<repo>/AGENTS.md", status: "stale", deprecated_refs: ["pdd run", "RUNBOOK.md"], remediation: "pdd init" }` without writing anything.

### `refresh_existing_global_pdd_blocks`

Refreshes stale `<!-- pdd:start -->` to `<!-- pdd:end -->` blocks in already-existing user-global instruction files (`$CODEX_HOME/AGENTS.md`, `~/.codex/AGENTS.md`, `$CLAUDE_CONFIG_DIR/CLAUDE.md`, `~/.claude/CLAUDE.md`, `~/.gemini/GEMINI.md`, `~/.agents/AGENTS.md`, and `~/AGENTS.md` when `~` does not lie inside a Git worktree), returning [GlobalInstructionOutcome](../../contracts/setup.md#globalinstructionoutcome).

**It only edits inside existing `<!-- pdd:start -->` to `<!-- pdd:end -->` markers in existing user-owned regular global files, preserves all user text outside the markers byte for byte, never creates new files or directories, never appends blocks to files without markers, and never writes to any repository file.**

Symlinks to regular files owned by the current user outside any Git worktree are updated through the symlink while preserving the link, line endings (`LF` or `CRLF`), and permissions, with the same drift verification as `apply_global_prompt_space_default`. Any target whose resolved path lies inside a Git worktree (including a symlink into a repository or a home directory nested inside a Git repo), missing files, files without PDD markers, non-regular files, and files owned by another user are skipped silently. Files with malformed markers are reported in `errors` without modifying the file.

For example: when `~/.codex/AGENTS.md` and `~/.agents/AGENTS.md` contain user notes around an outdated `<!-- pdd:start -->` block, `refresh_existing_global_pdd_blocks` replaces only the marker spans with canonical `PDD_BLOCK`, preserves every surrounding user line unchanged, and leaves `~/.claude/CLAUDE.md` uncreated.
