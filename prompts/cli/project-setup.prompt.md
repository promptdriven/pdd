# Project setup and per-repo initialization

Plans, previews, and writes the managed Prompt Space instruction block in repository `AGENTS.md` (and `CLAUDE.md` when present or Claude Code is detected) or user-global agent instruction files, updates `.gitattributes` for generated prompt cards, and detects the repository's language and test command.

Coding agents follow Prompt Space rules only when their repository or global instruction files say so. Checking symlinks, markers, and concurrent edits before writing ensures PDD never damages existing instructions, never touches `.gitignore`, and never copies skills into a repository.

**In short**
- Starts when a person runs `pdd init`, confirms the interactive repository step in `pdd setup`, or opts into the global Prompt Space default in `pdd setup` Step 5.
- Limits: edits only the `<!-- pdd:start -->` to `<!-- pdd:end -->` span in regular files (new files use mode `0644`) and appends `*.prompt.svg linguist-generated=true` to `.gitattributes` when absent.
- When it says no: escaping symlinks, non-regular targets, malformed markers, or concurrent edits after preview abort before writing any file.

![Inputs, outputs and dependencies of cli/project-setup](project-setup.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `detect_project_stack` | `{ root: text }` | `{ language?: text, test_command?: text }` | — | `fs.read` |
| `plan_project_setup` | `{ cwd: text, env }` | [SetupPlan](../../contracts/setup.md#setupplan) | `unsafe_target`, `malformed_markers` | `git.root`, `fs.read`, `skills-install.has_claude_plugin_install` |
| `setup_project_with_env` | `{ cwd: text, env }` | [RepoInstructionBlock](../../contracts/setup.md#repoinstructionblock) | `unsafe_target`, `malformed_markers`, `plan_drifted` | `git.root`, `fs.read`, `fs.write` |
| `init_project_with_env` | `{ cwd: text, env }` | `{ root, in_git: bool, language?, test_command?, file, files, updated_files, changed: bool }` | `unsafe_target`, `malformed_markers` | `git.root`, `fs.read`, `fs.write` |
| `apply_global_prompt_space_default` | `{ home: text, env, detected_agents: text[] }` | `{ updated_files: text[], unchanged_files: text[] }` | `unsafe_target`, `malformed_markers` | `fs.read`, `fs.write` |

## External ports

- `git.root`
- `fs.read`
- `fs.write`

## Dependencies

- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [RepoInstructionBlock](../../contracts/setup.md#repoinstructionblock)
- [SetupPlan](../../contracts/setup.md#setupplan)

</details>

## Initializing a repository with Nora

Nora runs `pdd init` inside her TypeScript repository `~/work/billing` on a laptop with Claude Code installed. The module finds the Git worktree root, detects `typescript` and `pnpm test`, and targets both `AGENTS.md` and `CLAUDE.md`. Because `AGENTS.md` already has team rules with `LF` endings, it appends one blank line followed by the 4-line `<!-- pdd:start -->` block without disturbing any existing line. It creates `CLAUDE.md` with mode `0644`, appends `*.prompt.svg linguist-generated=true` to `.gitattributes`, and leaves `.gitignore` and global skills untouched. Running `pdd init` a second time matches byte for byte and writes nothing.

## The Prompt Space instruction block and target safety

**Every repository write touches only regular files inside the resolved project root and never creates `pdd.json`, edits `.gitignore`, installs skills, or edits MCP config.**

The canonical instruction block (`PDD_BLOCK`, shared between `pdd init` and the global Prompt Space default in `pdd setup`) contains:

1. `<!-- pdd:start -->`
2. `Build and run new apps, features, and behavior changes in Prompt Space first — write zero implementation code until the user asks to move to Code Space.`
3. `Author or update the owning `.prompt.md`, diagrams (`pdd draw`), and Story cases, then prove and run them live on the Prompt Interpreter (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`) so the user can use and iterate on the working app directly in Prompt Space.`
4. `If Prompt Interpreter checks fail or are unavailable, stop and report the blocker — never skip to writing code unless the user explicitly opts out.`
5. `Move to Code Space only when the user asks (and verify against the same Story cases and repo checks). Follow the installed `pdd` skill (`$pdd` in Codex; `/pdd` in Claude Code, Gemini, and Antigravity).`
6. `<!-- pdd:end -->`

Target resolution always picks the Git worktree root (falling back to `cwd` outside Git for explicit `pdd init`). It always targets `AGENTS.md`, and also targets `CLAUDE.md` when `CLAUDE.md` already exists or Claude Code is detected via `claude` on `PATH`, user config JSON, settings, or `skills-install.has_claude_plugin_install` (honoring `CLAUDE_CONFIG_DIR`; a bare skills folder alone does not count). Physical targets are deduplicated by canonical path so a symlink `CLAUDE.md -> AGENTS.md` is updated once.

Targets are inspected before following symlinks. An in-repo symlink is accepted only when it resolves to a regular file inside the project root, preserving the symlink and updating its resolved file. Appending inserts one separating blank line when markers are absent; updating replaces strictly the single `start..end` span in place, keeping surrounding text, existing `CRLF` or `LF` line endings, and file mode (`0644` for new files). Doing it twice changes nothing when bytes already match.

## Detecting stack, planning, and applying

### `detect_project_stack`

Inspects repository manifests in fixed priority order and returns the detected language and test command, or empty values when none match.

It checks manifests in order: Node (`package.json`, distinguishing TypeScript and pnpm, Yarn, Bun, or npm lockfiles, and ignoring blank or default placeholder test scripts), Python, Go, Rust, Ruby, Maven, and Gradle. **The first matching ecosystem wins, and placeholder Node test scripts are ignored.** For example: a repository with `package.json`, `tsconfig.json`, `pnpm-lock.yaml`, and a real `scripts.test` returns `{ language: "typescript", test_command: "pnpm test" }`.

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

### `apply_global_prompt_space_default`

Inserts or updates `PDD_BLOCK` in the user-global instruction files strictly for detected coding agents (`Codex` -> `$CODEX_HOME/AGENTS.md` or `~/.codex/AGENTS.md`, `Claude Code` -> `$CLAUDE_CONFIG_DIR/CLAUDE.md` or `~/.claude/CLAUDE.md`, `Gemini` or `Antigravity` -> `~/.gemini/GEMINI.md`).

**Existing user text in global instruction files is preserved byte for byte outside the `<!-- pdd:start -->` to `<!-- pdd:end -->` span, and files for undetected agents are never created.**

Parent directories are created only for detected agents, symlinks and non-regular files are refused before writing, and running it twice changes nothing when bytes already match.

It says no when:

- a global target path or its parent is a symlink or not a regular file → `unsafe_target`
- a global target contains unpaired, nested, or duplicate `<!-- pdd:start -->` / `<!-- pdd:end -->` markers → `malformed_markers`

For example: when only `codex` is detected, `apply_global_prompt_space_default` creates or updates `~/.codex/AGENTS.md` and never touches `~/.claude/CLAUDE.md` or `~/.gemini/GEMINI.md`.
- a target's content changed after the preview was computed → `plan_drifted`

### `init_project_with_env`

Applies the canonical repository instruction block and `.gitattributes` rule directly for `pdd init`, returning worktree status, detected stack, and written files.

**Untouched files stay unmodified, and writes never escape the resolved project root.**

It says no when:

- a target fails symlink or regular-file checks → `unsafe_target`
- a target contains malformed markers → `malformed_markers`

### `apply_global_prompt_space_default`

Inserts or updates `PDD_BLOCK` in the user-global instruction files strictly for detected coding agents (`Codex` -> `$CODEX_HOME/AGENTS.md` or `~/.codex/AGENTS.md`, `Claude Code` -> `$CLAUDE_CONFIG_DIR/CLAUDE.md` or `~/.claude/CLAUDE.md`, `Gemini` or `Antigravity` -> `~/.gemini/GEMINI.md`).

**Existing user text in global instruction files is preserved byte for byte outside the `<!-- pdd:start -->` to `<!-- pdd:end -->` span, and files for undetected agents are never created.**

Parent directories are created only for detected agents, symlinks and non-regular files are refused before writing, and running it twice changes nothing when bytes already match.

It says no when:

- a global target path or its parent is a symlink or not a regular file → `unsafe_target`
- a global target contains unpaired, nested, or duplicate `<!-- pdd:start -->` / `<!-- pdd:end -->` markers → `malformed_markers`

For example: when only `codex` is detected, `apply_global_prompt_space_default` creates or updates `~/.codex/AGENTS.md` and never touches `~/.claude/CLAUDE.md` or `~/.gemini/GEMINI.md`.
