# Host setup, health check, and clean uninstall

Guides first-time machine setup through a 6-step interactive wizard, runs a fast read-only health check across the local `pdd` install, shell `PATH`, skills, agent MCP configs, and GitHub sign-in, and cleanly previews or removes PDD-managed files on uninstall.

A passive checklist leaves new users stuck without Node 22, GitHub sign-in, Prompt Interpreter access, or a coding agent, while a health check that writes files makes a broken machine worse. Guiding missing installs interactively, touching only detected agents, keeping `pdd doctor` strictly read-only, and removing only PDD-managed files on uninstall keeps every machine clean and predictable.

**In short**
- Starts when a person runs `pdd setup` to configure their machine, `pdd doctor` to inspect host health, or `pdd uninstall` to preview or remove PDD-managed files.
- Limits: `pdd setup` runs 6 guided steps and never touches uninstalled agents; every `pdd doctor` probe finishes within 1,500 ms and writes zero files.
- When it fails: `pdd setup` reports exact remaining blockers instead of claiming ready and exits `1` on config or I/O errors; `pdd doctor` exits `1` for actionable issues and `0` for advisories only; `pdd uninstall` returns `io_error` if cleanup cannot write or delete a managed path.

![Inputs, outputs and dependencies of cli/doctor](doctor.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_setup` | `{ cwd, env, package_root?, current_bin?, yes: bool, update: bool, interactive: bool, skills_dir? }` | `{ exit_code: int }` | `io_error` | `skills-install.setup_skills`, `agent-mcp-setup.setup_agent_mcp`, `project-setup.apply_global_prompt_space_default`, `process.spawn`, `fs.read`, `fs.write` |
| `collect_doctor_report` | `{ cwd, env, package_root?, home?, probe_timeout_ms? }` | [DoctorReport](../../contracts/setup.md#doctorreport) | — | `install-kind.classify_install_kind`, `path-diagnostic.diagnose_host_installs`, `skills-install.find_skills`, `agent-mcp-setup.plan_agent_mcp`, `fs.read`, `process.spawn` |
| `format_doctor_report` | `{ report, home? }` | `{ text: text }` | — | — |
| `run_doctor` | `{ cwd, env, package_root?, home?, json: bool }` | `{ exit_code: int, report, output: text }` | — | `collect_doctor_report`, `format_doctor_report` |
| `run_uninstall` | `{ env, dry_run: bool, yes: bool }` | [UninstallPlan](../../contracts/setup.md#uninstallplan) | `io_error` | `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`
- `process.spawn`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [PATH, multi-manager, and cross-shell install diagnostics](path-diagnostic.prompt.md)
- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [Register PDD MCP tools with coding agents](agent-mcp-setup.prompt.md)
- [Project setup and per-repo initialization](project-setup.prompt.md)
- [DoctorReport](../../contracts/setup.md#doctorreport)
- [UninstallPlan](../../contracts/setup.md#uninstallplan)
- [PrerequisiteProbe](../../contracts/setup.md#prerequisiteprobe)
- [PathDiagnostic](../../contracts/cli.md#pathdiagnostic)
- [SkillRoot](../../contracts/setup.md#skillroot)
- [McpRegistration](../../contracts/setup.md#mcpregistration)

</details>

## One machine check from start to end

Sam runs `pdd doctor` after updating `pdd` on her laptop. All six probes finish in under a second without writing a single byte to `$HOME`, `$PDD_STATE_DIR`, or her project folder. Five checks pass cleanly, while the skills check spots an outdated `/pdd` copy in `~/.codex/skills`. `pdd doctor` prints a plain report with `~`-shortened paths, lists `fix: pdd setup`, and exits `1`.

## Six read-only diagnostic checks

Every `pdd doctor` run is strictly read-only: it never creates, writes, changes permissions on, renames, or deletes any file in `$HOME`, `$PDD_STATE_DIR`, or `cwd`. **Each probe is capped at `1500` ms, never crashes on missing shells, missing `$HOME`, empty files, bad JSON or TOML, or symlinks, and never spawns `gh` unless `GH_TOKEN`, `GITHUB_TOKEN`, or a `hosts.yml` file already exists.**

Always set `GH_NO_UPDATE_NOTIFIER=1` when probing `gh` so `gh` creates no state directories on disk.

The six checks in `pdd.doctor.v1` are:

1. `runtime`: running `pdd` version, install kind, canonical binary path, `runtime_engine: "rust"`, and informational Node version (`ok` when readable, else `error`).
2. `version_pin`: compares the running `pdd` version against optional top-level `cli_version` and `min_cli_version` in the nearest regular `pdd.json` file, reporting `cli-version-drift` or `invalid-cli-version-constraint` as an actionable `warn`.
3. `installs`: calls `diagnose_host_installs` with `check_login_shells: true`; `ok` when no conflict exists, else actionable `warn` with per-conflict cleanup commands.
4. `skills`: inspects global skill roots read-only through `find_skills` (respecting Claude plugins), flagging missing primary, stale, or retired skills with exact fixes (`pdd setup` for marked copies, `npx skills add` for unmarked stale copies, manual removal for unmarked retired folders).
5. `mcp`: classifies each detected agent (`Codex`, `Claude Code`, `Gemini`, `Antigravity`) as `ok`, `symlink` (advisory only), `missing`, `stale`, `empty` (0-byte, whitespace, or BOM JSON pointing to `pdd setup --yes`), or `malformed`, `unreadable`, or `non-regular`.
6. `gh`: checks `GH_TOKEN`, `GITHUB_TOKEN`, or bounded `gh auth token`. Missing or signed-out `gh` is strictly `advisory` because offline PDD works without `gh`.

For example: Sam has no `gh` sign-in and a symlinked Codex MCP file, with all other checks healthy. Both findings are advisories, so `summary.issues` is `0`, `ok` is `true`, and `pdd doctor` exits `0`.

## Running setup, checks, formatting, and uninstalling

### `run_setup`

Guides a person through 6 ordered setup steps on their machine, installing missing tools when confirmed, verifying required Prompt Interpreter access, detecting or installing coding agents before skills and MCP, connecting PDD Cloud accounts for installed providers, configuring skills, MCP, runtime client, and opt-in global Prompt Space defaults, and showing a clean finish screen.

**Interactive guided prompts run only on a real terminal outside CI when neither `--yes` nor `--update` is set, and setup never creates `~/.claude/skills`, `~/.claude.json`, or global agent files for coding agents that are not installed.**

The 6 steps run in strict order during a normal `pdd setup` run (`--update` skips wizard chrome and silently refreshes managed skills and already-registered stale MCP entries):

1. `Step 1/6 — Prerequisites`: probes `git`, `Node.js >= 22.16.0`, and `gh` (`gh` is required for Prompt Interpreter access, never labeled as only for live previews). In interactive mode, offers `[Y/n]` guided installation for each missing tool using the right OS installer (Linux omits `sudo` when root, sets `DEBIAN_FRONTEND=noninteractive` for `apt-get`, uses NodeSource `setup_22.x` for Node 22 on Debian/Ubuntu, and adds the official GitHub CLI apt repo on Debian/Ubuntu when `gh` is absent from apt; macOS uses `brew install git`, `brew install node@22`, and `brew install gh`), then re-probes immediately so later steps see the new tool.
2. `Step 2/6 — Prompt Interpreter access`: if `gh` is installed and signed out, offers `Sign in with gh auth login now? [Y/n]` and runs `gh auth login` interactively. When signed in, checks live PDD Cloud / Prompt Interpreter access; if not yet active, offers `Request Prompt Interpreter access now (or enter an invite code)? [Y/n]` and walks through access submission or invite redemption inside setup. Records whether Prompt Interpreter access is active.
3. `Step 3/6 — Coding agents`: runs before skills and MCP. Detects installed coding agent CLIs (`claude`, `codex`, `agy`, `gemini`). When at least one is found, prints `✓ Found <agents>.` and in interactive mode asks `Install another coding agent? [y/N]` with a numbered picker of uninstalled agents. When none are found, interactively asks `No coding agent CLI found. Install one now? [Y/n]` with a numbered picker (`1) Codex`, `2) Claude Code`, `3) Antigravity`, `4) Skip`), runs the chosen installer (`npm i -g @openai/codex`, `npm i -g @anthropic-ai/claude-code`, or prints the Antigravity download URL), and refreshes the detected agents list.
4. `Step 4/6 — PDD Cloud accounts`: if Prompt Interpreter access is not active yet, prints one quiet line (`PDD Cloud accounts: available once Prompt Interpreter access is active`) and skips. When active, iterates strictly over installed providers in `["codex", "claude", "agy"]`: if accounts are already connected, prints `✓ <Provider>: N account(s) connected (auto-rotate: on)` and asks `Add another <Provider> account? [y/N]`; if none are connected, offers `1) Add my <Provider> account now` (`pdd accounts add --provider <p>`), `2) Accept a team share code` (`pdd accounts accept <CODE>`), or `3) Skip for now`, ensuring auto-rotation stays on for that provider. Never prompts for uninstalled providers.
5. `Step 5/6 — Skills, MCP & Prompt Space default`: installs `/pdd` and `/autopilot` to `~/.agents/skills` (plus `~/.claude/skills` only when Claude Code is detected or already owns skills), registers `pdd mcp` only for detected agents (`--yes` applies only to MCP registration, preserving preview and `[y/N/d]` consent), and pre-stages `@promptdriven/runtime-client` when Node >= 22.16.0 is available. In interactive mode when at least one coding agent is detected, asks `Start in Prompt Space by default in <Agent(s)>? [Y/n]` and, if confirmed, inserts or updates the managed `<!-- pdd:start -->...<!-- pdd:end -->` block into the global instruction file strictly for detected agents (`~/.codex/AGENTS.md`, `~/.claude/CLAUDE.md`, `~/.gemini/GEMINI.md`) while preserving existing user content.
6. `Step 6/6 — Ready`: never dumps a list of CLI subcommands (`pdd draw`, `pdd lint`, `pdd test`, `pdd run`). If any prerequisite, Prompt Interpreter access, coding agent, MCP registration, or runtime-client staging is still missing, prints `Setup incomplete — still needed: <list>` and `Run pdd setup again (or pdd doctor to check)` without saying `Done!`. When everything is ready, prints a short agent-tailored ready message pointing to their coding agent (`codex`, `claude`, `agy`, or `pdd codex` / `pdd claude` / `pdd agy` with PDD Cloud accounts), `pdd init` for sharing rules inside a repo, and `pdd help` for CLI commands.

Non-interactive runs, CI (`CI` set), `--update`, and EOF on stdin never hang waiting for answers.

It says no when:

- reading or writing a skill root, MCP config, or global instruction file fails → `io_error`

For example: Alex runs `pdd setup` on a clean Linux container with only `codex` installed and no Claude Code. Setup installs skills only to `~/.agents/skills`, offers MCP only for `~/.codex/config.toml`, writes `~/.codex/AGENTS.md` when confirmed, creates neither `~/.claude/skills` nor `~/.claude.json`, and prints the short ready screen for Codex without dumping `pdd draw` or `pdd lint`.

### `collect_doctor_report`

Runs all six read-only host checks and returns a structured `pdd.doctor.v1` [DoctorReport](../../contracts/setup.md#doctorreport). **The report sets `ok: true` and `exit_code: 0` whenever `summary.issues` is `0`, even if advisories exist.**

Populates `ok`, `exit_code`, `summary: { issues, advisories }`, `checks`, `findings`, and deduplicated `remediations`.

### `format_doctor_report`

Turns a [DoctorReport](../../contracts/setup.md#doctorreport) into clean plain terminal text. **Output contains zero ANSI escape sequences, shortens home directory prefixes to `~`, sanitizes untrusted file text, and deduplicates `fix:` lines.**

For example: two skill roots both suggest `pdd setup`. `format_doctor_report` prints `fix: pdd setup` once instead of repeating it.

### `run_doctor`

Collects the diagnostic report, renders plain text or `pdd.doctor.v1` JSON to `stdout`, and returns `{ exit_code, report, output }`. **Both exit `0` (healthy) and exit `1` (actionable issues) write the complete report to `stdout`, while invalid arguments exit `2`.**

### `run_uninstall`

Previews and cleans up PDD-managed skill folders, PDD MCP server entries, managed runtime-client cache, local PDD state directories, and legacy shell auto-switch blocks. **Unrelated user skills, other MCP servers, developer Git checkouts, personal `~/.claude` or `~/.codex` data, and repository files are never touched.**

When `dry_run` is `true`, it returns the full [UninstallPlan](../../contracts/setup.md#uninstallplan) without modifying or deleting anything.

It says no when:

- reading or deleting a managed path fails with a filesystem error → `io_error`

For example: Sam runs `pdd uninstall --dry-run`. She sees the exact PDD skill folders and MCP blocks slated for removal, her own custom skill in `~/.codex/skills/my-helper` is listed as skipped, and zero files change on disk.
