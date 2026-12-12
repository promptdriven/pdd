# Host setup, health check, and clean uninstall

Takes a person, or an AI agent acting for them, from a blank machine to a working coding agent in 6 guided steps, runs a fast read-only health check across the local `pdd` install, shell `PATH`, skills, agent MCP configs, and GitHub sign-in, and cleanly previews or removes PDD-managed files on uninstall.

A passive checklist leaves new users stuck without Node 22, GitHub sign-in, Prompt Interpreter access, or a coding agent, and a setup that ends without saying what is left sends them in circles. Installing what needs no person, listing the exact commands for what does, keeping `pdd doctor` strictly read-only, and removing only PDD-managed files on uninstall keeps every machine clean and predictable.

**In short**
- Starts when a person or an agent runs `pdd setup` to configure the machine, `pdd doctor` to inspect host health, or `pdd uninstall` to preview or remove PDD-managed files.
- Limits: `pdd setup` runs 6 steps, `--yes` answers every machine setup question with or without a terminal, and setup never touches uninstalled agents; every `pdd doctor` probe finishes within 1,500 ms and writes zero files.
- When it fails: `pdd setup` ends with a `Next` block of exact commands and the line `Setup incomplete: N steps left.`, and exits `1` only on config or I/O errors; `pdd doctor` lists the same steps, exits `1` for actionable issues and `0` for advisories only; `pdd uninstall` returns `io_error` if cleanup cannot write or delete a managed path.

![Inputs, outputs and dependencies of cli/doctor](doctor.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_setup` | `{ cwd, env, package_root?, current_bin?, yes: bool, update: bool, interactive: bool, skills_dir?, agents: text[], prompt_space: bool }` | `{ exit_code: int, stdout: text }` | `io_error` | `skills-install.setup_skills`, `agent-mcp-setup.setup_agent_mcp`, `project-setup.apply_global_prompt_space_default`, `project-setup.global_prompt_space_targets`, `process.spawn`, `fs.read`, `fs.write` |
| `collect_doctor_report` | `{ cwd, env, package_root?, home?, probe_timeout_ms? }` | [DoctorReport](../../contracts/setup.md#doctorreport) | — | `install-kind.classify_install_kind`, `path-diagnostic.diagnose_host_installs`, `skills-install.find_skills`, `agent-mcp-setup.plan_agent_mcp`, `project-setup.global_prompt_space_targets`, `fs.read`, `process.spawn` |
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

## One machine from blank to ready

Sam asks Codex to set up PDD on her new Ubuntu laptop, where she is not root. Codex runs `pdd setup --yes --agent claude` without a terminal. Setup installs git, Node 22, and `gh` through `sudo -n`, installs Claude Code with `sudo npm i -g @anthropic-ai/claude-code` because npm's global folder is `/usr`, installs the skills, and registers MCP. It cannot sign Sam in, so it ends with `1. Sign in to GitHub: gh auth login`, `2. Request Prompt Interpreter access: pdd request-access`, `3. Start agents in Prompt Space (after access is approved): pdd setup --prompt-space`, and the last line `Setup incomplete: 3 steps left.` Codex runs `gh auth login` and shows Sam the one-time code. Before she signs in, `pdd doctor` writes nothing, lists the same three steps, and exits `0`.

## Six read-only diagnostic checks

Every `pdd doctor` run is strictly read-only: it never creates, writes, changes permissions on, renames, or deletes any file in `$HOME`, `$PDD_STATE_DIR`, or `cwd`. **Each probe is capped at `1500` ms, never crashes on missing shells, missing `$HOME`, empty files, bad JSON or TOML, or symlinks, and never spawns `gh` unless `GH_TOKEN`, `GITHUB_TOKEN`, or a `hosts.yml` file already exists.**

Always set `GH_NO_UPDATE_NOTIFIER=1` when probing `gh` so `gh` creates no state directories on disk.

The six checks in `pdd.doctor.v1` are:

1. `runtime`: running `pdd` version, install kind, canonical binary path, `runtime_engine: "rust"`, and informational Node version (`ok` when readable, else `error`).
2. `version_pin`: compares the running `pdd` version against optional top-level `cli_version` and `min_cli_version` in the nearest regular `pdd.json` file, reporting `cli-version-drift` or `invalid-cli-version-constraint` as an actionable `warn`.
3. `installs`: calls `diagnose_host_installs` with `check_login_shells: true`; `ok` when no conflict exists, else actionable `warn` with per-conflict cleanup commands.
4. `skills`: inspects global skill roots read-only through `find_skills` (respecting Claude plugins), flagging missing primary, stale, or retired skills with exact fixes (`pdd setup` for marked copies, `npx skills add` for unmarked stale copies, manual removal for unmarked retired folders).
5. `mcp`: classifies each detected agent (`Codex`, `Claude Code`, `Gemini`, `Antigravity`) as `ok`, `symlink` (advisory only), `missing`, `stale`, `empty` (0-byte, whitespace, or BOM JSON pointing to `pdd setup --yes`), or `malformed`, `unreadable`, or `non-regular`.
6. `gh`: checks `GH_TOKEN`, `GITHUB_TOKEN`, or bounded `gh auth token`. Missing or signed-out `gh` is strictly `advisory` because offline PDD works without `gh`, and its message says it is needed for Prompt Interpreter access.

For example: Sam runs `pdd doctor` after updating `pdd`. Five checks pass, the skills check spots an outdated `/pdd` copy in `~/.codex/skills`, and `pdd doctor` prints a plain report with `~`-shortened paths, lists `fix: pdd setup`, and exits `1`. When the only findings are a missing `gh` sign-in and a symlinked Codex MCP file, both are advisories, so `summary.issues` is `0`, `ok` is `true`, and `pdd doctor` exits `0`.

## Running setup, checks, formatting, and uninstalling

### `run_setup`

A person, or an AI agent acting for them, runs `pdd setup` and gets every step that needs no person done, then a short list of what is left.

**Setup does every step that needs no person and never fakes one that does: it never signs in to GitHub, requests Prompt Interpreter access, or logs in to an agent account for anyone.**

How setup asks depends on how it runs:

- On a terminal outside CI without `--yes`, setup asks before each install, offers `gh auth login` and an access request, and asks before the Prompt Space default.
- `--yes` answers yes to every machine setup question, with or without a terminal and also in CI. It installs missing prerequisites and the agents named with `--agent`, registers MCP, and turns on the Prompt Space default once access is active. The repository offer stays its own question, so `--yes` never edits repository files.
- Without a terminal and without `--yes`, setup installs nothing, skips MCP writes, and lists the commands instead.
- `--agent` takes `codex`, `claude`, or `agy`, comma-separated or repeated (`--agent codex,claude`), and installs those agents when missing, in any mode. An unknown name exits `2` before any step runs.
- `--prompt-space` writes the Prompt Space default for detected agents without asking, even before access is active.
- `PDD_SETUP_NO_INSTALL=1` turns off every package install, and the install commands appear in the `Next` block instead.
- `--update` skips the wizard and only refreshes managed skills and already-registered stale MCP entries.
- CI, EOF, and a closed stdin never leave a run waiting for an answer.

Each install prints one status line and hides the package manager output. It prints `• Installing <tool>: <command>` with the plain command, sends all output to a log file, and prints `✓ <tool> installed` after it probes the tool again. On failure it prints `⚠ Could not install <tool> (log: <path>).` and `Run: <command>` with the exact copy-paste command. The commands follow these rules:

- Root runs package managers directly. A non-root user runs them through `sudo`. On a terminal, setup first runs `sudo -v` once so the person can type a password. Without a terminal it uses `sudo -n`, which never waits for a password. Without `sudo`, it installs nothing that needs root and prints the command to run as root.
- On Debian and Ubuntu, setup runs `apt-get update` before every install, uses NodeSource `setup_22.x` for Node 22, and adds the GitHub CLI apt repository when the distribution has no `gh` package. macOS uses Homebrew (`brew install git`, `brew install node`, `brew install gh`), and Windows uses winget.
- Agents install with `npm i -g @openai/codex` and `npm i -g @anthropic-ai/claude-code`. A non-root user gets `sudo` only when npm's global folder is not writable, as with NodeSource Node in `/usr`. Antigravity has no command, so setup prints its download page `https://antigravity.google`.

For example: Kai has NodeSource Node in `/usr`, his `sudo` needs a password, and his agent runs `pdd setup --yes --agent codex` without a terminal. `sudo -n` fails at once, nothing waits, and the `Next` block lists `Install Codex: sudo npm i -g @openai/codex`.

The 6 steps run in this order:

1. `Step 1/6 — Prerequisites` probes `git`, `Node.js >= 22.16.0`, and `gh` (`gh` is required for Prompt Interpreter access). On a terminal it asks `Install git now? [Y/n]`, `Install Node.js 22 now? [Y/n]` (`Upgrade to Node.js 22 now? [Y/n]` for an older Node), and `Install GitHub CLI (gh) now? [Y/n]`. `--yes` installs without asking. Setup probes each tool again at once, so later steps see it.
2. `Step 2/6 — Prompt Interpreter access`: on a terminal, a signed-out `gh` gets `Sign in with gh auth login now? [Y/n]`. A signed-in run checks live access and, when it is not active, offers `Request Prompt Interpreter access now (or enter an invite code)? [Y/n]`. Declining the sign-in prints ``Skipped. Run `gh auth login`, then `pdd request-access`, to enable Prompt Interpreter access.`` With `--yes`, a signed-in run only reads the access status and never submits a request.
3. `Step 3/6 — Coding agents` runs before skills and MCP. It detects `claude`, `codex`, `agy`, and `gemini` and prints `✓ Found <agents>.`. On a terminal it asks `No coding agent CLI found. Install one now? [Y/n]`, or `Install another coding agent? [y/N]` when one is found, then shows a menu with fixed numbers: `1) Codex`, `2) Claude Code`, `3) Antigravity`, with `(installed)` after installed agents. The answer takes several picks (`1,2`, `1 2`, names such as `codex`, or `all`). Enter skips. Anything else prints the valid choices and asks again. Detected agents refresh before Step 4.
4. `Step 4/6 — PDD Cloud accounts`: until access is active, it prints one line, `PDD Cloud accounts: available once Prompt Interpreter access is active`. When access is active, it walks only installed providers in `codex`, `claude`, `agy` order. A provider with accounts prints `✓ <Provider>: N account(s) connected (auto-rotate: on)` and offers `Add another <Provider> account? [y/N]`. Others get `1) Add my <Provider> account now`, `2) Accept a team share code`, or `3) Skip for now`. Auto-rotation stays on. Without a terminal, or with `--yes`, it only prints counts and the `pdd accounts add --provider <p>` command.
5. `Step 5/6 — Skills, MCP & Prompt Space default` first says where the skills go (`Installing /pdd and /autopilot skills to ~/.agents/skills`, plus `~/.claude/skills` only when Claude Code is detected or already owns skills). It then installs them, registers `pdd mcp` only for detected agents, and pre-stages `@promptdriven/runtime-client` when Node >= 22.16.0 is available. Last comes the Prompt Space default for detected agents.
6. `Step 6/6` ends every normal run, as described below.

The Prompt Space block tells agents to stop when the Prompt Interpreter is unavailable, so setup writes it only when access is active or the person asks. Without active access, setup never writes the Prompt Space default unless `--prompt-space` is passed.

- Access active: a terminal asks `Start in Prompt Space by default in <Agent(s)>? [Y/n]`, and `--yes` writes it without asking.
- Access not active: setup prints one line, ``Prompt Space default not set: Prompt Interpreter access is not active, and the block tells agents to stop without it. Turn it on after approval with `pdd setup --prompt-space`.``
- `--prompt-space`: setup writes it in any case.

Writing inserts or updates the managed `<!-- pdd:start -->...<!-- pdd:end -->` block only for detected agents (`~/.codex/AGENTS.md`, `~/.claude/CLAUDE.md`, `~/.gemini/GEMINI.md`) and keeps the person's own text.

Every normal run ends by saying how to start and what is left. Step 6 never dumps CLI subcommands (`pdd draw`, `pdd lint`, `pdd test`, `pdd run`) and never just says to run `pdd setup` again.

When a required step is left, setup prints `Step 6/6 — Next`, then a `Start:` line that names the installed agent commands (``Start: open a project folder and run `codex` or `claude`.``), then `Steps left, in order:` with numbered `<what>: <command>` lines in this order:

1. each missing prerequisite with its exact install command, such as `Install git: sudo apt-get update && sudo apt-get install -y git`
2. a coding agent: `Install a coding agent: pdd setup --yes --agent codex` when none is installed, or the failed command, such as `Install Codex: sudo npm i -g @openai/codex`
3. `Sign in to GitHub: gh auth login`
4. Prompt Interpreter access: `Request Prompt Interpreter access: pdd request-access`, or `Check approval: pdd request-access --status` while pending or offline, or `Update your access request: pdd request-access` when not approved
5. `Register PDD MCP tools: pdd setup --yes` when a run without a terminal skipped them
6. `Stage the runtime client: pdd update` when pre-staging failed although Node is ready
7. `Start agents in Prompt Space (after access is approved): pdd setup --prompt-space` when a detected agent's global instruction file has no PDD block

After the numbered steps come `Optional: connect a PDD Cloud account for pdd <p>: pdd accounts add --provider <p>` lines for installed providers without an account. They never count. The last line is `Setup incomplete: N steps left.` (`1 step left.` for one step).

When no required step is left, setup prints `Step 6/6 — Ready!`, the `Start:` line (adding `pdd codex`, `pdd claude`, or `pdd agy` for PDD Cloud accounts), `Describe what you want to build — your agent will build and run it live in Prompt Space first.`, a pointer to `pdd init` and `pdd help`, any `Optional:` lines, and the last line `Setup complete.`

Setup exits `0` when it finished its own work, even with steps left for the person. An agent reads the last line to tell `Setup complete.` from `Setup incomplete: N steps left.`

It says no when:

- reading or writing a skill root, MCP config, or global instruction file fails → `io_error`

For example: Alex runs `pdd setup` on a clean Linux container with only `codex` installed and Prompt Interpreter access active. Setup installs skills only to `~/.agents/skills`, offers MCP only for `~/.codex/config.toml`, writes `~/.codex/AGENTS.md` when confirmed, creates neither `~/.claude/skills` nor `~/.claude.json`, and prints the Ready screen for Codex without dumping `pdd draw` or `pdd lint`.

### `collect_doctor_report`

Runs all six read-only host checks and returns a structured `pdd.doctor.v1` [DoctorReport](../../contracts/setup.md#doctorreport). **The report sets `ok: true` and `exit_code: 0` whenever `summary.issues` is `0`, even if advisories exist.**

Populates `ok`, `exit_code`, `summary: { issues, advisories }`, `checks`, `findings`, deduplicated `remediations`, and `next_steps`.

`next_steps` uses the same `<what>` and `<command>` text and order as the setup `Next` block, limited to what a read-only, offline check can see:

1. missing `git`, an old or missing Node.js, and missing `gh`, each with its install command
2. `Install a coding agent: pdd setup --yes --agent codex` when no coding agent is detected
3. `Sign in to GitHub: gh auth login` and `Request Prompt Interpreter access: pdd request-access` when `gh` is not signed in
4. `Check approval: pdd request-access --status` when `gh` is signed in but a detected agent's global instruction file has no PDD block
5. `Start agents in Prompt Space (after access is approved): pdd setup --prompt-space` when a detected agent's global instruction file has no PDD block

For example: on a machine with `codex`, Node 22, `git`, and a signed-out `gh`, `next_steps` holds `gh auth login`, `pdd request-access`, and `pdd setup --prompt-space`, the same three steps `pdd setup` lists.

### `format_doctor_report`

Turns a [DoctorReport](../../contracts/setup.md#doctorreport) into clean plain terminal text. **Output contains zero ANSI escape sequences, shortens home directory prefixes to `~`, sanitizes untrusted file text, and deduplicates `fix:` lines.**

When `next_steps` is not empty, the text ends with `Next:` and the numbered `<what>: <command>` lines, then `Setup incomplete: N steps left.` as the last line, so `pdd setup` and `pdd doctor` end the same way. With no issue and no step, the last line is `Healthy: no actionable issues found.`; with issues it says `Found N actionable issues.` before any `Next:` block.

For example: two skill roots both suggest `pdd setup`. `format_doctor_report` prints `fix: pdd setup` once instead of repeating it.

### `run_doctor`

Collects the diagnostic report, renders plain text or `pdd.doctor.v1` JSON to `stdout`, and returns `{ exit_code, report, output }`. **Both exit `0` (healthy) and exit `1` (actionable issues) write the complete report to `stdout`, while invalid arguments exit `2`.**

### `run_uninstall`

Previews and cleans up PDD-managed skill folders, PDD MCP server entries, managed runtime-client cache, local PDD state directories, and legacy shell auto-switch blocks. **Unrelated user skills, other MCP servers, developer Git checkouts, personal `~/.claude` or `~/.codex` data, and repository files are never touched.**

When `dry_run` is `true`, it returns the full [UninstallPlan](../../contracts/setup.md#uninstallplan) without modifying or deleting anything.

It says no when:

- reading or deleting a managed path fails with a filesystem error → `io_error`

For example: Sam runs `pdd uninstall --dry-run`. She sees the exact PDD skill folders and MCP blocks slated for removal, her own custom skill in `~/.codex/skills/my-helper` is listed as skipped, and zero files change on disk.
