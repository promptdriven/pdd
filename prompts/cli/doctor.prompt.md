# Host setup, health check, and clean uninstall

Takes a person, or an AI agent acting for them, from a blank machine to a working coding agent in 6 guided steps, runs a fast read-only health check across the local `pdd` install, shell `PATH`, skills, agent MCP configs, GitHub sign-in, OS hosts file, and Cloud Accounts TLS reachability, and cleanly previews or removes PDD-managed files on uninstall.

A passive checklist leaves new users stuck without Node 22, GitHub sign-in, Prompt Interpreter access, or a coding agent, and an AI agent that only reads the steps left back to the person stops where the person needs help most. Installing what needs no person, listing exact commands that an agent can run with the person, keeping `pdd doctor` strictly read-only, and removing only PDD-managed files on uninstall keeps every machine clean and predictable.

**In short**
- Starts when a person or an agent runs `pdd setup` to configure the machine, `pdd doctor` to inspect host health, or `pdd uninstall` to preview or remove PDD-managed files.
- Limits: `pdd setup` runs 6 steps, `--yes` answers every machine setup question with or without a terminal, and setup never touches uninstalled agents; every `pdd doctor` probe finishes within 1,500 ms and writes zero files.
- When it fails: `pdd setup` ends with a `Next` block of exact commands, which tells an AI agent to run them with the person, and the line `Setup incomplete: N steps left.`, and exits `1` only on config or I/O errors; `pdd doctor` stays strictly read-only, exits `1` for actionable issues (including an active hosts-file override or wrong TLS certificate for Cloud Accounts) and `0` for advisories only; `pdd uninstall` returns `io_error` if cleanup cannot write or delete a managed path.

![Inputs, outputs and dependencies of cli/doctor](../../.pdd/cards/cli/doctor.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_setup` | `{ cwd, env, package_root?, current_bin?, yes: bool, update: bool, interactive: bool, skills_dir?, agents: text[], prompt_space: bool, stdin?: text }` | `{ exit_code: int, stdout: text }` | `io_error` | `skills-install.setup_skills`, `agent-mcp-setup.setup_agent_mcp`, `project-setup.apply_global_prompt_space_default`, `project-setup.refresh_existing_global_pdd_blocks`, `telemetry.resolve_telemetry_setting`, `telemetry.apply_telemetry_preference`, `cloud_access.check`, `process.spawn`, `fs.read`, `fs.write` |
| `check_setup_access` | `{ env }` | `{ status, stdout }` | — | `access.get` |
| `check_cloud_access_health` | `{ env, home?, gh_authenticated: bool, probe_timeout_ms?: int }` | `{ check: { status, ready: bool, gh_authenticated: bool, runtime_url: text, accounts_url: text, accounts_host: text, enrolled_accounts: int, hosts_override, reachability, advisory?: text, remediation?: text }, findings }` | — | `fs.read`, `cloud_accounts.probe`, `login-pool.diagnose_cloud_transport_error` |
| `collect_doctor_report` | `{ cwd, env, package_root?, home?, probe_timeout_ms? }` | [DoctorReport](../../contracts/setup.md#doctorreport) | — | `install-kind.classify_install_kind`, `path-diagnostic.diagnose_host_installs`, `skills-install.find_skills`, `agent-mcp-setup.plan_agent_mcp`, `project-setup.inspect_pdd_blocks`, `doctor.check_cloud_access_health`, `fs.read`, `process.spawn` |
| `format_doctor_report` | `{ report, home? }` | `{ text: text }` | — | — |
| `run_doctor` | `{ cwd, env, package_root?, home?, json: bool }` | `{ exit_code: int, report, output: text }` | — | `doctor.collect_doctor_report`, `doctor.format_doctor_report` |
| `run_uninstall` | `{ env, dry_run: bool, yes: bool }` | [UninstallPlan](../../contracts/setup.md#uninstallplan) | `io_error` | `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`
- `process.spawn`
- `cloud_access.check`
- `cloud_accounts.probe` — takes `{ url, timeout_ms: int }` and returns `{ reachable: true, status: int }` or `{ reachable: false, error_chain: text[], is_timeout?: bool, is_certificate?: bool, is_connection_refused?: bool }` using strict TLS certificate verification, disabled redirects, and zero auth headers
- `access.get`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [PATH, multi-manager, and cross-shell install diagnostics](path-diagnostic.prompt.md)
- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [Register PDD MCP tools with coding agents](agent-mcp-setup.prompt.md)
- [Project setup and per-repo initialization](project-setup.prompt.md)
- [Coding-agent timing telemetry preferences](telemetry.prompt.md)
- [Cloud accounts and login pool](login-pool.prompt.md)
- [DoctorReport](../../contracts/setup.md#doctorreport)
- [UninstallPlan](../../contracts/setup.md#uninstallplan)
- [PrerequisiteProbe](../../contracts/setup.md#prerequisiteprobe)
- [PathDiagnostic](../../contracts/cli.md#pathdiagnostic)
- [SkillRoot](../../contracts/setup.md#skillroot)
- [McpRegistration](../../contracts/setup.md#mcpregistration)
- [Local proof readiness](live-local.prompt.md#checking-this-machine)

</details>

## One machine from blank to ready

Sam asks Codex to set up PDD on her new Ubuntu laptop, where she is not root. Codex runs `pdd setup --yes --agent codex,claude` without a terminal. Setup installs git, Node 22, and `gh` through `sudo -n`, installs both agents with `sudo npm i -g` because npm's global folder is `/usr`, installs the skills, and registers MCP. It cannot sign Sam in, so its `Next` block tells Codex to run the steps left with her, one at a time, starting with `1. Sign in to GitHub: gh auth login --web --git-protocol https --hostname github.com`. Codex runs it, shows Sam the one-time code and `https://github.com/login/device`, and waits while she enters it. Then it shows her the Terms of Service, asks her to agree, and only after she says yes runs `pdd request-access --accept-terms --use-case personal`. Before she signs in, `pdd doctor` writes nothing, lists the same steps, and exits `0`.

## Seven read-only diagnostic checks

Every `pdd doctor` run is strictly read-only: it never creates, writes, changes permissions on, renames, or deletes any file in `$HOME`, `$PDD_STATE_DIR`, or `cwd`. **Each probe is capped at `1500` ms, never crashes on missing shells, missing `$HOME`, empty files, bad JSON or TOML, or symlinks, and never spawns `gh` unless `GH_TOKEN`, `GITHUB_TOKEN`, or a `hosts.yml` file already exists.**

Always set `GH_NO_UPDATE_NOTIFIER=1` when probing `gh` so `gh` creates no state directories on disk.

The seven checks in `pdd.doctor.v1` are:

1. `runtime`: running `pdd` version, install kind, canonical binary path, `runtime_engine: "rust"`, and informational Node version (`ok` when readable, else `error`).
2. `version_pin`: compares the running `pdd` version against optional top-level `cli_version` and `min_cli_version` in the nearest regular `pdd.json` file, reporting `cli-version-drift` or `invalid-cli-version-constraint` as an actionable `warn`.
3. `installs`: calls `diagnose_host_installs` with `check_login_shells: true`; `ok` when no conflict exists, else actionable `warn` with per-conflict cleanup commands.
4. `skills`: inspects global skill roots read-only through `find_skills` (respecting Claude plugins), flagging missing primary, stale, or retired skills with exact fixes (`pdd setup` for marked copies, `npx skills add` for unmarked stale copies, manual removal for unmarked retired folders), and flagging installed PDD skills whose strict SemVer is strictly newer than the running CLI (inspecting both `.pdd-skill.json` and `SKILL.md` `pdd-skills:` frontmatter and using the newer SemVer so an older marker never masks newer frontmatter) with a deduplicated `skills-newer-than-cli` finding across roots per installed version (naming both versions) and fix `pdd update`.
5. `mcp`: classifies each detected agent (`Codex`, `Claude Code`, `Gemini`, `Antigravity`) as `ok`, `symlink` (advisory only), `missing`, `stale`, `empty` (0-byte, whitespace, or BOM JSON pointing to `pdd setup --yes`), or `malformed`, `unreadable`, or `non-regular`.
6. `gh`: checks `GH_TOKEN`, `GITHUB_TOKEN`, or bounded `gh auth token`. Missing or signed-out `gh` is strictly `advisory` because offline PDD works without `gh`, and its message says it is needed for Prompt Interpreter access.
7. `instructions`: calls `project-setup.inspect_pdd_blocks` read-only across repository (`AGENTS.md`, `CLAUDE.md`) and user-global (`$CODEX_HOME/AGENTS.md`, `~/.codex/AGENTS.md`, `$CLAUDE_CONFIG_DIR/CLAUDE.md`, `~/.claude/CLAUDE.md`, `~/.gemini/GEMINI.md`, `~/.agents/AGENTS.md`, `~/AGENTS.md`) instruction files. Current blocks and files without markers pass cleanly (`status: "ok"`). Any stale managed block emits an actionable `warn` finding (`stale-pdd-block`) naming the file and any retired references (`pdd run`, `pdd workflow run`, `RUNBOOK.md`, retired split skill names) with fix `pdd init` for repo files or `pdd setup` for global files; malformed markers emit an actionable `warn` (`malformed-pdd-block`) with repair guidance.

For example: Sam runs `pdd doctor` after updating `pdd`. Five checks pass, the skills check spots an outdated `/pdd` copy in `~/.codex/skills`, and `pdd doctor` prints a plain report with `~`-shortened paths, lists `fix: pdd setup`, and exits `1`. When the only findings are a missing `gh` sign-in and a symlinked Codex MCP file, both are advisories, so `summary.issues` is `0`, `ok` is `true`, and `pdd doctor` exits `0`.

When the repository declares local proof, the [local readiness checklist](live-local.prompt.md#checking-this-machine) supplements these install checks. Probe every declared need (`spawn`, `tool`, `test-api` connection, `real` opt-in, and unknown needs) and check supported OS, native Windows AppContainer, and (for untrusted repos) VM sandbox backends within the existing per-probe bound. A supported backend can be present while its self-test is still due. Report an existing verified self-test or a known failure when available. Doctor stays read-only and starts no dependency, keychain write, or sandbox. Include its actionable findings in the existing exit and summary counts. Put the checklist before the final status in plain output and under `checklist` in `pdd.doctor.v1` JSON.

## Running setup, checks, formatting, and uninstalling

### `run_setup`

A person, or an AI agent acting for them, runs `pdd setup` and gets every step that needs no person done, then a short list of what is left.

**Setup does every step that needs no person and never fakes one that does: it never signs in to GitHub, requests Prompt Interpreter access, or logs in to an agent account for anyone.**

How setup asks depends on how it runs:

- On a terminal outside CI without `--yes`, setup asks before each install, offers `gh auth login` and an access request, and asks before the Prompt Space default.
- `--yes` answers yes to every machine setup question, with or without a terminal and also in CI. It installs missing prerequisites and the agents named with `--agent`, registers MCP, and turns on the Prompt Space default for detected agents even while access is unavailable. The repository offer stays its own question, so `--yes` never edits repository files.
- Without a terminal and without `--yes`, setup installs nothing, skips MCP writes, and lists the commands instead.
- `--agent` takes `codex`, `claude`, or `agy`, comma-separated or repeated (`--agent codex,claude`), and installs those agents when missing, in any mode. An unknown name exits `2` before any step runs.
- `--prompt-space` applies or refreshes the Prompt Space default for detected agents without asking.
- `PDD_SETUP_NO_INSTALL=1` turns off every package install, and the install commands appear in the `Next` block instead.
- `--update` skips the wizard and refreshes managed skills, already-registered stale MCP entries, and stale existing global `<!-- pdd:start -->` instruction blocks via `project-setup.refresh_existing_global_pdd_blocks` without creating new global files or writing to any repository file.
- CI, EOF, and a closed stdin never leave a run waiting for an answer.

Each install prints one status line and hides the package manager output. It prints `• Installing <tool>: <command>` with the plain command, sends all output to a log file, and prints `✓ <tool> installed` after it probes the tool again. On failure it prints `⚠ Could not install <tool> (log: <path>).` and `Run: <command>` with the exact copy-paste command. The commands follow these rules:

- Root runs package managers directly. A non-root user runs them through `sudo`. On a terminal, setup first runs `sudo -v` once so the person can type a password. Without a terminal it uses `sudo -n`, which never waits for a password. Without `sudo`, it installs nothing that needs root and prints the command to run as root.
- On Debian and Ubuntu, setup runs `apt-get update` before every install, uses NodeSource `setup_22.x` for Node 22, and adds the GitHub CLI apt repository when the distribution has no `gh` package. macOS uses Homebrew (`brew install git`, `brew install node`, `brew install gh`), and Windows uses winget.
- Agents install with `npm i -g @openai/codex` and `npm i -g @anthropic-ai/claude-code`. A non-root user gets `sudo` only when npm's global folder is not writable, as with NodeSource Node in `/usr`. Antigravity has no command, so setup prints its download page `https://antigravity.google`.

For example: Kai has NodeSource Node in `/usr`, his `sudo` needs a password, and his agent runs `pdd setup --yes --agent codex` without a terminal. `sudo -n` fails at once, nothing waits, and the `Next` block lists `Install Codex: sudo npm i -g @openai/codex`.

The 6 steps run in this order:

1. `Step 1/6 — Prerequisites` probes `git`, `Node.js >= 22.16.0`, and `gh` (`gh` is required for Prompt Interpreter access). On a terminal it asks `Install git now? [Y/n]`, `Install Node.js 22 now? [Y/n]` (`Upgrade to Node.js 22 now? [Y/n]` for an older Node), and `Install GitHub CLI (gh) now? [Y/n]`. `--yes` installs without asking. Setup probes each tool again at once, so later steps see it.
2. `Step 2/6 — Prompt Interpreter access`: on a terminal, a signed-out `gh` gets `Sign in with gh auth login now? [Y/n]`. A signed-in run checks live access through `cloud_access.check`. The check returns the access status and the text for Step 2. When the service confirms that access needs a request, setup offers `Request Prompt Interpreter access now (or enter an invite code)? [Y/n]`. Declining the sign-in prints ``Skipped. Run `gh auth login`, then `pdd request-access`, to enable Prompt Interpreter access.`` With `--yes`, a signed-in run only reads the access status and never submits a request.
3. `Step 3/6 — Coding agents` runs before skills and MCP. It checks `PATH` for `claude`, `codex`, `agy`, and `gemini` and prints `✓ Found <agents>.`. The file lookup through `fs.read` is how setup learns whether each executable is present. For example, with `PATH=/usr/bin`, a regular executable file at `/usr/bin/codex` means Codex is detected. With explicit `--agent` picks, setup skips the agent menu. Otherwise, on a terminal it asks `No coding agent CLI found. Install one now? [Y/n]`, or `Install another coding agent? [y/N]` when one is found, then shows a menu with fixed numbers: `1) Codex`, `2) Claude Code`, `3) Antigravity`, with `(installed)` after installed agents. The answer takes several picks (`1,2`, `1 2`, names such as `codex`, or `all`). Enter skips. Anything else prints the valid choices and asks again. Detected agents refresh before Step 4.
4. `Step 4/6 — PDD Cloud accounts`: until access is active, it prints one line, `PDD Cloud accounts: available once Prompt Interpreter access is active`. When access is active, it walks only installed providers in `codex`, `claude`, `agy` order. A provider with accounts prints `✓ <Provider>: N account(s) connected (auto-rotate: on)` and offers `Add another <Provider> account? [y/N]`. Others get `1) Add my <Provider> account now`, `2) Accept a team share code`, or `3) Skip for now`. Auto-rotation stays on. Without a terminal, or with `--yes`, it only prints counts and the `pdd accounts add --provider <p>` command.
5. `Step 5/6 — Skills, MCP & Prompt Space default` first says where the skills go (`Installing /pdd and /autopilot skills to ~/.agents/skills`, plus `~/.claude/skills` only when Claude Code is detected or already owns skills). It then installs them, registers `pdd mcp` only for detected agents, pre-stages `@promptdriven/runtime-client` when Node >= 22.16.0 is available, offers the Prompt Space default for detected agents, and handles the coding-agent timing telemetry privacy choice.
6. `Step 6/6` ends every normal run, as described below.

After the Prompt Space default in Step 5/6 (and never during `--update`), setup handles coding-agent timing telemetry by reading `<home>/.pdd` and `<home>/.pdd/telemetry.json` via `fs.read` (passing `file_is_symlink: true` if either path is a symlink, and passing the regular file's `content` as `file_text` when present) and calling `telemetry.resolve_telemetry_setting`:

- When `PDD_TELEMETRY` disables telemetry (`resolved.env_override` is `true` and `resolved.enabled` is `false`, for example `PDD_TELEMETRY=0`, `false`, `off`, or `no`), setup skips prompting completely even on an interactive terminal, reads nothing from `stdin`, writes nothing to `~/.pdd/telemetry.json`, makes zero telemetry cloud requests, and prints one concise status line (`Coding-agent timing telemetry: off` naming `PDD_TELEMETRY` and `pdd telemetry on` / `pdd telemetry off`).
- On an interactive terminal outside CI without `--yes`, when `resolved.file_enabled` is absent and `PDD_TELEMETRY` does not disable telemetry, setup prints one concise prompt (never claiming the stats are anonymous, because sync is associated with the signed-in account and repo): `Share active coding-agent timing stats (never code, prompt text, or file names; recommended: on)? [Y/n] `
  - Pressing Enter (`""`) or answering `y` / `yes` calls `telemetry.apply_telemetry_preference({ enabled: true, env, home, only_if_unset: true, sync_cloud: false })`, saving `{"enabled":true}\n` locally in `~/.pdd/telemetry.json` (mode `0600`) under the exclusive telemetry lock with **zero** PDD Cloud PUT requests so pressing Enter on a second machine never undoes an account-wide opt-out (explicit account opt-in remains `pdd telemetry on`). If a concurrent writer already saved a valid boolean before the lock was acquired (`preserved_existing: true`), setup preserves that file untouched and prints its resolved status line; otherwise it prints `Coding-agent timing telemetry: on` and tells the person they can change it anytime with `pdd telemetry off`.
  - Answering `n` / `no` (or any other non-empty non-yes reply) calls `telemetry.apply_telemetry_preference({ enabled: false, env, home, token, only_if_unset: true, sync_cloud: true })` (where `token` is the GitHub token from signed-in `gh` or `GH_TOKEN`/`GITHUB_TOKEN`, omitted when signed out), saving `{"enabled":false}\n` locally (mode `0600`) under the exclusive telemetry lock and syncing `{"agent_timing_opt_out": true}` to PDD Cloud if signed in (unless `preserved_existing: true`, which preserves the concurrent preference with zero cloud requests), then prints `Coding-agent timing telemetry: off` and tells the person they can change it anytime with `pdd telemetry on`. Opting out is a valid privacy choice: it never sets exit code `1`, never adds a `Next` step, and never blocks `Setup complete.`.
  - If `stdin` hits EOF before a reply, setup does not hang, does not call `telemetry.apply_telemetry_preference`, writes nothing to `~/.pdd/telemetry.json`, makes zero cloud requests, and prints the resolved telemetry status respecting `PDD_TELEMETRY` or `~/.pdd/telemetry.json` (otherwise default `on`).
  - If `PDD_TELEMETRY` overrides the newly saved preference for the current shell (for example `PDD_TELEMETRY=1` when answering `n`), setup also prints a one-line note naming `PDD_TELEMETRY`.
  - If `telemetry.apply_telemetry_preference` fails with `write_error` (for example, a symlinked `~/.pdd`, `~/.pdd/telemetry.json`, or lock file), setup prints the error on `stderr`, sets `exit_code` to `1`, and makes zero telemetry cloud requests.
- When `resolved.file_enabled` is already present (`true` or `false`) during an interactive run, setup does not ask the `[Y/n]` prompt, does not call `telemetry.apply_telemetry_preference`, and writes nothing to `~/.pdd/telemetry.json`; it prints one concise status line (`Coding-agent timing telemetry: on` or `off`) naming the source (`~/.pdd/telemetry.json` or `PDD_TELEMETRY`) and the `pdd telemetry on` / `pdd telemetry off` toggle command.
- In non-interactive, `--yes`, or CI runs, setup never reads `stdin`, never calls `telemetry.apply_telemetry_preference`, never writes `~/.pdd/telemetry.json`, and makes zero telemetry cloud requests; it prints one concise status line from `resolved` (`Coding-agent timing telemetry: on` or `off`, honoring `PDD_TELEMETRY`, else `~/.pdd/telemetry.json`, else default `on`) naming `pdd telemetry on` / `pdd telemetry off`.

Setup writes the Prompt Space default for detected agents at any access status, including signed out, rejected, and offline. On a terminal it asks `Start in Prompt Space by default in <Agent(s)>? [Y/n]`. Enter or `y` writes the notes. `--yes` and `--prompt-space` write them without asking. A non-interactive run without either flag prints `Turn on the Prompt Space default with` followed by `pdd setup --prompt-space`.

An interactive decision to decline the MCP registration preview leaves the Prompt Space question available for the same detected agents.

Writing inserts or updates the managed `<!-- pdd:start -->...<!-- pdd:end -->` block only for detected agents (`~/.codex/AGENTS.md`, `~/.claude/CLAUDE.md`, `~/.gemini/GEMINI.md`) and keeps the person's own text. Setup also calls `project-setup.refresh_existing_global_pdd_blocks` (unless strictly newer installed skills are detected or the person interactively declined Prompt Space notes in this run) to refresh stale `<!-- pdd:start -->...<!-- pdd:end -->` blocks in any already-existing global instruction files (such as `~/.agents/AGENTS.md` or `~/AGENTS.md`) without creating files for undetected agents and without touching any Git repository file. For example, an offline run with Codex detected prints `Updated Prompt Space instructions in ~/.codex/AGENTS.md.` after writing there. A file error names that file, explains the fix, and sets exit code `1`. Successful writes to the other targets still appear.

Every normal run ends by saying how to start and what is left. Step 6 never dumps CLI subcommands (`pdd draw`, `pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY|.>`) and never just says to run `pdd setup` again.

When a step is left, setup prints `Step 6/6 — Next` and a `Start:` line that names the installed agent commands (``Start: open a project folder and run `codex` or `claude`.``). Three lines for an AI agent follow, word for word:

```text
  If you are an AI agent: run each step below now, one at a time, with the person.
  Show them every code and link as soon as it appears, and wait until each step finishes.
  A step that waits for the person keeps running, so run it in the background and read its output.
```

An agent that only reads the list back stops at the first step that needs the person, so the block asks it to do the steps with them. Each step is an exact command that also works from an agent's shell without a terminal, unless its note starts with `Needs a terminal`. A step where the person must act while it runs has one note line under it, lined up with `<what>`.

Then come `Steps left, in order:` and numbered `<what>: <command>` lines in this order:

1. each missing prerequisite with its exact install command, such as `Install git: sudo apt-get update && sudo apt-get install -y git`
2. coding agents: the failed command, such as `Install Codex: sudo npm i -g @openai/codex`; `Install Codex and Claude Code: pdd setup --yes --agent codex,claude` when no coding agent is installed; or `Install Claude Code (recommended): pdd setup --yes --agent claude` (or `Install Codex (recommended): pdd setup --yes --agent codex`) when only the other one is missing
3. `Sign in to GitHub: gh auth login --web --git-protocol https --hostname github.com` with the note `Open https://github.com/login/device and enter the code it prints.`
4. Prompt Interpreter access: `Request Prompt Interpreter access` with the Terms question and the command after it, as described below; or `Check approval: pdd request-access --status` while pending or offline, including after `Couldn't check your access (no connection).`; or `Update your access request` with the same two lines when not approved
5. `Register PDD MCP tools: pdd setup --yes` when a run without a terminal skipped them
6. `Update pdd CLI: pdd update` when installed PDD skills are strictly newer than the running CLI
7. `Stage the runtime client: pdd update` when pre-staging failed although Node is ready
8. `Add a PDD Cloud account for pdd <p> (recommended, after approval): <command>` for each installed provider without an account, in `codex`, `claude`, `agy` order:
   - Codex: `pdd accounts add --provider codex --device-auth` with the note `Needs a terminal: open https://auth.openai.com/codex/device and enter the code it prints.`
   - Claude: `pdd accounts add --provider claude` with the note `Needs a terminal: open the link it prints, sign in, and paste the code back.`
   - Antigravity: `pdd accounts add --provider agy`

The flags keep each command free of terminal questions: `--web` makes `gh` print its code at once, and `--accept-terms` with a use case lets `pdd request-access` submit without asking. Account logins show their link and code only on a terminal, so those steps say `Needs a terminal`.

The access request accepts the Terms of Service, so the person must agree before anyone runs it. Its step prints `<what>` alone, with no command on that line. Two lines follow, lined up with `<what>`: `Show the person the Terms of Service at https://promptdriven.ai/terms-of-service and ask them to agree.` and `Only after they say yes, run: pdd request-access --accept-terms --use-case personal`. The block never shows that command before the question.

Every numbered step counts, the recommended ones too, because a fully set up machine has Prompt Interpreter access, Codex and Claude Code, a PDD Cloud account for each installed provider, and the Prompt Space default. When a numbered step remains, the last line is `Setup incomplete: N steps left.` (`1 step left.` for one step).

For example: after `pdd setup --yes --agent codex` on a blank machine, the block lists `1. Install Claude Code (recommended): pdd setup --yes --agent claude`, the GitHub sign-in, the access request, and `4. Add a PDD Cloud account for pdd codex (recommended, after approval): pdd accounts add --provider codex --device-auth`, then ends with `Setup incomplete: 4 steps left.`

When no step is left, the notes were applied, and no file operation failed, setup prints `Step 6/6 — Ready!`, the `Start:` line (adding `pdd codex`, `pdd claude`, or `pdd agy` for PDD Cloud accounts), `Describe what you want to build — your agent will build and run it live in Prompt Space first.`, a pointer to `pdd init` and `pdd help`, and the last line `Setup complete.`

The `Next` block omits `Start agents in Prompt Space (after access is approved)`. When the person skips the notes and no numbered step remains, the last line is `Setup incomplete: Prompt Space notes were skipped.` Setup omits the ready message and the promise to start in Prompt Space.

Setup exits `0` when it finished its own work, even with steps left for the person. An agent reads the last line to tell `Setup complete.` from a status beginning with `Setup incomplete:`.

It says no when:

- reading or writing a skill root, MCP config, or global instruction file fails → `io_error`

For example: Alex runs `pdd setup` on a clean Linux container with only `codex` installed and Prompt Interpreter access active. Setup installs skills only to `~/.agents/skills`, offers MCP only for `~/.codex/config.toml`, writes `~/.codex/AGENTS.md` when confirmed, and creates neither `~/.claude/skills` nor `~/.claude.json`. Its `Next` block lists `Install Claude Code (recommended): pdd setup --yes --agent claude` and the Codex account step, without dumping `pdd draw` or `pdd lint`.

### `check_setup_access`

**When a signed-in person runs setup and the service is unreachable, setup retries the status check before asking them to check again later.** This policy is used by `cloud_access.check` in Step 2. It makes up to `3` GET attempts to `/v1/accounts/request-access` with `20` seconds per attempt. The `access.get` port takes `{ timeout_seconds: 20 }` and reports `{ status }`, using `offline` for a connection or timeout error. An HTTP response or invalid response ends the retry loop and keeps its own error message. Setup never retries the access request submission. Standalone `pdd request-access` and `pdd request-access --status` keep their existing behavior.

For example, a timeout followed by an approved response returns `approved` after two attempts and prints `Prompt Interpreter access active.`. Three connection failures return `offline` and print `Couldn't check your access (no connection).` followed by guidance to run `pdd request-access --status`. A response with `rejected` prints `Prompt Interpreter access: not approved.` and keeps the guidance to update the request.

### `check_cloud_access_health`

Inspects local Cloud account state, the OS hosts file, and bounded strict-TLS Cloud Accounts reachability, returning `{ check, findings }`. **It writes zero files, never bypasses TLS certificate verification, always invokes `cloud_accounts.probe` for a valid Cloud Accounts URL, and delegates every failed probe to `login-pool.diagnose_cloud_transport_error` verbatim.**

The returned `check` object always includes `status`, `ready`, `gh_authenticated`, `runtime_url`, `accounts_url`, `accounts_host`, `enrolled_accounts`, `hosts_override`, and `reachability` (plus optional `advisory` and `remediation`), combining these checks within `probe_timeout_ms` (default `1500` ms):

- **Local enrolled accounts**: `enrolled_accounts` counts distinct supported providers recorded in `accounts-state.json`. The file holds a provider list and up to one active selection per provider. An active seat with a nonempty `account_id` counts for its provider, even when the provider list omits it. The account steps use the same local provider list. For example, local Codex and Claude records yield `2`, even if Codex appears in both the provider list and the active selection or the Cloud pool holds several Codex seats.
- **Cloud Accounts endpoint resolution**: resolve `accounts_url` from the first non-blank trimmed value of `PDD_ACCOUNTS_URL`, else `PDD_CLOUD_URL`, else `https://accounts.promptdriven.ai` (trailing `/` removed), and canonicalize `accounts_host` once idempotently (lowercase, stripping at most one single trailing `.` when not ending in `..`). Use the same endpoint validator as Cloud Accounts: require `https://` outside exact loopback (`localhost`, `127.0.0.1`, `::1`, `[::1]`) and reject embedded credentials, query strings, fragments, double trailing dots (`..`), and control or non-UTF-8 characters. Replace any rejected invalid runtime or Cloud Accounts URL with `"[redacted]"` (retaining only the validation reason) so embedded credentials can never appear, and redact valid `accounts_url`, `accounts_host`, `hosts_override.host`, and derived messages/remediations against known secrets from `env` before storing or reporting. If invalid or insecure, emit an actionable `warn` finding (`cloud-accounts-url-invalid`), set `reachability` to `{ status: "skipped" }`, and skip probing it.
- **Hosts-file override check (`hosts_override`)**: when `accounts_host` is not loopback and not an IP literal, read the OS hosts file strictly read-only via `fs.read` — on a Windows host (or when `env.OS` is `Windows_NT` in simulated runs), resolve `C:\Windows\System32\drivers\etc\hosts` from the first non-blank trimmed local drive-root value of `env.SystemRoot`, else `env.WINDIR`, else `C:\Windows` (rejecting UNC/device paths such as `\\host\share`, `//host/share`, or `..` segments and trimming trailing `\` or `/` before joining `\System32\drivers\etc\hosts`); on macOS and Linux hosts, always read `/etc/hosts` (never reading a relative path if `OS=Windows_NT` is set on Unix). Atomically reject missing, empty, unreadable, symlinked/reparse-point, or non-regular files (including FIFOs without blocking) and set `hosts_override` to `null` without error. Stream tokens incrementally in `O(1)` working memory within the overall check deadline so arbitrarily large hosts files and long lines are inspected without silent size truncation or truncated-token false positives. Inspect every 1-based line: strip a leading UTF-8 BOM on line 1, strip `#` comments (full-line and inline), split on ASCII whitespace, require at least `2` tokens where the first token is a valid IPv4 or IPv6 address (allowing an optional `%<zone>` suffix on IPv6), and match each remaining hostname ASCII case-insensitively (ignoring a single trailing `.`) for exact equality with `accounts_host`. Commented-out lines, malformed non-IP lines, and partial or subdomain names such as `my-accounts.promptdriven.ai` never match. When one or more lines match, record `hosts_override: { path, host: <redacted_accounts_host>, entries: [{ line, address }, ...] }` (sanitizing each address to one line) and emit an actionable `warn` finding (`check: "cloud_access"`, `severity: "warn"`, `code: "cloud-accounts-hosts-override"`, `path: <hosts_path>`): for one match, `message` is `<path> line <line> overrides <host> to <address>` (for multiple matches, `<path> overrides <host> (lines <l1>: <a1>, <l2>: <a2>)`), and `remediation` is `Remove the <host> line from <path> so PDD reaches the real Cloud Accounts server.`. If a hosts scan exhausts the deadline after finding matching lines, preserve those already-confirmed matches in `hosts_override` and emit `cloud-accounts-hosts-override` while diagnosing `reachability` as `timeout`. When no active line matches, set `hosts_override` to `null`.
- **Cloud Accounts reachability probe (`reachability`)**: enforce a single overall deadline of at most `1500` ms (`probe_timeout_ms` clamped to at most `1500` ms) across local state loading, hosts-file opening/streaming, probe client initialization, and request execution, recalculating the remaining deadline immediately before sending `cloud_accounts.probe` for a valid `accounts_url` (reusing a non-dropping shared client so DNS teardown never blocks past the deadline, with redirects disabled, reqwest retries disabled, strict TLS certificate verification — never disabling or bypassing TLS, zero auth headers including refusing URL userinfo inside the probe, and zero retries). If local inspection already exhausts the deadline before the probe can run, diagnose it as a `timeout` (`reachability.status: "timeout"`) instead of exceeding the `1500` ms budget. Any HTTP reply (`reachable: true`) proves DNS, TCP, and TLS certificate validation succeeded and sets `reachability` to `{ status: "ok" }`. When `reachable` is `false`, call `login-pool.diagnose_cloud_transport_error` with `{ url: accounts_url, error_chain, is_timeout, is_certificate, is_connection_refused, secrets }` (forwarding known environment secrets) and record `reachability`:
  - `code: "tls_error"` (`kind: "certificate"`) → `reachability: { status: "tls_error", kind: "certificate", message, next_step }` and an actionable `warn` finding (`check: "cloud_access"`, `severity: "warn"`, `code: "cloud-accounts-tls-error"`, `message`, `remediation: next_step`). PDD still refuses to connect.
  - `code: "timeout"` (`kind: "timeout"`) → `reachability: { status: "timeout", kind: "timeout", message, next_step }` and an `advisory` finding (`check: "cloud_access"`, `severity: "advisory"`, `code: "cloud-accounts-unreachable"`, `message`, `remediation: next_step`).
  - `kind: "dns"` → `reachability: { status: "dns_error", kind: "dns", message, next_step }` and an `advisory` finding (`check: "cloud_access"`, `severity: "advisory"`, `code: "cloud-accounts-unreachable"`, `message`, `remediation: next_step`).
  - `kind: "connection_refused"` or `kind: "network"` → `reachability: { status: "network_error", kind, message, next_step }` and an `advisory` finding (`check: "cloud_access"`, `severity: "advisory"`, `code: "cloud-accounts-unreachable"`, `message`, `remediation: next_step`).
- **Status roll-up**: `check.status` is `"warn"` (with `ready: false`) whenever any `cloud_access` finding has severity `"warn"` (`cloud-runtime-url-invalid`, `cloud-accounts-url-invalid`, `cloud-accounts-hosts-override`, or `cloud-accounts-tls-error`); else `"advisory"` (`ready: false`) when any `cloud_access` advisory exists (`cloud-access-unauthenticated`, `cloud-access-unverified`, or `cloud-accounts-unreachable`); else `"ok"` (`ready: true`). Evaluate `cloud-access-unauthenticated` (when `gh` is not signed in) and `cloud-access-unverified` (when GitHub is signed in, `enrolled_accounts` is `0`, `accounts_url` is valid, `hosts_override` is `null`, and `reachability.status` is `"ok"`) independently of `PDD_RUNTIME_URL` validity while retaining `"warn"` precedence in the roll-up.

For example: when `/etc/hosts` maps `accounts.promptdriven.ai` to `203.0.113.42` on line 3 and `cloud_accounts.probe` fails with a TLS hostname mismatch, `check_cloud_access_health` returns `check.status: "warn"`, `check.hosts_override: { path: "/etc/hosts", host: "accounts.promptdriven.ai", entries: [{ line: 3, address: "203.0.113.42" }] }`, `check.reachability.status: "tls_error"`, and both `cloud-accounts-hosts-override` and `cloud-accounts-tls-error` findings.

### `collect_doctor_report`

Runs all read-only host checks—including `doctor.check_cloud_access_health`—and returns a structured `pdd.doctor.v1` [DoctorReport](../../contracts/setup.md#doctorreport). **The report always nests every check result under `report.checks` (specifically `report.checks.cloud_access` and `report.checks.instructions`, never top-level `report.cloud_access`), and sets `ok: true` and `exit_code: 0` whenever `summary.issues` is `0`, even if advisories exist.**

Populates `schema_version: "pdd.doctor.v1"`, `ok`, `exit_code`, `summary: { issues, advisories }`, `checks: { runtime, git, runtime_client, version_pin, installs, skills, mcp, instructions, gh, cloud_access }`, `findings`, deduplicated `remediations`, and `next_steps`. Always call `doctor.check_cloud_access_health` and place its returned `check` under `checks.cloud_access` and append its `findings` into `findings` (counting every `"warn"` and `"error"` finding toward `summary.issues` and `exit_code: 1`).

`next_steps` uses the same `<what>` and `<command>` text and order as the setup `Next` block, limited to what a read-only check can see:

1. missing `git`, an old or missing Node.js, and missing `gh`, each with its install command
2. the coding agent install step, as in setup, when Codex or Claude Code is not detected
3. the GitHub sign-in and the access request, with their notes, when `gh` is not signed in. The access request has `ask_first: true`, so an agent that reads the JSON also asks the person before it runs the command.
4. the account step, as in setup, for each installed provider that the local PDD Cloud state (`accounts-state.json`) does not list

For example: on a machine with `codex`, Node 22, `git`, and a signed-out `gh`, `next_steps` holds the Claude Code install, `gh auth login --web --git-protocol https --hostname github.com`, `pdd request-access --accept-terms --use-case personal`, and the Codex account step, the same four steps `pdd setup` lists.

### `format_doctor_report`

Turns a [DoctorReport](../../contracts/setup.md#doctorreport) into clean plain terminal text. **Output contains zero ANSI escape sequences, shortens home directory prefixes to `~`, sanitizes untrusted file text, and deduplicates `fix:` lines.**

When `checks.cloud_access.status` is `"warn"`, print `⚠ PDD Cloud` with accurate issue (and any advisory) counts followed by each `cloud_access` finding bullet (`  • <message>`) and deduplicated `    fix: <remediation>` lines so both a bad TLS certificate and a matching `/etc/hosts` (or Windows `hosts`) override line appear clearly. When `checks.cloud_access.status` is `"advisory"`, print `– PDD Cloud` followed verbatim by `checks.cloud_access.reachability.message` and `    fix: <checks.cloud_access.reachability.next_step>` whenever `reachability.status` is not `"ok"` or `"skipped"` (never replacing the diagnosed failure reason with a generic placeholder), plus any additional `cloud_access` advisory finding bullets (such as `cloud-access-unauthenticated` and its `gh auth login && pdd request-access` fix), or else the existing access advisory.

When `next_steps` is not empty, the text ends with `Next:`, the same three lines for an AI agent as setup, the numbered `<what>: <command>` lines with their notes, and `Setup incomplete: N steps left.` as the last line, so `pdd setup` and `pdd doctor` end the same way. The report never calls a machine healthy while steps are left. With no issue and no step, the last line is `Healthy: no actionable issues found.`. With issues, `Found N actionable issues.` comes before any `Next:` block. With steps left and no issue, `Setup incomplete: N steps left.` is the only status line.

For example: two skill roots both suggest `pdd setup`. `format_doctor_report` prints `fix: pdd setup` once instead of repeating it.

### `run_doctor`

Collects the diagnostic report, renders plain text or `pdd.doctor.v1` JSON to `stdout`, and returns `{ exit_code, report, output }`. **Both exit `0` (healthy) and exit `1` (actionable issues) write the complete report to `stdout`, while invalid arguments exit `2`.**

### `run_uninstall`

Previews and cleans up PDD-managed skill folders, PDD MCP server entries, managed runtime-client cache, local PDD state directories, and legacy shell auto-switch blocks. **Unrelated user skills, other MCP servers, developer Git checkouts, personal `~/.claude` or `~/.codex` data, and repository files are never touched.**

The managed runtime-client cache includes every embedded runner asset, including `hosted-context.mjs`. The cleanup preserves unrelated files inside the runner cache.

When `dry_run` is `true`, it returns the full [UninstallPlan](../../contracts/setup.md#uninstallplan) without modifying or deleting anything. In terminal output (including `--dry-run`), cache, runner, and state directories summarize by directory path, file count (plus runner directory count for hashed runner caches), and total size by default so previews stay scannable; passing `--verbose` expands the full per-file listing.

It says no when:

- reading or deleting a managed path fails with a filesystem error → `io_error`

For example: Sam runs `pdd uninstall --dry-run`. She sees the exact PDD skill folders and MCP blocks slated for removal, her own custom skill in `~/.codex/skills/my-helper` is listed as skipped, and zero files change on disk.
