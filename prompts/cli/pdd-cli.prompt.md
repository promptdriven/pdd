# PDD command line

Parses `pdd` terminal commands, prints help and version details, and routes each command to the right local or Prompt Interpreter workflow.

Every person and coding agent enters PDD through this single command line. Checking syntax before touching files, `PATH`, or credentials stops typos and removed commands from causing unwanted side effects, while keeping help and version checks fast and safe.

**In short**
- Starts when a person or coding agent runs `pdd` with any command, flag, or prompt target.
- Limits: focused help wraps within `80` columns, exit codes stay in `0..255`, and `pdd mcp` refuses an interactive terminal with exit `2`.
- When it says no: bad syntax, unknown commands, or unknown options print one line to `stderr`, leave `stdout` empty, exit `2`, and touch nothing outside.

![Inputs, outputs and dependencies of cli/pdd-cli](../../.pdd/cards/cli/pdd-cli.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `runPdd` | [CliInvocation](../../contracts/cli.md#cliinvocation) | [CliOutput](../../contracts/cli.md#clioutput) | — | `argument-parser.parseArgv`, `command-catalog.public_help_text`, `interpreter-version.runDetailedVersion`, `package.readVersion`, `skills.findSkills`, `diagnostics.pathDiagnostic`, `setup.setupSkills`, `setup.setupProject`, `setup.setupAgentMcp`, `dispatch.prove`, `dispatch.startRun`, `dispatch.requestUptake`, `agents.checkWorkflowAgents` |
| `renderHelp` | `{ prefix?: text[], packageRoot?: text, topic?: text, showAll?: bool }` | `{ text: text }` | — | `command-catalog.public_help_text` |

## External ports

- `package.readVersion`
- `skills.findSkills`
- `diagnostics.pathDiagnostic`
- `setup.setupSkills`
- `setup.setupProject`
- `setup.setupAgentMcp`
- `dispatch.prove`
- `dispatch.startRun`
- `dispatch.requestUptake`
- `agents.checkWorkflowAgents`

## Dependencies

- [Local argument parser](argument-parser.prompt.md)
- [Local command catalog](command-catalog.prompt.md)
- [Detailed interpreter version](interpreter-version.prompt.md)
- [CliInvocation](../../contracts/cli.md#cliinvocation)
- [CliOutput](../../contracts/cli.md#clioutput)
- [CliConfig](../../contracts/cli.md#cliconfig)
- [HelpTopic](../../contracts/cli.md#helptopic)
- [InterpreterVersionInfo](../../contracts/cli.md#interpreterversioninfo)

</details>

## Maya runs PDD in her terminal

Maya opens a terminal in her repository and runs `pdd --help`. The CLI prints the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd run`, `pdd prove`, `pdd update`) and points to `pdd help prompting` and `pdd help all`, with nothing on `stderr` and exit `0`. Next she runs `pdd -VV` to check her versions before filing a bug report. The CLI reads her installed CLI version, fetches the Prompt Interpreter build and supported formats once, prints them to `stdout`, and exits `0`. Finally she runs `pdd prove` to check her branch before review, and the CLI returns the proof result and exit code. **Every line written to `stdout` or `stderr` ends with `\n`, and invalid input is stopped before any file, token, or network read occurs.**

## Running commands and checking versions

`pdd test --no-open` passes the request to keep the billing page closed to the hosted runner. `--no-repo-metadata` on `pdd test` and `pdd run` (including `--call` and shorthand `pdd <target>`) opts out of `X-PDD-Repo-Slug` and `X-PDD-Project-Id` headers on hosted requests.

### `runPdd`

A person or coding agent runs `pdd` with raw command-line arguments and environment settings, and always gets back a `{ exit_code, stdout, stderr }` result with an exit code in `0..255`.

**Version checks follow two separate paths so `-V` stays strictly local while `-VV` checks the Prompt Interpreter without local noise.**

- Ordinary `--version` and `-V` read the installed package version once (exiting `1` if unreadable or blank) and print `<version>\n` alone to `stdout`. Only when `stderr` is a terminal (`stderr_is_tty`), they run conflict-only `PATH` checks (printing at most one concise hint line pointing to `pdd doctor` when multiple distinct real `pdd` binaries exist on `PATH`; zero `PATH` stderr output when piped or non-TTY). They also scan installed skills read-only for stale or retired copies and show the cached release notice fail-open, with zero token reads, zero Prompt Interpreter checks, and exit `0`.
- Detailed `-VV` (with optional `--verbose` or `--json`) reads the installed package version once, then queries the detailed interpreter version check once and returns its output and exit code unchanged. It skips local `PATH` checks, skill scans, proof commands, and run commands.

All other commands route by group after syntax checks pass:

- Machine and repository setup: `setup [--yes] [--agent LIST] [--prompt-space] [--skills-dir PATH] [--skip-repo]` (and internal `--update`) runs the 6-step guided wizard (prerequisites with install, Prompt Interpreter access check, coding agent detection and install before skills and MCP, installed-provider PDD Cloud accounts, skills/MCP/runtime-client/global Prompt Space default strictly for detected agents, and a final status of `Setup complete.` or `Setup incomplete:` followed by the remaining work or reason). `--yes` answers yes to every machine setup question with or without a terminal, and with `--yes` the setup access check only reads the current status and never submits a request. `--agent` takes `codex`, `claude`, or `agy` (comma-separated or repeated), and an unknown name exits `2` before any step runs. Setup applies the machine-wide Prompt Space notes for detected agents with `--yes` or terminal confirmation, even when Prompt Interpreter access is unavailable. Setup prints deduplicated `PATH` conflict warnings and offers `Apply repository setup? [Y/n]` only on an interactive terminal outside CI when neither `--skip-repo` nor `--update` is set. `init` adds or refreshes the managed Prompt Space block in `AGENTS.md` (and `CLAUDE.md` when present or Claude Code is detected) without editing `.gitignore`. `doctor [--json]` runs read-only host checks (exit `0` healthy, `1` issues, `2` invalid arguments). `uninstall [--dry-run]` previews or removes PDD skills, MCP entries, and managed state.
- Offline authoring and proof: `status`, `owner`, `migrate`, `draw`, `vector export`, plain `lint` (including `--fix` and hidden `--local` compatibility alias), and `lint --graph` make zero AI or network calls. `lint --fix` applies safe deterministic mechanical fixes and re-runs offline lint; reject `--fix` on `--graph`, `--ai`, or `--remote` with exit `2`. `lint --ai` runs read-only advisory AI review after offline lint passes. `--fail-on-warning` and `--max-warnings <N>` govern reported offline warnings for both forms. Reject a missing or invalid limit and warning options on `--graph` or `--remote` with exit `2`. `prove` runs repository verification against the base branch.
- Before normal work, `pdd owner`, `pdd status`, and `pdd test` check the project root for `pdd-bindings.json`. Its presence makes each command exit `2` with empty stdout and exactly ``This repo uses the old owner list. Run `pdd migrate` once.`` on stderr, with a trailing newline. The check applies to JSON and affected forms and happens before maintenance output, worktree changes, or network calls. Help still works.
- Hosted Prompt Interpreter routes: `test`, `run` (or shorthand `<PROMPT.md|STORY|.>`), `lint --remote`, `jobs`, and `mcp` reject bad flags with exit `2` before calling the Prompt Interpreter. `pdd run <STORY|PROMPT.md> --call <operation>` (and shorthand `pdd <STORY|PROMPT.md> --call <operation>`) invokes one prompt operation headlessly without opening a browser or printing private hosted session URLs, validates input flags (`--input`, `--input-file`, `--stdin`), `--prompt`, and incompatible run flags locally before starting Node, rejects call-only options (`--input`, `--input-file`, `--stdin`, `--prompt`, `--json`) when `--call` is omitted, and emits strictly machine-readable JSON (`{"ok": true, ...}` or `{"ok": false, "error": ...}`) on stdout with `--json`. `pdd test --retry-unresolved` fails closed with exit `2` before starting Node or touching the network, pointing callers to `pdd test --reconcile`, `pdd test --retry`, or `pdd test --lf`. `pdd test --lf` with `--fresh` or `--cache-clear` also fails closed with exit `2` before starting Node, pointing callers to `pdd test --lf` or `pdd test --cache-clear`. `pdd test` accepts repeatable `--step <STEP_ID>` on a single scenario or Story target (`<PATH|STORY>`) to run a diagnostic subset without editing the scenario on disk; it refuses missing or multiple targets and refuses `--step` with `--lf`, `--cache-clear`, `--fresh`, `--affected`, `--journeys`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--files`, `--explain-bindings`, `--live-local`, `--target`, `--blind-build`, `--jit`, `--screen`, or `--request` with exit `2` before starting Node. `pdd mcp` refuses an interactive terminal with exit `2` so terminals never hang. `test --target code`, `test --target both`, `test --blind-build`, `test --jit`, and `jit status|compile|invalidate` reject bad options with exit `2` before running.
- A person can set the comparison branch with `pdd test --affected --base REF` or add `--files` to preview the selection locally. For example, `pdd test --affected --base origin/release --files --json` compares against the shared ancestor of `HEAD` and `origin/release`, including local edits. It keeps the dry run's JSON fields and sends `0 AI calls`. A missing, unresolved, or unrelated ref exits `2` before starting Node or calling the service. Using `--base` without `--affected` also exits `2`. Omitting `--base` keeps each form's existing default.
- With no explicit paths, `pdd draw` scans the Git worktree root or the current directory outside Git, skipping hidden, fixture, and build folders. Explicit paths are relative to the caller's directory. Ignored-card warnings go to `stderr`, including when `--json` is requested. In plain text mode, `pdd draw --check` prints a concise summary and only stale, missing, orphan, or failed cards by default, and write mode prints written or failed cards plus a concise `Draw OK` summary; passing `--verbose` prints the full 10-column SVG layout-telemetry table and per-file skip lines.
- Bare `pdd vector` prints focused `pdd vector --help` and exits `0`, matching bare `pdd jit` and `pdd run`. `pdd uninstall [--dry-run] [--verbose]` summarizes cache, runner, and state directories by path, file count, and total size by default, and lists every individual file only with `--verbose`.
- Autopilot, accounts, and wrappers: `pdd autopilot` prints an offline guide and routes three stateless offline safety gates (`pdd autopilot check-policy`, `pdd autopilot verify-receipt`, and `pdd autopilot ship-check`), which exit `0` on pass, `1` on gate failure or `observe` mode refusal, and `2` on invalid arguments, alongside `/autopilot`, `pdd install herdr`, and `pdd metrics`. `pdd install herdr` installs the optional isolated Herdr cockpit. Tool wrappers (`codex`, `claude`, `agy`), `accounts`, `metrics`, `update` (and quiet alias `upgrade`), and `request-access` return exit codes in `0..255`.
- Quiet maintenance: on normal non-JSON, non-discovery, non-setup/init/status/doctor/update/autopilot/tool runs, the CLI runs once-per-version user skill sync fail-open, prints any updated skill notice or CLI-older version-skew warnings (`pdd update`) to `stderr` only when `stderr` is a terminal, and may print the 24-hour cached release notice to `stderr` without changing `stdout` or the exit code.

Both account list forms with `--verify` skip the one-time shell auto-switch cleanup. Verification leaves the local account state and shell startup files alone.

When `argument-parser.parseArgv` rejects invalid syntax, an unknown command, an unknown option, bad version flags, or a removed command word, `runPdd` does not raise a structured error object. It catches the refusal and returns a normal `{ exit_code: 2, stdout: "", stderr: "<message>\n" }` result with empty `stdout`, one newline-terminated guidance line on `stderr`, and zero calls to any file, skill, diagnostic, credential, dispatch, or Prompt Interpreter port.

For example: `pdd statis` returns `{ exit_code: 2, stdout: "", stderr: "Unknown command \"statis\". Run pdd --help to see the commands.\n" }`. `pdd test --bogus` returns `exit_code: 2` and `stdout: ""`, naming `--bogus` on `stderr` without saying `Unknown command`. `pdd prompting` returns `exit_code: 2` and `stdout: ""`, naming `Unknown command` and `prompting` on `stderr`. `-VV extra`, `-VVV`, and `--version -VV` each return `exit_code: 2` and `stdout: ""`, mention `pdd --help` on `stderr`, and make zero external or interpreter calls.

## Printing help offline

### `renderHelp`

A person asks for root help, focused command help, `help all`, or `help prompting`, and gets plain text formatted from the shared command catalog with exit `0` and empty `stderr`.

**Help is strictly offline and read-only, wrapping focused pages within `80` columns and never printing raw local install paths in root help.**

- Root help (bare `pdd`, `pdd --help`, `pdd -h`, `-help`, and `pdd help`) prints the heading, usage line, Quick start, everyday command groups naming `Prompt Interpreter` for `pdd test` and `pdd run <PROMPT.md|STORY|.>`, the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd run`, `pdd prove`, `pdd update`), and pointers to `pdd help prompting` and `pdd help all` without including `/skills/pdd/SKILL.md`.
- `pdd help prompting` prints the 6-step guide naming `prompts/NAME.prompt.md`, `## Dependencies`, `user_stories/STORY.md`, `Acceptance criteria`, `tests/STORY.json`, `pdd lint`, `pdd lint --ai`, `pdd test`, `pdd run`, and `pdd prove`, and fills in the installed full paths ending in `/skills/pdd/SKILL.md` and `/skills/pdd/references/prompting.md` without reading disk. It shows the named criterion `**done-task**` and its matching `"done-task"` check group.
- Focused command help omits the root footer, and `--all` reveals hidden and advanced forms:
  - `pdd update --help` and `pdd upgrade --help` show `pdd update` and `cargo install --locked --git https://github.com/promptdriven/pdd`.
  - `pdd test --help` lists `pdd test [STORY...]`, `pdd test --target code`, `pdd test --files`, `pdd test --read`, `pdd test --screen`, `--step ID`, `Prompt Interpreter`, and `pdd test --help --all`.
  - `pdd lint --help` lists `pdd lint [TARGET...]`, `pdd lint --ai`, `pdd lint --graph`, `--fail-on-warning`, and `--max-warnings <N>`; `pdd lint --help --all` states that `pdd lint --remote` runs hosted `Prompt Interpreter` cross-prompt lint with `0 AI calls`.
  - `pdd draw --help` shows `Usage: pdd draw` and `--check`; `pdd prove --help` shows `Usage: pdd prove`, `--base REF`, `--isolated`, and `pdd prove contrast`. Both contrast forms reject verify-only flags with exit `2`.
  - `pdd run --help` and `pdd . --help` show `pdd run [options] <PROMPT.md|STORY|.> [args...]`, `Prompt Interpreter`, `gh sign-in`, `--serve [PORT]`, and `--call OP`, with full `--call` options under `pdd run --help --all`.

For example: requesting the `prompting` topic under install folder `/opt/pdd` prints `/opt/pdd/skills/pdd/SKILL.md` and `/opt/pdd/skills/pdd/references/prompting.md`, while root help omits `/skills/pdd/SKILL.md`.
