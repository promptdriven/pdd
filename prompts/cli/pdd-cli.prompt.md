# Local authoring-kit CLI

Parses `pdd` command arguments, prints help and version information, and routes every local authoring, setup, lint, draw, proof, account, metrics, installer, and Prompt Interpreter command.

Every developer and coding agent enters PDD through this single command boundary. Checking syntax before touching files or credentials stops typos and retired names from causing accidental side effects, while keeping help and version checks instant and safe.

**In short**
- Starts when a person or coding agent runs `pdd` with any command, flag, or prompt target.
- Limits: focused help wraps within `80` columns, command exit codes stay in `0..255`, and interactive `pdd mcp` is refused on a TTY with exit `2`.
- When it says no: invalid syntax, unknown commands, or unknown options print one error line to `stderr`, leave `stdout` empty, exit `2`, and call zero external ports.

![Inputs, outputs and dependencies of cli/pdd-cli](pdd-cli.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `runPdd` | [CliInvocation](../../contracts/cli.md#cliinvocation) | [CliOutput](../../contracts/cli.md#clioutput) | `command_input_error` | `argument-parser.parseArgv`, `command-catalog.public_help_text`, `interpreter-version.runDetailedVersion`, `package.readVersion`, `skills.findSkills`, `diagnostics.pathDiagnostic`, `setup.setupSkills`, `setup.setupProject`, `setup.setupAgentMcp`, `dispatch.prove`, `dispatch.startRun`, `dispatch.requestUptake`, `agents.checkWorkflowAgents` |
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

## One CLI run with Maya

Maya opens a terminal in her repository and runs `pdd --help`. The CLI parses her arguments with zero side effects, prints the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd run`, `pdd prove`, `pdd update`) and pointers to `pdd help prompting` and `pdd help all` with nothing on `stderr`, and exits `0`. Next she runs `pdd -VV` to inspect her build. The CLI reads her local version (`0.1.28`), asks `interpreter-version.runDetailedVersion` once for the Prompt Interpreter build SHA and supported formats, prints them to `stdout`, and exits `0`. Finally she runs `pdd prove`, which delegates to `dispatch.prove` and returns its exit code cleanly.

## Parsing before side effects and version modes

**Arguments are always parsed by `argument-parser.parseArgv` before reading skills, probing `PATH`, reading tokens, or touching files.**

Every line written to `stdout` or `stderr` ends with `\n`. When `parseArgv` fails with `command_input_error` (for an unknown command, unknown option, invalid version syntax, or retired command word), `runPdd` writes the single error line to `stderr`, leaves `stdout` empty, exits `2`, and invokes zero external ports.

For example: `pdd statis` writes `Unknown command "statis". Run pdd --help to see the commands.\n` to `stderr` with exit `2`; `pdd test --bogus` names `--bogus` on `stderr` without saying `Unknown command` and exits `2`; `pdd prompting` prints a line with `Unknown command` and `prompting` on `stderr` and exits `2`; `-VV extra`, `-VVV`, and `--version -VV` all mention `pdd --help` on `stderr`, exit `2`, and call zero ports and zero `interpreter-version` lookups.

### `runPdd`

**Executes one complete `pdd` invocation from raw arguments and environment through parsing, version or help output, or route dispatch, returning `{ exit_code, stdout, stderr }`.**

Version flags follow two strictly separate paths:

- Ordinary `--version` and `-V` read the package version once via `package.readVersion({ packageRoot })` (exiting `1` if unreadable or blank), print `<version>\n` alone to `stdout`, and then run conflict-only `diagnostics.pathDiagnostic({ packageRoot, cwd, env, mode: "version" })`, read-only `skills.findSkills({ packageRoot, cwd, home })` (printing stale or retired skill warnings to `stderr`), and the cached release notice fail-open with zero token reads, zero `interpreter-version` calls, and exit `0`.
- Detailed `-VV` (with optional `--verbose` or `--json`) reads the package version once via `package.readVersion({ packageRoot })`, then calls `interpreter-version.runDetailedVersion({ version, env, verbose, json })` once and returns its `{ exit_code, stdout, stderr }` unchanged without calling `skills.findSkills`, `diagnostics.pathDiagnostic`, `dispatch.prove`, or `dispatch.startRun`.

Machine setup, authoring, hosted Prompt Interpreter, and ecosystem routes dispatch as follows:

- `setup [--yes] [--skills-dir PATH] [--skip-repo]` (and internal `--update`) checks prerequisites and non-blocking `gh` sign-in, runs `setup.setupSkills` and `setup.setupAgentMcp` (`--yes` applies only to MCP registration), prints deduplicated `PATH` conflict warnings, and offers `Apply repository setup? [Y/n]` only on interactive TTYs outside CI when neither `--skip-repo` nor `--update` is set.
- `init` calls `setup.setupProject` to add or refresh the 4-line Prompt Space block in `AGENTS.md` (and `CLAUDE.md` when present or Claude Code is detected) without editing `.gitignore`.
- `doctor [--json]` runs read-only host checks (exit `0` healthy, `1` issues, `2` invalid args). `uninstall [--dry-run]` previews or removes PDD skills, MCP entries, and managed state.
- Offline authoring routes (`status`, `owner`, `draw`, `vector export`, plain `lint`, and `lint --graph`) make zero AI or network calls. `lint --ai` runs advisory read-only AI review. `prove` delegates to `dispatch.prove`.
- Hosted Prompt Interpreter routes (`test`, `run` or direct `<PROMPT.md|STORY|.>`, `lint --remote`, `jobs`, `mcp`) validate flags fail-closed with exit `2` before calling the managed runtime client. `pdd mcp` refuses an interactive TTY with exit `2` so terminals never hang. `test --target code`, `test --target both`, `test --blind-build`, and opt-in `test --jit` or `jit status|compile|invalidate` validate route-specific options fail-closed with exit `2` before running.
- `pdd autopilot` runs as a lean offline pointer directing people to the interactive `/autopilot` skill, `pdd install herdr` for unattended multi-repo Mission-Control, and `pdd metrics`. `pdd install herdr` installs optional Herdr Mission-Control.
- Tool wrappers (`codex`, `claude`, `agy`), `accounts`, `metrics`, `update` (and alias `upgrade`), and `request-access` dispatch cleanly with exit codes in `0..255`.
- On normal interactive non-JSON, non-discovery, non-setup/init/status/doctor/update/autopilot/tool commands, `runPdd` runs once-per-version marker-owned user skill sync fail-open and optionally writes the 24-hour cached release notice to `stderr` without changing `stdout` or `exit_code`.

It says no when:

- `argument-parser.parseArgv` rejects syntax, an unknown command, an unknown option, or a retired command → `command_input_error` (exit `2`, empty `stdout`, zero port calls)

### `renderHelp`

**Formats root help, focused command help, `help all`, or `help prompting` from `command-catalog.public_help_text` without reading files or calling the network, always exiting `0` with empty `stderr`.**

- Bare `pdd`, `pdd --help`, `pdd -h`, `-help`, and `pdd help` print the catalog heading, usage line, Quick start, everyday command groups naming `Prompt Interpreter` for `pdd test` and `pdd run <PROMPT.md|STORY|.>`, the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd run`, `pdd prove`, `pdd update`), and pointers to `pdd help prompting` and `pdd help all` without dumping local install paths such as `/skills/pdd/SKILL.md`.
- `pdd help prompting` prints the 6-step guide naming `prompts/NAME.prompt.md`, `## Dependencies`, `user_stories/STORY.md`, `Acceptance criteria`, `tests/STORY.json`, `pdd lint`, `pdd lint --ai`, `pdd test`, `pdd run`, and `pdd prove`, and substitutes `packageRoot` into the full paths for `/skills/pdd/SKILL.md` and `/skills/pdd/references/prompting.md` without reading disk.
- Focused help wraps forms and descriptions within `80` columns without the root footer, and `--all` adds hidden and advanced forms:
  - `pdd update --help` and `pdd upgrade --help` show `pdd update` and `cargo install --locked --git https://github.com/promptdriven/pdd`.
  - `pdd test --help` lists `pdd test [STORY...]`, `pdd test --target code`, `pdd test --files`, `pdd test --read`, `pdd test --screen`, `Prompt Interpreter`, and `pdd test --help --all`.
  - `pdd lint --help` lists `pdd lint [TARGET...]`, `pdd lint --ai`, and `pdd lint --graph`; `pdd lint --help --all` states that `pdd lint --remote` runs hosted `Prompt Interpreter` cross-prompt lint with `0 AI calls`.
  - `pdd draw --help` shows `Usage: pdd draw` and `--check`; `pdd prove --help` shows `Usage: pdd prove` and `--base REF`.
  - `pdd run --help` and `pdd . --help` show `pdd run [options] <PROMPT.md|STORY|.> [args...]`, `Prompt Interpreter`, and `gh sign-in`.

For example: calling `renderHelp({ topic: "prompting", packageRoot: "/opt/pdd" })` includes `/opt/pdd/skills/pdd/SKILL.md` and `/opt/pdd/skills/pdd/references/prompting.md`, while `renderHelp({})` omits `/skills/pdd/SKILL.md`.
