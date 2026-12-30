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
| `runPdd` | [CliInvocation](../../contracts/cli.md#cliinvocation) | [CliOutput](../../contracts/cli.md#clioutput) | — | `argument-parser.parseArgv`, `command-catalog.public_help_text`, `interpreter-version.runDetailedVersion`, `package.readVersion`, `skills.findSkills`, `diagnostics.pathDiagnostic`, `setup.setupSkills`, `setup.setupProject`, `setup.setupAgentMcp`, `dispatch.prove`, `dispatch.startRun`, `dispatch.requestUptake`, `agents.checkWorkflowAgents`, `agents.detectHerdr`, `agents.autopilotProfile` |
| `renderHelp` | `{ prefix?: text[], packageRoot?: text, topic?: text, showAll?: bool }` | `{ text: text }` | — | `command-catalog.public_help_text` |
| `resolveProjectEntry` | `{ pdd_json_text?: text, existing_paths?: text[] }` | `{ present: bool, valid: bool, entry?: text, error?: text }` | — | — |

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
- `agents.detectHerdr` returns `{ installed: bool, attached: bool }`.
- `agents.autopilotProfile` returns `{ ok: bool, mode: text, reviewer_cli: text, state_root: text, runner: text, error?: text }`.

## Dependencies

- [Local argument parser](argument-parser.prompt.md)
- [Local command catalog](command-catalog.prompt.md)
- [Detailed interpreter version](interpreter-version.prompt.md)
- [Local proof decisions](live-local.prompt.md)
- [Local proof connections and approvals](live-local-access.prompt.md)
- [Local proof integrity](live-local-integrity.prompt.md)
- [CliInvocation](../../contracts/cli.md#cliinvocation)
- [CliOutput](../../contracts/cli.md#clioutput)
- [CliConfig](../../contracts/cli.md#cliconfig)
- [HelpTopic](../../contracts/cli.md#helptopic)
- [InterpreterVersionInfo](../../contracts/cli.md#interpreterversioninfo)

</details>

## Maya runs PDD in her terminal

Maya opens a terminal in her repository and runs `pdd --help`. The CLI prints the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`, `pdd update`) and points to `pdd help prompting` and `pdd help all`, with nothing on `stderr` and exit `0`. Next she runs `pdd -VV` to check her versions before filing a bug report. The CLI reads her installed CLI version, fetches the Prompt Interpreter build and supported formats once, prints them to `stdout`, and exits `0`. In an app repository whose `pdd.json` sets `"entry": "prompts/inbox.prompt.md"`, she runs bare `pdd` to open her app directly on the Prompt Interpreter, or `pdd prove` to check her branch before review. **Every line written to `stdout` or `stderr` ends with `\n`, and invalid input is stopped before any file, token, or network read occurs.**

## Running commands and checking versions

Route approved local proof on `pdd test`, `pdd prove`, Move to Code Space and `pdd .` (real local execution by default when `pdd.json` declares matching `Live-local` `proof_clauses` or malformed local declarations, or when explicit local-proof options `--dangerously-skip-permissions`, `--real <need>`, `--sandbox <os|vm>`, `--agent-sandbox`, or `--command-manifest` are passed; `--mock` opts into simulated-only runs; retired `--live-local` and contradictory `--mock` + local-proof or `--jit`/`--target code`/`--target both`/`--blind-build` combinations exit `2`) through [local proof decisions](live-local.prompt.md), route `pdd connect <need>`, `pdd auto-approve on --owner <owner>`, `pdd auto-approve off`, and `pdd approvals [--approve]` through [local proof connections and approvals](live-local-access.prompt.md), and route `--check-mutations` through [local proof integrity](live-local-integrity.prompt.md). The Move to Code Space gate needs complete live proof for selected live clauses in addition to the existing Prompt Space and user approval gates. Resolve the interactive target on `pdd .` (such as a root UI prompt in a Story-less repo) before deciding automatic local proof. `--cache-clear` and `--fresh` behave identically for local proof. Read-only and diagnostic routes (including `--single-request`), `--mock`, and projects or Story selections without matching `Live-local` clauses never launch local dependencies. Preserve existing transport and option checks before dispatch.

`pdd test --no-open` passes the request to keep the billing page closed to the hosted runner. `--no-repo-metadata` on `pdd test` and direct `pdd <PROMPT.md|STORY|.>` (including `--call` and bare `pdd` with `pdd.json` `"entry"`) opts out of `X-PDD-Repo-Slug` and `X-PDD-Project-Id` headers on hosted requests.

### `runPdd`

A person or coding agent runs `pdd` with raw command-line arguments and environment settings, and always gets back a `{ exit_code, stdout, stderr }` result with an exit code in `0..255`.

**Version checks follow two separate paths so `-V` stays strictly local while `-VV` checks the Prompt Interpreter without local noise.**

- Ordinary `--version` and `-V` read the installed package version once (exiting `1` if unreadable or blank) and print `<version>\n` alone to `stdout`. Only when `stderr` is a terminal (`stderr_is_tty`), they run conflict-only `PATH` checks (printing at most one concise hint line pointing to `pdd doctor` when multiple distinct real `pdd` binaries exist on `PATH`; zero `PATH` stderr output when piped or non-TTY). They also scan installed skills read-only for stale or retired copies and show the cached release notice fail-open, with zero token reads, zero Prompt Interpreter checks, and exit `0`.
- Detailed `-VV` (with optional `--verbose` or `--json`) reads the installed package version once, then queries the detailed interpreter version check once and returns its output and exit code unchanged. It skips local `PATH` checks, skill scans, proof commands, and run commands.

All other commands route by group after syntax checks pass:

- Machine and repository setup: `setup [--yes] [--agent LIST] [--prompt-space] [--skills-dir PATH] [--skip-repo]` (and internal `--update`) runs the 6-step guided wizard (prerequisites with install, Prompt Interpreter access check, coding agent detection and install before skills and MCP, installed-provider PDD Cloud accounts, skills/MCP/runtime-client/global Prompt Space default strictly for detected agents, and a final status of `Setup complete.` or `Setup incomplete:` followed by the remaining work or reason). `--yes` answers yes to every machine setup question with or without a terminal, and with `--yes` the setup access check only reads the current status and never submits a request. `--agent` takes `codex`, `claude`, or `agy` (comma-separated or repeated), and an unknown name exits `2` before any step runs. Setup applies the machine-wide Prompt Space notes for detected agents with `--yes` or terminal confirmation, even when Prompt Interpreter access is unavailable. Setup prints deduplicated `PATH` conflict warnings and offers `Apply repository setup? [Y/n]` only on an interactive terminal outside CI when neither `--skip-repo` nor `--update` is set. `init` adds or refreshes the managed Prompt Space block in `AGENTS.md` (and `CLAUDE.md` when present or Claude Code is detected) in place while preserving surrounding user text and leaving `.gitignore` untouched, and warns read-only on `stderr` if any global instruction file carries a stale `<!-- pdd:start -->` block (pointing to `pdd setup`). `doctor [--json]` runs read-only host and instruction-block checks (exit `0` healthy, `1` issues, `2` invalid arguments). `uninstall [--dry-run]` previews or removes PDD skills, MCP entries, and managed state.
- Offline authoring and proof: `status` (including `status --graph [--no-git]`, which prints `pdd.arch-graph.v1` JSON offline with zero targets and accepts only `--no-git` and `--json`, rejecting targets, conflicting status flags, or `--no-git` without `--graph` with exit `2`), `owner`, `draw`, `vector export`, and plain `lint` (including `--fix`, `--no-fix`, and hidden `--local` compatibility alias) make zero AI or network calls. Plain local `lint` auto-fixes safe deterministic mechanical items (`prompt-card-sync`, `trailing-newline`, unambiguous relative link path/case normalization) by default outside CI, scoped slice workers, and sparse checkouts; `--no-fix` opts out into strictly read-only local checking; `lint --fix` additionally applies prompt-prose mechanical fixes (`ui-design-link`, `relative-link-fix`) and re-runs offline lint. Reject `--fix` combined with `--no-fix`, and reject `--fix` or `--no-fix` on `--ai` or `--remote` with exit `2`. Any `lint` invocation (including `help lint`) containing `--graph` before `--` (even alongside `--no-git`, `--fix`, `--no-fix`, or other flags) is rejected first as a retired command with exit `2`, empty `stdout`, and exact `stderr` `pdd lint --graph was removed. Run pdd status --graph instead.\n`. `lint --ai` runs read-only advisory AI review after offline lint passes. `--fail-on-warning` and `--max-warnings <N>` govern reported offline warnings for both forms. Reject a missing or invalid limit and warning options on `--remote` with exit `2`. `prove` runs repository verification against the base branch. `audit --blind` runs the mechanically isolated blind-consumer oracle against public consumer deliverables only (with `--dry-run`, `--export-bundle`, live black-box `--endpoint`/`--mcp-url`/`--cli-bin` probes, `--require-repro`, and `--provider`/`--model`/`--effort` AI review), persisting non-dry-run receipts for `prove`.
- `pdd owner`, `pdd status`, `pdd lint`, and `pdd test` ignore any leftover `pdd-bindings.json` at the repository root instead of blocking the repository; ownership comes strictly from top-of-file `Prompt:` comments.
- Hosted Prompt Interpreter routes: `test`, direct execution (`pdd <PROMPT.md|STORY|.>` or bare `pdd` when `pdd.json` sets `"entry"`), `lint --remote`, `jobs`, and `mcp` reject bad flags with exit `2` before calling the Prompt Interpreter.
- Direct execution and `pdd.json` entrypoint resolution: when bare `pdd` (`argv: []`) runs in a project whose `project_entry` is absent (`present: false` or omitted), `runPdd` prints root help offline with exit `0`, empty `stderr`, and zero `dispatch.startRun` calls. When `project_entry` is `{ present: true, valid: true, entry }`, bare `pdd` (as well as `pdd .` and `pdd . --page`, excluding `pdd . --help`) calls `dispatch.startRun` with `{ target: entry, operands, options }` and returns its `{ exit_code, stdout, stderr }`. When `project_entry` is `{ present: true, valid: false, error }`, bare `pdd` and `pdd .` fail closed with `{ exit_code: 2, stdout: "", stderr: "<error>\n" }` (naming `pdd.json`, and `"entry"` for entry errors) and zero `dispatch.startRun` calls. Passing an explicit target (such as `pdd prompts/settings.prompt.md`) overrides any `pdd.json` `"entry"` and calls `dispatch.startRun` with that explicit target. When `pdd .` runs without a declared `"entry"`, it dispatches whole-project target `"."` (preferring a root UI screen prompt over internal backend or bridge Stories for interactive sessions). Direct execution accepts `--no-wait`, `--interactive`, and `--wait` (passing them to the runtime bridge; `--interactive` and `--wait` are prefix options before a `.prompt.md` file or options on a Story or `.`, and are rejected alongside `--call` with exit `2` before starting Node). Explicit help flags (`pdd --help`, `pdd -h`, `pdd help`, `pdd . --help`) always print help offline with exit `0` and zero `dispatch.startRun` calls even when `project_entry` is present or invalid.
- Headless calls and test guards: `pdd <STORY|PROMPT.md> --call <operation>` invokes one prompt operation headlessly without opening a browser or printing private hosted session URLs, validates input flags (`--input`, `--input-file`, `--stdin`), `--prompt`, and incompatible direct-execution flags locally before starting Node, rejects call-only options (`--input`, `--input-file`, `--stdin`, `--prompt`, `--json`) when `--call` is omitted, and emits strictly machine-readable JSON (`{"ok": true, ...}` or `{"ok": false, "error": ...}`) on stdout with `--json`. `pdd test --retry-unresolved` fails closed with exit `2` before starting Node or touching the network, pointing callers to `pdd test --reconcile`, `pdd test --retry`, or `pdd test --lf`. `pdd test --lf` with `--fresh` or `--cache-clear` also fails closed with exit `2` before starting Node, pointing callers to `pdd test --lf` or `pdd test --cache-clear`. `pdd test` accepts `--single-request` for bounded single-submission diagnostic checks, forwarding it to the runtime bridge independently of `--no-restart-replacement` and refusing incompatible non-new-check options (`--files`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--explain-bindings`, `--target`, `--blind-build`, `--jit`, `--screen`, `--drawing`, `--look`, `--full-page`, or `--request`) with exit `2` before starting Node. `pdd test` accepts repeatable `--step <STEP_ID>` on a single scenario or Story target (`<PATH|STORY>`) to run a diagnostic subset without editing the scenario on disk; it refuses missing or multiple targets and refuses `--step` with `--lf`, `--cache-clear`, `--fresh`, `--affected`, `--journeys`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--files`, `--explain-bindings`, `--command-manifest`, `--sandbox`, `--real`, `--dangerously-skip-permissions`, `--agent-sandbox`, `--target`, `--blind-build`, `--jit`, `--screen`, or `--request` with exit `2` before starting Node. `pdd mcp` refuses an interactive terminal with exit `2` so terminals never hang. `test --target code`, `test --target both`, `test --blind-build`, `test --jit`, and `jit status|compile|invalidate` reject bad options with exit `2` before running.
- A person can set the comparison branch with `pdd test --affected --base REF` or add `--files` to preview the selection locally. For example, `pdd test --affected --base origin/release --files --json` compares against the shared ancestor of `HEAD` and `origin/release`, including local edits. It keeps the dry run's JSON fields and sends `0 AI calls`. A missing, unresolved, or unrelated explicit `--base` ref exits `2` before starting Node or calling the service. Using `--base` without `--affected` also exits `2`. When `--base` is omitted and `HEAD` is explicitly detected as unborn (zero commits yet), `--affected` (including `--affected --files`) falls back conservatively to all discovered Stories with an explicit `fallback_reason` carried through both preview and JSON execution output; real Git diff failures on established repositories are preserved as errors. `pdd test --stale [--files] [--target code|both] [PATH|STORY...] [--json]` validates every operand and flag combination (rejecting local-proof options and `--scenario-only`, exiting `2` on any unknown or untested Story), counts untested Stories as outstanding, expands stale prompts to all required sibling Stories, enforces Code-Space blocker checks before any early exit, delegates execution through the regular dispatcher from the repo root with preserved fixture exclusion, and reports proved versus outstanding Story counts in both preview and JSON execution output.
- For `pdd test --affected` with or without `--files`, a selected indexed `fixture.lookup` case missing `call_index` exits `4` before upload. Show `invalid-simulation-binding`, the missing field path and repair advice in text and JSON. Ignore omissions outside the affected selection.
- With no explicit paths, `pdd draw` scans the Git worktree root or the current directory outside Git, skipping hidden, fixture, and build folders. Explicit paths are relative to the caller's directory. Ignored-card warnings go to `stderr`, including when `--json` is requested. In plain text mode, `pdd draw --check` prints a concise summary and only stale, missing, orphan, or failed cards by default, and write mode prints written or failed cards plus a concise `Draw OK` summary; passing `--verbose` prints the full 10-column SVG layout-telemetry table and per-file skip lines.
- Bare `pdd vector` prints focused `pdd vector --help` and exits `0`, matching bare `pdd jit`. `pdd uninstall [--dry-run] [--verbose]` summarizes cache, runner, and state directories by path, file count, and total size by default, and lists every individual file only with `--verbose`.
- Autopilot, accounts, telemetry, and wrappers: `pdd autopilot` prints an offline guide for `/autopilot`, Herdr Mission-Control, and metrics. `pdd autopilot check-policy`, `pdd autopilot verify-receipt`, and `pdd autopilot ship-check` exit `0` on success, `1` on refusal, and `2` on invalid arguments. `pdd autopilot preflight` reclaims retired worker worktrees, holds optional kernel lease locks and deadlines, and checks the destination before any worker starts. `pdd autopilot watch` runs the level-triggered 24/7 reconciler (`--once`, `--shadow`, `--install`, `--uninstall`, `--max-concurrent`, `--draft-only`). `pdd install herdr` installs Herdr Mission-Control. `pdd telemetry [status|on|off] [--json]` manages the coding-agent timing sync opt-out in `~/.pdd/telemetry.json` and syncs account-level preferences with PDD Cloud when signed in. Tool wrappers (`codex`, `claude`, `agy`), `accounts`, `metrics`, `update` (and quiet alias `upgrade`), and `request-access` return exit codes in `0..255`.
- Quiet maintenance: on normal non-JSON, non-discovery, non-setup/init/status/doctor/update/autopilot/tool runs, the CLI runs once-per-version user skill sync and refreshes stale existing global `<!-- pdd:start -->` instruction blocks fail-open (never creating new global files, never editing text outside the markers, and never writing to repository files), prints any updated skill/instruction notice or CLI-older version-skew warnings (`pdd update`) to `stderr` only when `stderr` is a terminal, and may print the 24-hour cached release notice to `stderr` without changing `stdout` or the exit code.

Both account list forms with `--verify` skip the one-time shell auto-switch cleanup. Verification leaves the local account state and shell startup files alone.

**Autopilot reads the operator's profile before it selects a runner or opens a run store.** `pdd autopilot --json` exits `0` with empty stderr for a valid profile. The guide retains `mode: "skill"` and reports the resolved `profile_mode`, `state_root`, and `reviewer_cli`. A nonempty `PDD_AUTOPILOT_PROFILE` names the only file to read. A relative file path is relative to the invocation directory. Otherwise use `~/.config/pdd-autopilot/profile.md`. If that default file is absent, use `mode: "observe"`, `reviewer_cli: "none"`, `runner: "auto"`, and the `pdd-autopilot` directory under absolute `XDG_STATE_HOME` or `~/.local/state`. These settings apply individually to omitted fields. The profile accepts flat `key: value` lines or Markdown with a leading frontmatter block. Known fields may use single or double quotes or an inline comment outside the value. The profile also accepts optional `draft_pr_only` (`true`/`false`) and `repo_aliases` (alias-to-repo map kept outside Git). Unknown keys, duplicate fields, unreadable files, and invalid values return JSON with `"code": "invalid_profile"` on stdout and exit `1` without choosing a runner. The profile's `state_root` is an absolute path or begins with `~/`. The CLI treats it as data and creates no files. The guide never loads a profile from repository policy.

The guide reports `herdr_detected` for an executable on `PATH` or in `~/.local/bin`, and `herdr_session_active` only when the caller is attached to a reachable local Herdr session. A profile selecting `exec` or `subagents` chooses that `active_runner`. Otherwise, an installed executable with a live attachment selects `active_runner: "herdr"`. An absent executable or unavailable attachment selects `active_runner: "subagents"` with empty stderr and starts no server. An installed executable alone is never enough to select Herdr.

When `argument-parser.parseArgv` rejects invalid syntax, an unknown command, an unknown option, bad option values or duplicate flags, missing operands, bad version flags, or a removed command word, `runPdd` does not raise a structured error object. It catches the refusal and returns a normal `{ exit_code: 2, stdout: "", stderr: "<message>\n" }` result preserving `argument-parser.parseArgv`'s exact subcommand-specific guidance line (naming the offending flag or value, valid choices such as `auto, light, dark` for `draw --theme` or bounds such as `1..120` for `test --timeout`, and `Run pdd <subcommand> --help.` rather than a generic `pdd --help` fallback), with empty `stdout` and zero calls to any file, skill, diagnostic, credential, dispatch, or Prompt Interpreter port.

For example: `pdd statis` returns `{ exit_code: 2, stdout: "", stderr: "Unknown command \"statis\". Run pdd --help to see the commands.\n" }`, and `pdd help statis` returns `{ exit_code: 2, stdout: "", stderr: "Unknown help command \"statis\". Run pdd --help to see the commands.\n" }`. `pdd test --bogus` returns `exit_code: 2` and `stdout: ""`, naming `--bogus` on `stderr` without saying `Unknown command`. `pdd prompting` returns `exit_code: 2` and `stdout: ""`, naming `Unknown command` and `prompting` on `stderr`. `-VV extra`, `-VVV`, and `--version -VV` each return `exit_code: 2` and `stdout: ""`, mention `pdd --help` on `stderr`, and make zero external or interpreter calls.

## Printing help offline

### `renderHelp`

A person asks for root help, focused command help, `help all`, or `help prompting`, and gets plain text formatted from the shared command catalog with exit `0` and empty `stderr`.

**Help is strictly offline and read-only, wrapping focused pages within `80` columns and never printing raw local install paths in root help.**

- Root help (`pdd --help`, `pdd -h`, `-help`, `pdd help`, and bare `pdd` when `pdd.json` omits `"entry"`) prints the heading, usage line, Quick start, everyday command groups naming `Prompt Interpreter` for `pdd test` and `pdd <PROMPT.md|STORY|.>` (noting bare `pdd` uses `pdd.json` `"entry"` when set), the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`, `pdd update`), and pointers to `pdd help prompting` and `pdd help all` without including `/skills/pdd/SKILL.md`, `pdd run`, or `pdd migrate`.
- `pdd help prompting` prints the 6-step guide naming `prompts/NAME.prompt.md`, `## Dependencies`, `user_stories/STORY.md`, `Acceptance criteria`, `tests/STORY.json`, `pdd lint`, `pdd lint --ai`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, and `pdd prove`, and fills in the installed full paths ending in `/skills/pdd/SKILL.md` and `/skills/pdd/references/prompting.md` without reading disk. It shows the named criterion `**done-task**` and its matching `"done-task"` check group.
- Focused command help omits the root footer, and `--all` reveals hidden and advanced forms:
  - `pdd update --help` and `pdd upgrade --help` show `pdd update` and `cargo install --locked --git https://github.com/promptdriven/pdd`.
  - `pdd test --help` lists `pdd test [STORY...]`, `pdd test --target code`, `pdd test --files`, `pdd test --read`, `pdd test --screen`, `--step ID`, an `Examples:` section with `pdd test place-order --fresh`, `Prompt Interpreter`, and `pdd test --help --all`.
  - `pdd status --help` lists `pdd status --graph [--no-git]` alongside `--files`, `--slices`, and `--changed`; `pdd lint --help` lists `pdd lint [TARGET...]`, `pdd lint --ai`, `--fail-on-warning`, and `--max-warnings <N>` (without `pdd lint --graph`); `pdd lint --help --all` states that `pdd lint --remote` runs hosted `Prompt Interpreter` cross-prompt lint with `0 AI calls`.
  - `pdd draw --help` shows `Usage: pdd draw` and `--check`; `pdd prove --help` shows `Usage: pdd prove`, `--base REF`, `--isolated`, and `pdd prove contrast`; `pdd metrics --help` shows `Usage: pdd metrics` with an `Options:` section including `--tz` and `--day-start` (defaulting to `9am-9am PT`). Both contrast forms reject verify-only flags with exit `2`.
  - `pdd . --help` shows `pdd [options] <PROMPT.md|STORY|.> [args...]`, bare `pdd` resolving `pdd.json` `"entry"`, `Prompt Interpreter`, `gh sign-in`, `--serve [PORT]`, `--call OP`, and `--no-wait` (mentioning `--interactive`/`--wait`), with full `--call` options under `pdd . --help --all`.

For example: requesting the `prompting` topic under install folder `/opt/pdd` prints `/opt/pdd/skills/pdd/SKILL.md` and `/opt/pdd/skills/pdd/references/prompting.md`, while root help omits `/skills/pdd/SKILL.md`.

## Resolving the project entrypoint

### `resolveProjectEntry`

Reads the optional top-level `"entry"` field from root `pdd.json` text and checks that it points to a safe, existing `.prompt.md` or `user_stories/*.md` target inside the repository.

**A malformed `pdd.json` or an unsafe, unsupported, or missing `"entry"` always fails closed with `valid: false` instead of guessing another target.**

Check these rules from top to bottom and stop at the first failure:

| # | Condition | Result |
|---|---|---|
| 1 | `pdd_json_text` is missing, `null`, or blank | `{ present: false, valid: true }` |
| 2 | `pdd_json_text` is invalid JSON or does not parse to a JSON object | `{ present: true, valid: false, error: "Invalid pdd.json: expected a valid JSON object." }` |
| 3 | Top-level `"entry"` key is absent or `null` | `{ present: false, valid: true }` |
| 4 | `"entry"` is not a non-blank string after trimming | `{ present: true, valid: false, error: "Invalid pdd.json \"entry\": expected a non-blank repo-relative .prompt.md or user_stories/*.md path." }` |
| 5 | Normalized path (trimming whitespace and stripping one leading `./`) contains `\`, NUL or control characters, starts with `/` or a Windows drive prefix (`C:`), or has any `..` segment | `{ present: true, valid: false, error: "Invalid pdd.json \"entry\": path must stay inside the repository without traversal or backslashes." }` |
| 6 | Normalized path neither ends with `.prompt.md` (with a non-blank stem) nor matches `user_stories/<path>.md` (with a non-blank stem) | `{ present: true, valid: false, error: "Invalid pdd.json \"entry\": target must be a .prompt.md prompt or user_stories/*.md Story." }` |
| 7 | `existing_paths` is provided and does not include the normalized path | `{ present: true, valid: false, error: "Invalid pdd.json \"entry\": target file \"<normalized>\" was not found." }` |
| 8 | Otherwise | `{ present: true, valid: true, entry: "<normalized>" }` |

For example: `pdd_json_text` of `{"entry": "./prompts/phone/inbox.prompt.md"}` with `existing_paths: ["prompts/phone/inbox.prompt.md"]` returns `{ present: true, valid: true, entry: "prompts/phone/inbox.prompt.md" }`, while `{"entry": "../secrets.prompt.md"}` returns `{ present: true, valid: false, error: ... }`.
