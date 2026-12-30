# Local argument parser

Turns raw `pdd` command-line arguments into a validated execution or help plan against the command catalog with zero filesystem, Git, or network I/O.

Loose argument parsing lets typos run the wrong command, lets a trailing `--help` hide broken options, or prints unsafe terminal control characters. Strict pure parsing rejects invalid or retired commands before any side effect can happen.

**In short**
- Starts whenever a person or script invokes `pdd` with any argument array.
- Limits: zero filesystem, Git, or network I/O; never changes `argv`; every invalid or retired command exits `2`.
- When it says no: it returns `command_input_error` (exit `2`) with a clean guidance line and never echoes raw unsafe bytes.

![Inputs, outputs and dependencies of cli/argument-parser](../../.pdd/cards/cli/argument-parser.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parseArgv` | [CliInvocation](../../contracts/cli.md#cliinvocation) | `{ commandId, local, operands: text[], options, helpPrefix?, topic?, all?, showAll? }` | `command_input_error` | `command-catalog.find_route`, `command-catalog.removed_command_message` |

## Dependencies

- [Local command catalog](command-catalog.prompt.md)
- [CliCommandSpec](../../contracts/cli.md#clicommandspec)
- [CliInvocation](../../contracts/cli.md#cliinvocation)

</details>

## One command parse with Sam

Sam runs `pdd prompts/orders.prompt.md --fresh -- --verbose`. The parser checks retired commands first, finds none, and matches the direct `.prompt.md` file target. It validates `--fresh` as a direct-run option, consumes the `--` delimiter, and keeps `--verbose` verbatim as a program operand. It returns a frozen execution plan without mutating `argv` or reading a single file from disk.

## Precedence, help, and special routes

**Retired commands are refused first, and a trailing help flag never hides invalid flags or an unknown command.**

Read these routes from top to bottom. The first match decides the result:

| # | Input shape | Result |
|---|---|---|
| 1 | Non-string entry or NUL byte anywhere in `argv` | Refused with `command_input_error` (exit `2`) |
| 2 | Retired command word at index `0` or right after `help` | Refused with `command_input_error` and the single-line pointer from `removed_command_message` (exit `2`) |
| 3 | Empty `argv` when `project_entry` is omitted or `project_entry.present` is `false`, `--help`, `-h`, `-help`, `help`, `help --help`, `help all`, `--help --all`, known `<cmd> --help [--all]`, `help <cmd> [--all]`, or exact `help prompting` | Help plan (`all: true` and `showAll: true` when `all`/`--all` is given; `topic: "prompting"` for exact `help prompting`) |
| 4 | `--version`, `-V`, `-VV`, `completion`, or tool passthrough (`codex`, `claude`, `agy`) | Special route rules below |
| 5 | Explicit subcommand from the command catalog | Validated catalog execution plan |
| 6 | Direct Prompt Interpreter target (`*.prompt.md`, `.`, bare empty `argv` with configured `project_entry`, leading direct-run options, or optional `resolveTarget(word)`) | Direct execution plan |
| 7 | Anything else | Refused with `Unknown command "<sanitized>". Run pdd --help to see the commands.` (exit `2`) |

Retired command refusals (rule 2) always take priority before help (rule 3) and before subcommand option parsing (rule 5), so removed commands never run, never print help, and never report unknown options. `lint` (including right after `help`, as in `help lint --graph`) with `--graph` anywhere before `--` (even with other flags like `--no-git`, `--fix`, or `--no-fix` before or after `--graph`) refuses with the exact message `pdd lint --graph was removed. Run pdd status --graph instead.`; `files` refuses with `pdd files was removed. Run pdd status --files instead.`; other removed catalog words (`workflow`, `approve`, `graph`, `autopilot graph`, `contracts`, `product`, `product contracts`, `accounts codex`, `accounts sync`, or `accounts auto`) return their single-line catalog pointer to current commands (`/pdd`, `/autopilot`, `pdd status`, `pdd lint`, `pdd prove`, `pdd-codex`, or `pdd-claude`). Unrecognized words such as `check`, `try`, `sim`, `simulate`, and `run` are not retired aliases and fall through to the standard unknown-command error (`Unknown command "<sanitized>". Run pdd --help to see the commands.` or `Unknown help command "<sanitized>". Run pdd --help to see the commands.`).

For example: Sam runs `pdd help workflow`; rule 2 fires before rule 3, so it refuses with `pdd workflow was removed.` guidance instead of printing help, whereas `pdd check` and `pdd help try` fall through as unknown commands without mentioning "was removed".

Special route rules:

- Help topics: any extra token after `pdd help prompting` exits `2`, and bare `pdd prompting` refuses with `Unknown command "prompting". Run pdd --help to see the commands.` An unknown command after `pdd help` refuses with `Unknown help command "<sanitized>". Run pdd --help to see the commands.` (exit `2`). Known command or group help accepts `--all` in either order (for example `pdd test --help --all`, `pdd help test --all`, and `pdd . --help --all`); always look up commands and prefixes (including `metrics`, `jit`, `completion`, `vector`, `accounts`, and `install herdr`) through `command-catalog.find_route` before refusing a command as unknown. Bare `pdd jit` and bare `pdd vector` return focused help for their namespace (`helpPrefix: ["jit"]` or `["vector"]`) with exit `0`.
- Version and completion: `--version` and quiet `-V` reject any extra flag or operand with a single-line error pointing to `pdd --help`. Detailed `-VV` accepts only optional `--verbose` and `--json`. `completion` accepts only `bash` or `zsh`.
- Tool passthrough: `codex`, `claude`, and `agy` keep their entire trailing argument list verbatim (including `--`, `--account=LABEL`, help or version flags, and empty strings), while `pdd help <tool>` still shows catalog help.
- Direct Prompt Interpreter targets match in order: (1) a `*.prompt.md` file with a non-blank stem not starting with `-` (leading PDD options validated; after the file, one `--` passes remaining tokens verbatim—including `--help` and `-h`—else a trailing `-h`, `--help`, or `-help` optionally paired with `--all` when all preceding post-file tokens are valid direct-run options returns focused direct-run help `helpPrefix: ["."]` with zero runtime dispatch, else valid trailing interactive options—and headless `--call` options when `--call` is present—merge when zero extra positionals appear, else trailing tokens stay verbatim as operands); (2) whole-project `.` normalized to empty `operands` (`pdd . --help` returns focused direct-run help); (3) bare empty `argv` when `project_entry.present` is `true` in the invocation (producing a direct execution plan targeting the configured entry); (4) leading valid direct-run options (`--fresh`, `--cli`, `--shell`, `--page`, `--serve`, `--call`, `--stop`, `--save-last`, `--mock`, `--command-manifest`, `--allow-live-writes`, `--dangerously-skip-permissions`, `--real`, `--sandbox`, `--agent-sandbox`, `--no-wait`, `--interactive`, `--wait`) with an optional target operand (note `--interactive` and `--wait` are accepted before a `*.prompt.md` file or on `.`/Story targets, while trailing `--interactive` or `--wait` after a `*.prompt.md` file stays verbatim in program operands); on agent wrappers (`codex`, `claude`, `agy`), leading `--agent-sandbox` is intercepted alongside `--account` and `--pdd-help` before forwarding remaining tokens; (5) an optional pure `resolveTarget(word)` callback returning `{ kind: "prompt" | "story", operand }` (where resolved prompt and Story targets also return focused direct-run help for `-h`/`--help` before `--`, forwarding `--help` to the program only after `--`).
- After a `*.prompt.md` file, a removed `--agent NAME`, `--app-map PATH`, or `--live-local`, a `--serve` port that is negative, has a leading zero, or is above `65535`, a duplicate or missing-value `--host-mode` or `--surfaces`, an invalid `--host-mode` value outside `mcp-app`, `web`, or `embed`, or a malformed `--surfaces` CSV containing an empty, blank, or non-identifier item says no with exit `2` before falling back to program operands when the tail starts with or consists of interactive options (missing option values followed by another `-` flag refuse as missing without echoing the following flag's value, so tokens such as `--serve-token=...` are never printed to stderr). Explicit `--` passthrough and genuine program words before any managed option (such as `pdd prompts/calc.prompt.md add --host-mode foo`) or trailing `--mock` after a `*.prompt.md` file keep the tail verbatim as program operands (use leading `pdd --mock prompts/app.prompt.md`, `pdd <STORY> --mock`, or `pdd . --mock` for PDD's `--mock` flag). For example: `pdd prompts/app.prompt.md --agent codex`, `pdd prompts/app.prompt.md --live-local`, `pdd prompts/app.prompt.md --serve -1`, `pdd prompts/app.prompt.md --serve --host-mode bogus`, `pdd prompts/app.prompt.md --serve --host-mode web --host-mode embed`, and `pdd prompts/app.prompt.md --serve --surfaces player,` exit `2`, while `pdd prompts/calc.prompt.md add --agent codex` passes `add`, `--agent`, and `codex` to the program, and `pdd prompts/app.prompt.md --mock` passes `--mock` to the program.

## Validating options and building the plan

### `parseArgv`

Parses `argv` against the catalog and returns a frozen `{ commandId, local, operands, options }` plan (plus `helpPrefix`, `topic`, `all`, and `showAll` on help plans), or fails with `command_input_error` (exit `2`).

**Every option value is checked against its exact catalog type, `--option=value` splits before option lookup outside `--` passthrough, and control characters in unknown commands or values are replaced with spaces before printing.**

Inline `--option=value` syntax is supported globally across all non-passthrough routes before option lookup (preserving `--` passthrough verbatim and keeping any `=` inside the value):

- Value-taking options (`text`, `text-list`, `integer`, `optional-integer`, `optional-text`, `uuid`, `uuid-or-batch`, `value`) accept both `--opt value` and `--opt=value` (for example `--timeout=5`, `--max-warnings=0`, `--theme=dark`, `--base=main`, `--from=HEAD~1`, `--step=s1`, and `--call=render`).
- Passing `=value` on a boolean flag (for example `--json=true`) fails with exit `2`, naming the flag and `pdd <cmd> --help`.
- Passing an empty `--opt=` for a non-blank text, optional-text, integer, or choice option fails with exit `2`, naming the option and `pdd <cmd> --help`.

Catalog option types:

- `text`: non-blank, preserving exact bytes; collects into an array when `repeat: true`.
- `text-list`: list of non-blank text values; for `--surfaces`, a non-empty comma-separated list whose trimmed items each match `^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$` (rejecting empty strings, option-shaped `--...` tokens, and blank items such as `"player,"`, `",player"`, or `"player, ,viewer"` with exit `2`).
- `integer`: whole number with no sign and no leading zero inside `min..max`; `optional-integer` accepts `min..max` with no leading zero (including `0`, such as `--serve 0` or `--serve=0`) or records a flag when omitted, and `optional-text` allows omission.
- `uuid`: standard UUID; `uuid-or-batch` accepts a UUID or `YYYYMMDD-HHMMSS-xxxx`.
- `value`: must match one of the option's exact `choices`.
- `issue`: positive integer, `owner/repo#N`, or a GitHub issue URL.

For example: Sam passes `--max-calls 010` where `max-calls` is an `integer` option; because `010` has a leading zero, `parseArgv` says no with `command_input_error` and exit `2`.

Every refusal returns one clean, actionable line on `stderr` with exit `2` (never a generic fallback when the offending item is known):

- Missing required operand (such as `pdd owner`, `pdd accounts show`, or `pdd completion`): names the missing operand, usage or valid choices, and `Run pdd <subcommand> --help.`
- Invalid enum choice, out-of-range or non-integer number, leading-zero integer, or invalid UUID/batch (such as `pdd draw --theme sepia`, `pdd test --timeout abc`, or `pdd test --timeout 999`): names the offending option, the exact comma-separated valid choices from the catalog (such as `auto, light, dark`) or `min..max` bounds (such as `1..120`), and `Run pdd <subcommand> --help.`
- Duplicate non-repeatable flag (such as `pdd lint --diff --diff`): names the duplicated option and `Run pdd <subcommand> --help.`
- Unknown subcommand under a namespace or parent command (such as `pdd vector bogus` or `pdd jit bogus`): names the unknown subcommand, lists valid subcommands, and `Run pdd <parent> --help.` (For `pdd accounts`, a single non-subcommand positional token maps to optional single-seat lookup `pdd accounts <LABEL>`, while reserved subcommand names dispatch to their subcommand (or fail closed with exit `2` in option-first forms such as `pdd accounts --fresh status`) and retired commands always fail closed first.)
- Unexpected extra operand or unknown option: names the offending token and `Run pdd <subcommand> --help.` (or `Run pdd --help.` for version flags).
- `pdd test --bind-criteria` exits `2` before dispatch and explains `--bind-criteria was removed. Use named Story criteria instead.`
- `--live-local` on `pdd test`, `pdd <PROMPT.md|STORY|.>`, or `pdd prove` exits `2` before dispatch and explains `--live-local was removed. Real local execution is now the default when pdd.json declares local needs; pass --mock for simulated-only runs.`

It says no when:

- `argv` contains a non-string entry, a NUL byte, a retired command, an unknown command, an unknown option, an unexpected `=value` on a flag, a duplicate non-repeating option, a bad or missing typed value, an unknown subcommand, or missing or extra operands → `command_input_error`

`pdd autopilot preflight` accepts a child command only after the explicit `--` separator. A positional argument before it exits `2` before launching any process.
