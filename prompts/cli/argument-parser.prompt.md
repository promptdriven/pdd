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
| 2 | Retired command word at index `0` or right after `help` | Refused with the single-line pointer from `removed_command_message` (exit `2`) |
| 3 | Empty `argv`, `--help`, `-h`, `-help`, `help`, `help --help`, `help all`, `--help --all`, known `<cmd> --help [--all]`, `help <cmd> [--all]`, or exact `help prompting` | Help plan (`all: true` and `showAll: true` when `all`/`--all` is given; `topic: "prompting"` for exact `help prompting`) |
| 4 | `--version`, `-V`, `-VV`, `completion`, or tool passthrough (`codex`, `claude`, `agy`, `accounts codex`) | Special route rules below |
| 5 | Explicit subcommand from the command catalog | Validated catalog execution plan |
| 6 | Direct Prompt Interpreter target (`*.prompt.md`, `.`, leading direct-run options, or optional `resolveTarget(word)`) | Direct execution plan |
| 7 | Anything else | Refused with `Unknown command "<sanitized>". Run pdd --help to see the commands.` (exit `2`) |

Retired command refusals always take priority so removed words never run and never print help. `check` with `--lint` anywhere after refuses with `pdd check --lint was removed. Use pdd lint.`; any other `check` refuses with `pdd check was removed. Use pdd test.`; `files` refuses with `pdd files was removed. Run pdd status --files instead.`; `simulate`, `sim`, and other removed catalog words (such as `workflow`, `approve`, `graph`, `contracts`, `product`, or enabling legacy `accounts auto`) return their single-line catalog pointer to current commands (`/pdd`, `/autopilot`, `pdd <PROMPT.md|STORY>`, `pdd status`, `pdd lint`, `pdd prove`, `pdd-codex`, or `pdd-claude`).

For example: Sam runs `pdd help check --lint`; rule 2 fires before rule 3, so it refuses with `pdd check --lint was removed. Use pdd lint.` instead of printing help.

Special route rules:

- Help topics: any extra token after `pdd help prompting` exits `2`, and bare `pdd prompting` refuses with `Unknown command "prompting". Run pdd --help to see the commands.` Known command or group help accepts `--all` in either order (for example `pdd test --help --all`, `pdd help test --all`, and `pdd . --help --all`).
- Version and completion: `--version` and quiet `-V` reject any extra flag or operand (`Unsupported command or options in pdd. Run pdd --help for local authoring tools.`). Detailed `-VV` accepts only optional `--verbose` and `--json`. `completion` accepts only `bash` or `zsh`.
- Tool passthrough: `codex`, `claude`, and `agy` keep their entire trailing argument list verbatim (including `--`, help or version flags, and empty strings), while `pdd help <tool>` still shows catalog help. `accounts codex` strips at most one leading `--`.
- Direct Prompt Interpreter targets match in order: (1) a `*.prompt.md` file with a non-blank stem not starting with `-` (leading PDD options validated; after the file, one `--` passes remaining tokens verbatim, else valid trailing interactive options—and headless `--call` options when `--call` is present—merge when zero extra positionals appear, else trailing tokens stay verbatim as operands); (2) whole-project `.` normalized to empty `operands` (`pdd . --help` returns focused direct-run help); (3) leading valid direct-run options (`--fresh`, `--cli`, `--shell`, `--page`, `--serve`, `--call`, `--stop`, `--save-last`, `--live-local`) with an optional target operand; (4) an optional pure `resolveTarget(word)` callback returning `{ kind: "prompt" | "story", operand }`.
- After a `*.prompt.md` file, a removed `--agent NAME` or `--app-map PATH`, or a `--serve` port with a leading zero or above `65535`, says no with exit `2` when every other trailing token is a valid interactive option. The same words before the file say no too, so a stale pdd option never reaches the program as a paid call. Any other word after the file, such as `add` or `--verbose`, keeps the whole tail verbatim as program operands. For example: `pdd run prompts/app.prompt.md --agent codex` and `pdd run prompts/app.prompt.md --serve 070` exit `2`, while `pdd run prompts/calc.prompt.md add --agent codex` passes `add`, `--agent`, and `codex` to the program.

## Validating options and building the plan

### `parseArgv`

Parses `argv` against the catalog and returns a frozen `{ commandId, local, operands, options }` plan (plus `helpPrefix`, `topic`, `all`, and `showAll` on help plans), or fails with `command_input_error` (exit `2`).

**Every option value is checked against its exact catalog type, and control characters in unknown commands are replaced with spaces before printing.**

Catalog option types:

- `text`: non-blank, preserving exact bytes; collects into an array when `repeat: true`.
- `text-list`: list of non-blank text values.
- `integer`: whole number with no sign and no leading zero inside `min..max`; `optional-integer` accepts `min..max` with no leading zero (including `0`, such as `--serve 0`) or records a flag when omitted, and `optional-text` allows omission.
- `uuid`: standard UUID; `uuid-or-batch` accepts a UUID or `YYYYMMDD-HHMMSS-xxxx`.
- `value`: must match one of the option's exact `choices`.
- `issue`: positive integer, `owner/repo#N`, or a GitHub issue URL.

For example: Sam passes `--max-calls 010` where `max-calls` is an `integer` option; because `010` has a leading zero, `parseArgv` says no with `command_input_error` and exit `2`.

It says no when:

`pdd test --bind-criteria` exits `2` before dispatch and explains `--bind-criteria was removed. Run pdd migrate instead.`

- `argv` contains a non-string entry, a NUL byte, a retired command, an unknown command, an unknown option, a duplicate non-repeating option, a bad typed value, or missing or extra operands → `command_input_error`
