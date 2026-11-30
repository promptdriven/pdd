# `pdd-core` CLI parser, help renderer, and command router

Own `crates/pdd-core/src/cli.rs`. Parse command-line arguments (`argv` without `argv[0]`), render root and per-subcommand `--help`, print exact `--version` (`0.1.56`), reject invalid flags/commands/operands fail-closed with exit code `2` before any Git or filesystem I/O, and produce typed dispatch plans for the 6 offline core commands. Pure module: zero filesystem I/O, zero subprocesses, zero network or AI calls.

## Domain decisions

- **Exact version string (`PDD_CORE_VERSION = "0.1.56"`):**
  - `--version` or `-V` with zero extra arguments prints `"0.1.56\n"` to stdout, empty stderr, and exits `0`.
  - Extra arguments alongside `--version` / `-V` refuse with exit code `2`.
- **Clean root & per-subcommand help:**
  - Empty `argv`, `--help`, `-h`, `-help`, or `help` prints root help listing all 6 commands (`status`, `owner`, `files`, `update`, `lint`, `prove`), global options (`--help`, `--version`), and usage synopsis to stdout, empty stderr, and exits `0`.
  - `<subcommand> --help` (also `-h`, `-help`) or `help <subcommand>` for any known subcommand prints that subcommand's focused usage, options, and exit codes to stdout and exits `0`.
  - Unknown subcommand + `--help` (e.g. `pdd-core nope --help` or `pdd-core help nope`) refuses with exit code `2` and stderr diagnostic (help flags never mask unknown commands or invalid trailing flags).
- **Exact 6 offline subcommands & option grammar:**

| Subcommand | Operands | Allowed flags / options | Invalid-input exit `2` rules |
| --- | --- | --- | --- |
| `status` | `[PATH...]` (optional repeated) | `--changed`, `--json` | Unknown flag, NUL byte, or duplicate boolean/value flag syntax errors |
| `owner` | `PATH...` (required, `>= 1`) | `--json` | Missing `PATH` operand, unknown flag |
| `files` | *(none)* | `--json` | Unexpected positional operand, unknown flag |
| `update` | `[FILE...]` (optional repeated) | `--from RANGE`, `--branch`, `--all`, `--check`, `--json`, hidden `--write` (routed to read-only refusal) | Missing `--from` value, duplicate `--from`, combining `--check` + `--write`, combining `FILE...`/`--from`/`--branch`/`--all`, unknown flag |
| `lint` | `[STORY\|PROMPT...]` (optional repeated) | `--local`, `--diff [BASE]` (optional value when next arg does not start with `-`, or `--diff=BASE`), `--json` | Duplicate `--diff`, unknown flag |
| `prove` | *(none)* | `--base REF`, `--test CMD`, `--expect TEXT`, `--overlay GLOB` (repeatable), `--setup CMD`, `--timeout MIN` (integer `1..=120`), `--json` | Unexpected positional operand, non-integer or out-of-range `--timeout`, blank `--test`/`--expect`/`--setup`/`--base`, `--test` without `--expect` (or vice versa), duplicate scalar option, unknown flag |

- **Fail-closed error formatting & argument hygiene:**
  - Reject NUL bytes in any argument (`exit_code: 2`).
  - Support `--` end-of-options delimiter on commands accepting positional operands (`status`, `owner`, `update`, `lint`).
  - Unknown command prints `Unknown command "<word>". Run pdd-core --help to see the commands.\n` (sanitizing control characters to spaces) to stderr and exits `2`.
  - Unknown flag prints `Unknown option "<flag>". Run pdd-core <subcommand> --help for usage.\n` (or root `--help`) to stderr and exits `2`.
  - Never echo raw secrets or panic on malformed UTF-8/empty arguments.

## Public contract

- `parseCli({ argv }) -> { exit_code: 0 | 2 | null, action: "help" | "version" | "dispatch" | "error", command: "status" | "owner" | "files" | "update" | "lint" | "prove" | null, stdout: string, stderr: string, args: ParsedArgs | null }`:
  - `action === "help"` or `"version"`: `exit_code: 0`, non-empty `stdout`, `stderr: ""`.
  - `action === "error"`: `exit_code: 2`, `stdout: ""`, non-empty `stderr`.
  - `action === "dispatch"`: `exit_code: null`, `command` names the matched subcommand, `args` carries typed operands and flags for dispatch.

## Dependencies

- [Offline repository status](status.prompt.md): `runStatus`.
- [File owner lookup](owner.prompt.md): `runOwner`.
- [Authored files inventory](files.prompt.md): `runProjectFiles`.
- [Read-only prompt drift update](update.prompt.md): `runUpdate`.
- [Fast offline structural lint](lint.prompt.md): `runLocalLint`.
- [Deterministic offline proof engine](prove.prompt.md): `runProve`.
