# Local argument parser

Parses `pdd` command-line arguments purely from the local command catalog into immutable execution or help plans with zero filesystem I/O. Rejects removed commands, unknown flags, invalid values, and disallowed passthrough syntax before any handler runs.

## Dependencies

- [Command catalog](command-catalog.prompt.md): `PUBLIC_COMMAND_ROUTES`, `REMOVED_COMMANDS`, prefixes, operand/option declarations, and local dispositions.
- [Runtime seam](runtime-seam.prompt.md): downstream combination checks for `test`, `lint`, and direct execution; parsing never imports it.
- [Public boundary](public-boundary.prompt.md): shared local command policy.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring standard.

## Domain decisions

```mermaid
flowchart TD
  In["Receive argv and target resolver"] --> San["Validate entries and removed names"]
  San -->|Invalid or removed| Err["Throw input error"]
  San -->|Valid| Help{"Help or topic?"}
  Help -->|Yes| HPlan["Return help plan"]
  Help -->|No| Sub{"Explicit prefix match?"}
  Sub -->|Yes| ParseSub["Validate route args"]
  Sub -->|No| Dir{"Direct target or options?"}
  Dir -->|Yes| ParseDir["Parse direct interpreter route"]
  Dir -->|No| Bare{"Resolver matches bare word?"}
  Bare -->|Match| ParseDir
  Bare -->|No| Unk["Refuse unknown command"]
  ParseSub --> Plan["Return frozen plan"]
  ParseDir --> Plan
```

### General invariants

- Perform zero filesystem I/O; use only `PUBLIC_COMMAND_ROUTES` and `REMOVED_COMMANDS` from [Command catalog](command-catalog.prompt.md).
- Return a fresh immutable plan `{ commandId, local, operands, options }` (or help plan with `helpPrefix` and optional `topic`); never mutate `argv`, never add `notice`, and never emit service-adapter args/dispositions, private validators, or an execution-service enum.
- Refuse unknown/duplicate options, NUL bytes, non-strings, missing/extra operands, and excluded commands with `CommandInputError` (`exitCode: 2`) without echoing raw invalid input.
- A help flag never hides invalid trailing args; unknown command plus `--help`/`-h` still refuses with exit `2`.
- An unmatched first word (not known, removed, direct prompt/`.` target, `resolveTarget` match, or option) refuses with `Unknown command "WORD". Run pdd --help to see the commands.` (control characters in `WORD` shown as spaces).
- Version routes accept no unrelated args; `completion` requires exactly `bash` or `zsh`.
- Only `passthrough: true` routes (`accounts.codex`) or direct prompt file execution collect trailing args verbatim into `operands`; no other route forwards native flags.

### Removed names

Check removed commands first (including right after `help`). Every match throws `CommandInputError` (exit `2`) with one line and zero side effects.

1. **Route-owned removed words** ([Names](command-catalog.prompt.md#names)): `check` is a known first word (`pdd check …`, `pdd help check`), never `Unknown command`.
2. **Standalone retired commands** (`REMOVED_COMMANDS`): `simulate`, `sim`, `try`, `workflow`, or `approve` refuse with any subcommand, operands, flags, invalid options, or leading `help`.

| Input | Refusal line |
|---|---|
| `check`, with `--lint` after it | `pdd check --lint was removed. Use pdd lint.` |
| `check`, any other words | `pdd check was removed. Use pdd test.` |
| `simulate`, any words | `pdd simulate was removed. Run pdd <PROMPT.md|STORY> instead.` |
| `sim`, any words | `pdd sim was removed. Run pdd <PROMPT.md|STORY> instead.` |
| `try`, any words | `pdd try was removed. Run pdd <PROMPT.md|STORY> instead.` |
| `workflow`, any words | Actionable pointer to `/pdd` (or `$pdd`), `pdd prove`, and `pdd autopilot`. |
| `approve`, any words | Actionable pointer to review and approve prompt changes directly in chat or GitHub PR review. |

### Help topics

- Empty `argv`, root `--help`/`-h`/`-help`/`help`, a listed topic, exact command/group help, and direct help (`pdd . --help`, `pdd help .`, or valid leading direct options + help flag) succeed; accept `-help` wherever `--help` works.
- A help topic is a word after `help` listed by the `help` route (`prompting`). Exact two words `pdd help prompting` return help plan with empty `helpPrefix` and `topic: 'prompting'`; any extra word (including a help flag) refuses exit `2`.
- A topic is not a command: `pdd prompting` gets `Unknown command`, and `pdd prompting --help` refuses exit `2`.

### Quiet names

- A quiet word (`-V`) parses like its route prefix (`--version`): same operands, options, validation, help, and plan, with nothing added.
- `pdd test --lint` resolves to the `lint` route's local disposition.

### Direct prompt and Story execution

After removed commands, help, and explicit subcommands (non-empty `prefix`), recognize direct Prompt Interpreter runs (`id: 'try'`, `local: 'runtime-try'`) in this exact order:

1. **Direct prompt file (`*.prompt.md`, non-blank stem, not starting with `-`):**
   - Leading options before `.prompt.md` belong strictly to `pdd` and validate against `try` (unknown/duplicate/invalid refuse exit `2`). Tokens starting with `-` (`--foo.prompt.md`, `-x.prompt.md`) and blank stems (`"   .prompt.md"`) are never file targets.
   - If the first trailing token is `--`, consume it and pass all remaining tokens verbatim in `operands` after `file`.
   - Else if every trailing token parses cleanly as trailing PDD interactive options (zero extra positional tokens, valid values, no duplicates with prefix options), merge them into `options` with `operands: [file]`.
     - Trailing interactive options: `--agent`, `--tab`, `--new`, `--fresh`, `--live-local`, `--command-manifest`, `--allow-live-writes`, `--page`, `--cli`, `--shell`, `--serve`, `--allow-origins`, `--trust-proxy`, `--serve-token`, `--serve-header`, `--max-calls`, `--no-open`, `--stop`, `--app-map`, `--no-wait`.
   - Otherwise pass all trailing tokens verbatim after `file` in `operands` (including `--help`, `--flag`, empty strings, and positional args).
2. **Direct `app-map.json` (not starting with `-`):** `pdd [OPTIONS] <path/app-map.json> [OPTIONS]` parses strictly against `try` (`1` operand + valid `try` options; trailing `--help`/`-h`/`-help` returns `helpPrefix: ['.']`; extra positional args refuse exit `2`).
3. **Whole-project `.`:** `pdd . [OPTIONS]` or `pdd [OPTIONS] . [OPTIONS]` normalizes to `operands: []` + validated `try` options; trailing help returns `helpPrefix: ['.']`.
4. **Leading direct options without a file target:** `pdd --product ...`, `--stop [TARGET]`, `--save-last [STORY]`, `--page [TARGET]`, `--cli [--shell] [TARGET]`, `--serve [PORT] [TARGET]`, `--fresh [TARGET]`, etc. validate strictly against `try`; unknown flags (`--no-such-flag`, `--skill`) refuse exit `2`.
   - With `--stop`, `--save-last`, or `--product` in prefix options, parse remaining args strictly via `parseDirectTail` (max `1` operand; never rewrite a bare Story/stem to `.prompt.md` or swallow `--help` as a program arg).
   - Otherwise, if a bare operand follows valid prefix options and `resolveTarget(word)` returns `{ kind: 'prompt', operand }`, parse as a direct prompt file target with those prefix options (`pdd --fresh todo add "Buy milk"`).
   - Trailing help after valid direct options (with no `.prompt.md` or resolved-prompt target before it) returns `helpPrefix: ['.']`.
5. **Bare target resolution via pure injected `resolveTarget(word)`:** When `argv[0]` is an unmatched bare word and `resolveTarget` is a function, call `resolveTarget(argv[0])`:
   - `{ kind: 'prompt', operand }` parses as a direct prompt file target using `operand`.
   - `{ kind: 'story', operand }` parses `[operand, ...argv.slice(1)]` strictly against `try` (`1` operand + valid `try` options, or focused help on trailing help flag).
   - Otherwise refuse with `Unknown command "WORD". Run pdd --help to see the commands.` (or unsupported syntax with trailing help flag).

### Argument validation

Routes accept only catalogued operands/options; routes ending in repeated `text` accept `--` to end options.

| Type | Rule |
|---|---|
| `text` | One nonblank value preserving exact bytes (spaces, `--help`). `repeat: true` accumulates a frozen string array in order; non-repeating refuses duplicates (exit `2`). |
| `text-list` | One or more nonblank words until next `-` token or end of `argv`. |
| `integer` | Unsigned decimal digits, no leading zero (`0` only if `min` is `0`), in `min..max`. |
| `optional-integer` | Consumes next token if decimal digits in `min..max`, else stores catalog default string. |
| `optional-text` | Consumes next token if present, nonblank, and not starting with `-`, else Boolean `true`. |
| `uuid` | Standard 8-4-4-4-12 hex UUID. |
| `uuid-or-batch` | Standard 8-4-4-4-12 hex UUID or local batch ID (`YYYYMMDD-HHMMSS-xxxx`). |
| `value` | Exact match against `option.choices`. |
| `issue` (operand) | Positive number, `owner/repo#number`, or GitHub issue URL. |

## Operations

Module: `src/argument-parser.mjs`. Error class: `CommandInputError` (`exitCode: 2`).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `parseArgv` | `argv` (`string[]`), optional `{ resolveTarget }` | Frozen `{ commandId, local, operands, options }` or help plan `{ commandId, local, helpPrefix, topic? }` | `PUBLIC_COMMAND_ROUTES`, `REMOVED_COMMANDS` | `CommandInputError` |
