# Local shell completion

Generates ready-to-load `bash` and `zsh` completion scripts strictly from the local command catalog. Keeps suggestions aligned with public commands and flags without invoking backends or exposing hidden or removed names.

## Dependencies

- [Command catalog](command-catalog.prompt.md): canonical command, option, choice, and operand definitions.
- [Public boundary](public-boundary.prompt.md): shared local command scope and contract.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring standard.

## Domain decisions

### Suggestion derivation and exclusions

- Derive every suggestion solely from [Command catalog](command-catalog.prompt.md) (supported option names, choices, and shell operands), deriving `test` and `lint` from `NAMES`.
- Empty-prefix routes (direct Prompt Interpreter execution) contribute non-hidden option choice values (such as `--tab` -> `call`, `screen`, `terminal`, `world`) without inventing a subcommand word or `help` entry.
- Scope option choice completions to command prefix plus option: `product start --agent` offers `codex`, `claude`, `gemini`, `agy`; direct `--tab` offers `call`, `screen`, `terminal`, `world`; direct `--agent` does not restrict custom launcher names to a fixed list.
- Never suggest excluded, hidden, quiet, or removed commands (`check`, `try`, `sim`, `simulate`, `workflow`), nor hidden options (`--request`, `--lint`, `--local`, `--pool`, or hidden `--write` on `update`).
- Never invoke any application or backend during completion. Return a newline-terminated script usable when loaded by that shell; throw `TypeError` for any other shell.

## Operations

Module: `src/completion.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `renderCompletion` | `shell` (`'bash'` or `'zsh'`) | Newline-terminated completion script (`string`) | `PUBLIC_COMMAND_ROUTES`, `NAMES` | `TypeError` |
