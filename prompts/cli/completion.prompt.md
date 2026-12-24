# Local shell completion

Generates static `bash` and `zsh` tab-completion scripts directly from the local command catalog without running any external program or network call.

Hand-written completion scripts drift behind CLI options and keep suggesting retired commands. Building completion straight from the command catalog guarantees that tab suggestions match live commands and hide retired or internal flags.

**In short**
- Starts when a person runs `pdd completion bash` or `pdd completion zsh`.
- Limits: supports only `bash` and `zsh`; performs zero filesystem, Git, or network calls.
- When it says no: any other shell name returns `unsupported_shell` and exits `2`.

![Inputs, outputs and dependencies of cli/completion](../../.pdd/cards/cli/completion.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `render_completion` | `{ shell: "bash" \| "zsh" }` | `{ script: text }` | `unsupported_shell` | `command-catalog.find_route`, `command-catalog.command_names` |

## Dependencies

- [Local command catalog](command-catalog.prompt.md)
- [CliCommandSpec](../../contracts/cli.md#clicommandspec)

</details>

## One tab completion setup from start to end

Nora adds `source <(pdd completion zsh)` to her `~/.zshrc` and opens a fresh shell. When she types `pdd draw --theme ` and presses Tab, her shell offers `auto`, `light`, and `dark`. Next she types `pdd install ` and presses Tab, and the shell completes `herdr`. Hidden options, quiet aliases like `upgrade`, and retired command words never appear in the menu.

## Building static shell scripts

### `render_completion`

Builds a ready-to-source `bash` or `zsh` completion script ending with one trailing newline, using only the command catalog and zero filesystem, Git, or network calls. **Every suggested subcommand, flag, and static option choice comes straight from the catalog, with hidden flags, quiet aliases, and retired command words left out.**

- Top-level subcommands, nested subcommands (such as `install herdr`, `vector export`, `jit status`, and `accounts list`), option names, and static option values all derive from `command_names` and the catalog's public routes.
- Quiet aliases (`-V`, `upgrade`), hidden flags, and retired command words (`check`, `simulate`, `sim`, `try`, `workflow`, `approve`, `graph`, `contracts`, `product`, `files`) are omitted from completion output.
- Option value choices stay scoped to the matched command prefix and option. Empty-prefix direct execution routes contribute their non-hidden option choices and managed serve flag names (`--host-mode`, `--surfaces`) without inventing fake subcommand names.

Common context-scoped choices include:

- `--tab`: `call`, `screen`, `terminal`, `world`
- `--host-mode`: `embed`, `mcp-app`, `web`
- `--theme` on `draw`: `auto`, `light`, `dark`
- `--provider` on `lint --ai`: `auto`, `codex`, `claude`, `gemini`, `pdd-codex`, `pdd-claude`

It says no when:

- `shell` is anything other than `"bash"` or `"zsh"` → `unsupported_shell` (exit `2`)

For example: Nora runs `pdd completion fish`. Because `fish` is not `"bash"` or `"zsh"`, `render_completion` says no with `unsupported_shell` and writes no script.
