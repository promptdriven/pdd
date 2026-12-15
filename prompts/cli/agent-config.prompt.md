# Named local agents

Loads and validates a person's custom coding-agent launchers from `~/.config/pdd/agents.json` and combines them with the four built-in agent defaults.

An untrusted repository must never choose which executable runs on a developer's laptop or inject environment variables into it. Reading only the user's own config file with strict bounds prevents repo-controlled command execution and accidental secret leaks.

**In short**
- Starts when PDD needs the list of local agents for discovery, AI review, or a step run.
- Limits: config file up to 65,536 bytes, at most 24 custom entries, names up to 100 characters, commands up to 4,096 characters, and up to 64 env overrides of 8,192 characters each.
- When it says no: it stops without falling back to defaults, returns one error code, and omits raw config values from the message.

![Inputs, outputs and dependencies of cli/agent-config](../../.pdd/cards/cli/agent-config.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `load_agent_definitions` | `{ cwd?, env? }` | `{ definitions: AgentWrapperConfig[] }` | `invalid_agent_config`, `oversized_config`, `symlink_refused` | `fs.read`, `secret-redaction.rememberSecrets` |

## External ports

- `fs.read`

## Dependencies

- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)

</details>

## One setup with Priya

Priya creates `~/.config/pdd/agents.json` with one custom launcher named `Claude Work` pointing to `~/bin/claude-work` and an `API_TOKEN` override. When PDD loads her agents, it reads only `$HOME/.config/pdd/agents.json`, expands `~/bin/claude-work` against her `HOME`, and registers the `API_TOKEN` value with secret redaction right away. It assigns the custom entry a stable `custom-...` id and appends the four built-in defaults (`codex`, `claude`, `gemini`, `agy`). Even if the current repository contains a `.pdd/agents.json` file, PDD ignores it completely.

## Where agent settings live

**Only `$HOME/.config/pdd/agents.json` is ever read, never a file inside the repository.**

When `HOME` is unset or `~/.config/pdd/agents.json` does not exist, PDD returns the four built-in defaults (`codex`/`Codex`, `claude`/`Claude`, `gemini`/`Gemini`, `agy`/`Antigravity`). When the user config file does exist, any symlink on the final file, oversized content, unreadable file, or schema error stops the load cleanly with no fallback to defaults. Directory symlinks along `~/.config/pdd` are allowed so dotfile folders still work, while a symlink on `agents.json` itself is opened without following links and refused.

For example: `~/.config/pdd` is a symlink to `~/dotfiles/pdd` containing a regular `agents.json` file, which loads normally; if `agents.json` itself is a symlink, the load says no with `symlink_refused`.

## Loading and checking entries

### `load_agent_definitions`

Reads, validates, expands paths for, and registers user-defined and built-in agent launchers, returning fresh `{ id, name, kind, command, env }` records where `env` holds only overrides to merge for child launches.

**Unknown fields, duplicate names, shell syntax, and secret leaks in error messages are all refused.**

The root JSON value is a closed object with a required `agents` array (at most 24 entries) and an optional boolean `include_defaults` (default `true`). Every entry in `agents` is checked against these rules:

- `name`: non-empty trimmed string, unique across custom entries and any enabled built-in defaults, at most 100 characters, no control characters.
- `kind`: one of `codex`, `claude`, `gemini`, or `agy`.
- `command`: non-empty literal executable path, at most 4,096 characters, no control characters, and never shell syntax.
- `env` (optional): object with at most 64 keys matching `[A-Za-z_][A-Za-z0-9_]*`, each value a string up to 8,192 characters with no NUL bytes.

Path expansion applies only to a leading `~` or `~/` using `HOME` (failing if `HOME` is unset) and never interpolates shell variables. Relative commands containing `/` resolve against `~/.config/pdd`; bare program names remain `PATH` lookups. Each custom entry receives the stable id `custom-<first-24-hex-sha256(exact_name)>`. Secret-named env override values are registered in `rememberSecrets` right after expansion, and raw config values never appear in error text. Built-in defaults are appended in order (`codex`, `claude`, `gemini`, `agy`) unless `include_defaults` is `false`.

For example: Priya sets `agents` with 25 entries, or adds an entry named `Codex` while `include_defaults` is `true`; both say no with `invalid_agent_config` without printing any env values.

It says no when:

- `~/.config/pdd/agents.json` itself is a symlink → `symlink_refused`
- `~/.config/pdd/agents.json` is larger than 65,536 bytes → `oversized_config`
- the file is unreadable, not valid JSON, breaks any schema or limit rule, has duplicate names, or uses `~` with `HOME` unset → `invalid_agent_config`
