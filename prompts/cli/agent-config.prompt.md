# Named local agents

Loads the user's personal coding-agent launcher definitions from their home configuration and appends built-in defaults. Returns fresh override-only launcher records while registering secret-named values for redaction without executing commands, changing settings, or transmitting configuration to any server.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md) supplies secret-name selection and memory-only credential registration for expanded environment overrides.
- Node built-in `fs`, `path`, and `crypto` modules provide local bounded reads, path resolution, and stable hashes.

## Domain decisions

### Config file discovery and strict safety

- Read launchers exclusively from `$HOME/.config/pdd/agents.json`. If `HOME` is unset or that file does not exist, return built-in defaults.
- Never inspect or load repository `.pdd/agents.json`, regardless of its validity, type, or contents, so project text cannot choose a local executable or child environment; `cwd` is accepted for interface stability only.
- User configuration directory symlinks are permitted (supporting user-managed dotfiles), but the final `agents.json` file must be a regular file, not a symlink, and at most `65536` bytes.
- Read the selected file without following a final symlink and enforce the `65536`-byte limit on the actual read.
- If a selected user file is invalid, unreadable, or oversized, throw a plain error naming the configuration problem (including unknown kind or missing command) without quoting file contents, command text, names, or environment values; never fall back to defaults.

### Schema and validation rules

| Field | Constraints |
|---|---|
| Root JSON | Object with required `agents` (array, max `24` entries) and optional boolean `include_defaults`; reject unknown properties |
| Entry object | Exact keys `name`, `kind`, `command`, and optional `env`; reject other properties |
| `name` | Non-empty trimmed string, unique, max `100` characters, no control characters |
| `kind` | `"codex"`, `"claude"`, or `"gemini"` |
| `command` | Non-empty string, max `4096` characters, no control characters; spaces are literal executable-path characters, never shell syntax |
| `env` | Optional override object (adapter merges into child env): max `64` keys matching `[A-Za-z_][A-Za-z0-9_]*`; string values max `8192` characters with no NUL; never interpolate or evaluate |

### Path expansion, stable IDs, defaults, and secret registration

- Expand leading `~` or `~/` in `command` and `env` values using supplied `HOME`; other tildes remain literal, and tilde expansion is refused when `HOME` is unavailable.
- Resolve relative `command` paths containing a slash against the selected config directory; leave bare program names as `PATH` lookups and absolute paths unchanged.
- Register secret-named override values in the shared memory-only redaction inventory after expansion so credentials passed to children are redacted regardless of caller.
- Reject duplicate names, including collisions with enabled default display names or their lowercase IDs.
- Compute custom IDs as `custom-` followed by the first `24` lowercase hex characters of SHA-256 of the exact `name` so IDs stay stable across reorderings and edits.
- Unless `include_defaults` is `false` (an empty custom list with defaults disabled is valid), append defaults in order:
  - `{id: "codex", name: "Codex", kind: "codex", command: "codex", env: {}}`
  - `{id: "claude", name: "Claude", kind: "claude", command: "claude", env: {}}`
  - `{id: "gemini", name: "Gemini", kind: "gemini", command: "gemini", env: {}}`

## Operations

Owned module: `src/agent-config.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `loadAgentDefinitions` | `{cwd?, env=process.env}` (sync) | Array of fresh `{id, name, kind, command, env}` | `rememberSecrets` | Plain config validation/read error |
