# Register PDD MCP tools with coding agents

Detects installed coding agents without running them, previews exact config edits, and registers or refreshes the `pdd mcp` server entry across Codex, Claude Code, Gemini CLI, and Antigravity configs.

Editing an agent's config file without consent, following a hostile symlink, or overwriting custom user keys can break a developer's daily setup. Previewing changes, isolating failing agents, and writing atomically keep every agent config intact.

**In short**
- Starts when a person runs `pdd setup`, or when `pdd update` refreshes already-registered stale PDD entries.
- Limits: Codex and Gemini entries set a 600-second tool timeout; newly created files use mode `0600` inside `0700` parent folders.
- When it says no: it isolates the failing agent, keeps healthy agents working, and exits with `1` on conflicts or malformed files.

![Inputs, outputs and dependencies of cli/agent-mcp-setup](../../.pdd/cards/cli/agent-mcp-setup.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_agent_mcp` | `{ env, package_root?, current_exe?, update_only: bool }` | `{ registrations: McpRegistration[], warnings: text[], errors: text[] }` | — | `fs.stat`, `fs.read` |
| `setup_agent_mcp` | `{ env, package_root?, interactive: bool, yes: bool, update_only: bool }` | `{ exit_code: int }` | `config_conflict`, `malformed_config` | `fs.read`, `fs.write`, `tty.confirm` |

## External ports

- `fs.stat`
- `fs.read`
- `fs.write`
- `tty.confirm`

## Dependencies

- [McpRegistration](../../contracts/setup.md#mcpregistration)
- [SetupPlan](../../contracts/setup.md#setupplan)

</details>

## One setup run with Alex

Alex has Codex and Claude Code installed and runs `pdd setup`. PDD detects both agents purely from their config folders and `PATH` without spawning a single subprocess. It prints a one-line-per-agent `~/` summary showing the two `pdd mcp` entries to add and asks `[y/N/d]`. Alex types `d` to inspect the exact TOML and JSON diffs, then answers `y`. PDD rechecks that neither file changed or turned into a symlink and writes both configs atomically with mode `0600`.

## How each coding agent is detected

**Agent detection is strictly read-only and never spawns an agent executable.**

| Agent | Config path | Registered entry | Detected by |
|---|---|---|---|
| Codex | `$CODEX_HOME/config.toml` (else `~/.codex/config.toml`) | TOML `[mcp_servers.pdd]` with `command`, `args`, `default_tools_approval_mode = "approve"`, `tool_timeout_sec = 600` | Config file/dir or `codex` on `PATH` |
| Claude Code | `$CLAUDE_CONFIG_DIR/.claude.json` (else `~/.claude.json`) | JSON `/mcpServers/pdd` with `type: "stdio"`, `command`, `args` | Existing config JSON (`~/.claude.json` or `$CLAUDE_CONFIG_DIR/.claude.json`), `<claudeBase>/settings.json`, `<claudeBase>/plugins`, or `claude` on `PATH` (never a bare `~/.claude/` or `~/.claude/skills/` folder) |
| Gemini CLI | `~/.gemini/settings.json` | JSON `/mcpServers/pdd` with `command`, `args`, `trust: true`, `timeout: 600000` | Existing `~/.gemini/settings.json` or `gemini` on `PATH` (never bare `~/.gemini/`) |
| Antigravity (`agy`) | `~/.gemini/config/mcp_config.json` | JSON `/mcpServers/pdd` with `command`, `args` | Existing `mcp_config.json`, `~/.gemini/antigravity-cli`, or `agy` on `PATH` (never bare `~/.gemini/config`) |

For example: Alex has an empty `~/.gemini/` folder and no `gemini` binary on `PATH`; Gemini CLI is not detected, so no `~/.gemini/settings.json` is planned or created.

## Planning and applying registrations

### `plan_agent_mcp`

Inspects detected agent configs read-only and returns planned `registrations`, `warnings`, and `errors`.

**Existing user keys inside a PDD entry are preserved, while unrelated non-PDD entries named `pdd` are never overwritten.**

An entry that already matches the wanted `pdd mcp` command is skipped cleanly. A stale PDD entry is updated in place while keeping custom user keys (such as `env` in JSON or extra keys in TOML `[mcp_servers.pdd]`, round-trip checked through the TOML parser). An empty, whitespace-only, or UTF-8 BOM-only JSON file is treated cleanly as `{}`; non-empty malformed JSON or TOML records an error only for that agent.

Symlink checks inspect only the config file and its agent config directory, stopping before `$HOME` and OS roots so symlinked `/var` mounts do not false-fail; a symlinked agent logs a warning and is skipped without blocking healthy agents. When `update_only` is `true` (`pdd setup --update`), planning inspects only existing regular files, skips unregistered agents and unrelated configs quietly, and refreshes only stale PDD entries without prompting.

For example: `~/.codex/config.toml` is a symlink while `~/.claude.json` is a normal file; planning warns and skips Codex while still planning the Claude Code update.

### `setup_agent_mcp`

Previews planned edits, asks for explicit consent when required, and writes each approved config atomically.

**Consent requires an explicit `y` in interactive mode or `--yes`, and every write rechecks symlink safety and unchanged original bytes first.**

The preview prints one compact `~/` line per agent. Changes apply without prompting only when `yes` is `true` or `update_only` is `true`. In a non-interactive run without `yes`, setup keeps all agent MCP configs read-only, prints ``PDD MCP registration skipped in non-interactive mode. No config change. Run `pdd setup --yes` to apply these MCP config updates.``, and exits `0`. In an interactive run without `yes`, setup asks `[y/N/d]`: answering `d` or `details` prints the exact raw JSON and TOML diffs, then `Only the PDD server is approved to run on your intent.`, adding `Claude Code keeps its normal tool approval controls.` only when Claude Code is one of the planned configs, and asks `[y/N]`, accepting only trimmed case-insensitive `y` (empty Enter and EOF decline). New files get mode `0600` (existing files keep their mode) inside `0700` parent folders. The command exits `0` when all eligible updates succeed or were declined cleanly, and `1` when any agent hits a conflict, parse error, or write error.

For example: Alex runs `pdd setup` interactively and presses Enter at `[y/N/d]`; nothing is written and `exit_code` is `0`.

It says no when:

- an agent config already defines an unrelated non-PDD server named `pdd` → `config_conflict`
- a non-empty JSON or TOML config fails to parse → `malformed_config`
