# Register PDD MCP tools with coding agents

Detects installed coding agents on the user's machine and registers or updates the pinned PDD MCP stdio server entry in each agent's configuration file. Enforces strict symlink isolation, interactive consent with optional raw diff inspection, silent upgrade-only refreshes, and atomic permission-preserving writes.

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- Uses Layer-0 `src/shared/atomic-fs.mjs` and the vendored TOML parser `src/vendor/smol-toml/parse.js`.

## Domain decisions

### Supported agents and honest detection (zero subprocesses)

Every registration pins `command` to `process.execPath` and `args` to `[resolve(packageRoot, "bin/pdd.mjs"), "mcp"]`.

| Agent | Config path | Format & entry path | Entry fields (`wanted`) | Detection rule |
|---|---|---|---|---|
| Codex | `$CODEX_HOME/config.toml` (else `$HOME/.codex/config.toml`) | TOML `[mcp_servers.pdd]` | `command`, `args`, `default_tools_approval_mode = "approve"`, `tool_timeout_sec = 600` | Existing config dir/file or `codex` on `PATH` |
| Claude Code | `$CLAUDE_CONFIG_DIR/.claude.json` (else `$HOME/.claude.json`) | JSON `/mcpServers/pdd` | `type: "stdio"`, `command`, `args` | Existing config dir/file or `claude` on `PATH` |
| Gemini CLI | `$HOME/.gemini/settings.json` | JSON `/mcpServers/pdd` | `command`, `args`, `trust: true`, `timeout: 600000` | Existing `$HOME/.gemini/settings.json` or `gemini` on `PATH` only (never bare `$HOME/.gemini/`, which Antigravity also creates) |
| Antigravity (`agy`) | `$HOME/.gemini/config/mcp_config.json` | JSON `/mcpServers/pdd` | `command`, `args` | Existing `$HOME/.gemini/config/mcp_config.json`, `$HOME/.gemini/antigravity-cli`, or `agy` on `PATH` only (never bare `$HOME/.gemini/config`) |

### Reconciliation, empty JSON handling, and per-agent isolation

- If an existing `pdd` entry already matches `wanted`, skip it with no change.
- If an existing `pdd` entry is stale (`isStalePddEntry`, referencing `pdd` or `pdd.mjs` with an `"mcp"` arg, e.g. older Node or package path), plan an in-place update preserving custom user keys (merging JSON keys with `wanted`, or preserving extra TOML `[mcp_servers.pdd]` lines validated by the TOML parser).
- If an existing `pdd` entry belongs to an unrelated server, fail that agent cleanly without modifying it.
- **Empty, whitespace-only, or UTF-8 BOM JSON (`#3646`):** Strip leading UTF-8 BOM (`\uFEFF`) and whitespace when parsing, treating empty content as `{}` while keeping raw `before` bytes for the pre-write TOCTOU check and `existingMode(change.file)` mode preservation; non-empty malformed JSON still fails during normal setup.
- **Symlink and error isolation:** Check symlinks strictly on the config file and its agent config directory, stopping before `$HOME` and OS roots so symlinked `/var` or home mounts never false-fail.
- A symlink on one agent prints `pdd setup: warning: ...` to `stderr` and skips only that agent (exit stays `0` if no hard error occurred). A malformed config or conflicting non-PDD entry prints a `pdd setup:` diagnostic to `stderr`, sets `hadError` to `true`, and continues for healthy agents.

### Consent flow, upgrade-only mode, and atomic writes

```mermaid
flowchart TD
    A["Plan changes across detected agents"] --> B{"Upgrade-only mode?"}
    B -->|Yes| C["Keep only stale PDD entries on regular files"]
    C --> D["Apply silently and print update lines"]
    B -->|No| E["Print compact one-line-per-agent summary"]
    E --> F{"Auto-confirm enabled?"}
    F -->|Yes| G["Verify bytes and write atomically"]
    F -->|No| H{"Interactive terminal?"}
    H -->|No| I["Print skipped message without writing"]
    H -->|Yes| J["Prompt confirm or inspect details"]
    J -->|Details| K["Print raw per-agent diff and scope note"]
    K --> J
    J -->|Confirm| G
    J -->|Decline| I
```

- **Upgrade-only mode (`upgradeOnly` is `true`, used by `pdd setup --upgrade`):**
  - Inspect only regular non-symlink config files already on disk (`ENOENT`, `ENOTDIR`, symlinks, and non-regular files are skipped silently).
  - Completely skip agents without a registered `pdd` entry (`updating` is `false`): zero prompts, zero nagging, never creates new entries, and never fails upgrade over unrelated malformed/JSONC configs not mentioning `pdd` or non-object JSON configs.
  - Silently refresh stale PDD entries (`updating` is `true` via `isStalePddEntry`) with zero prompts or preview boilerplate; print `Updated PDD MCP tools for <agent> in <displayPath>.` per updated file, and print nothing when no stale entries require updates.
- **Display paths and compact summary (normal mode):**
  - Shorten paths under `$HOME` to `~/...` in human summaries and confirmation lines; keep full paths outside `$HOME`, in raw detail previews, in error diagnostics, and in all filesystem, JSON, and TOML writes.
  - Print `MCP tools to register (pdd mcp):` followed by `  • <Agent>  <displayPath>` (appending ` (update)` when refreshing a stale entry).
- **Consent rules:**

| Condition | Behavior |
|---|---|
| `yes` (`--yes`) is `true` | Print compact summary and apply changes without asking |
| `yes` is falsy and `interactive` is falsy | Print compact summary and `PDD MCP registration skipped. No config change.` without writing |
| `yes` is falsy and `interactive` is `true` | Prompt `Register PDD MCP tools in this 1 config? [y/N/d] ` (or `these N configs` for `N > 1`) |

- On trimmed case-insensitive `d` or `details`, print exact per-agent raw JSON/TOML diff previews (exact paths, additions/updates, and scope note `Only the PDD server is approved to run on your intent. Claude Code keeps its normal tool approval controls.`) and re-prompt `Register PDD MCP tools in <target>? [y/N] `.
- Reuse one readline interface across turns so buffered input such as `d\ny\n` works cleanly, bounding repeated `d` loops to a finite limit.
- Only trimmed case-insensitive `y` consents; EOF, empty input, `n`, `yes`, or any other input declines (`PDD MCP registration skipped. No config change.`) without writing.
- **Atomic writes:** Re-verify path safety and unchanged `before` bytes right before writing; write atomically (`0o600` for new files, preserving existing mode) into `0o700` parent directories, printing `Registered PDD MCP tools for <agent> in <displayPath>.` (or `Updated ...`).

## Operations

Owned module: `src/agent-mcp-setup.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `setupAgentMcp` | `{env, packageRoot}`, `{stdin, stdout, stderr, confirm, interactive, yes, upgradeOnly}` (async) | Exit code `0` or `1` | None | None |

## Caller navigation

- [CLI](pdd-cli.prompt.md) invokes `setupAgentMcp` during `pdd setup`.
