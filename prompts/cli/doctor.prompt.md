# Host health check (`pdd doctor`)

Run a fast, universal, read-only host health check for the `pdd` CLI and Node.js runtime, competing installs and login-shell `PATH` parity, user agent skills, agent MCP configs, and GitHub CLI sign-in. Report actionable issues with one-line fix commands while keeping non-blocking advisories separate from failure exit codes.

## Dependencies

- [PATH & host install diagnostics](path-diagnostic.prompt.md): `diagnoseHostInstalls`.
- [skills install](skills-install.prompt.md): `hasClaudePluginInstall`, `RETIRED_SKILL_NAMES`.
- [install kind](install-kind.prompt.md): install kind classification.
- [agent MCP setup](agent-mcp-setup.prompt.md): shared agent detection, `CODEX_HOME`/`CLAUDE_CONFIG_DIR` resolution, symlink boundary, and empty-config rules.
- Shared helpers: `src/shared/package-root.mjs`, `src/shared/toml/parse.js`.

## Domain decisions

### Read-only and purity invariants

- `collectDoctorReport` and `runDoctor` are 100% read-only: never create, write, modify, chmod, rename, or delete any file or directory in `$HOME`, `$PDD_STATE_DIR`, `cwd`, or the repository.
- Never invoke `gh` when neither `GH_TOKEN`/`GITHUB_TOKEN` nor a `hosts.yml` file exists (prevents `gh` from creating `$HOME/.local/state/gh`); pass `GH_NO_UPDATE_NOTIFIER=1` whenever `gh` runs.
- Layer-1 `setup` purity: import only Node stdlib, `src/shared/*`, `src/path-diagnostic.mjs`, and `src/setup/*`, with zero imports from `core`, `autopilot`, `accounts`, or `cli`.
- Fail-safe tolerance: never crash on missing `/bin/zsh`, `/bin/bash`, `gh`, or `$HOME` directories, unreadable files, 0-byte configs, malformed JSON/TOML, symlinks, or hanging binaries.
- Bound every subprocess check to `<= 1500` ms (`probeTimeoutMs`, default `1500`) and never interpolate paths or user strings into shell command strings.

### Five diagnostic checks

```mermaid
flowchart TD
  A["Run five read-only checks"] --> B["Runtime, installs, skills, MCP, and gh"]
  B --> C{"Any error or actionable warning?"}
  C -->|Yes| D["Report failure exit with fixes"]
  C -->|No| E["Report clean exit with any advisories"]
```

- **Runtime (`runtime`):** read running `pdd` version from `packageRoot/package.json`, install kind, canonical binary path, and Node.js version (`ports.nodeVersion`, else `process.versions.node`).
  - Require Node `>= 22.16.0` (matching `package.json` `engines.node`). Status is `'ok'` when `pdd` version is readable and Node meets the floor, else `'error'`.
- **Installs & shell PATH (`installs`):** call `diagnoseHostInstalls({ packageRoot, currentBin, cwd, env, home, checkLoginShells: true, probeTimeoutMs }, ports)`.
  - Status is `'ok'` when `diagnosis.hasConflict` is `false`, else `'warn'` with one finding and safe cleanup command per duplicate install, PATH shadowing entry, login-shell split, and unscoped npm `"pdd"` conflict.
- **Agent skills (`skills`):** when a valid absolute `$HOME` or explicit override exists, inspect read-only:
  - `~/.agents/skills` (required when Codex or Gemini CLI is detected), `~/.claude/skills` (or `$CLAUDE_CONFIG_DIR/skills`, respecting Claude Code plugin installs via `hasClaudePluginInstall`), `~/.gemini/config/skills` (when present or Antigravity is detected), and `~/.codex/skills` (plus `$CODEX_HOME/skills` when set and distinct).
  - Detect current `pdd` skill, stale (`older` or `differs`) copies, missing primary copies, and leftover retired folders (`RETIRED_SKILL_NAMES`).
  - Remediations: suggest `pdd setup` for marked, missing, or marked-retired copies; `npx skills add promptdriven/pdd -g` for unmarked stale copies; explicit manual removal for unmarked retired folders (never trapping users in an unfixable `pdd setup` loop).
  - Status is `'ok'` when at least one primary root or Claude plugin is current and zero stale, missing-required, or retired skills exist, else `'warn'`.
- **Agent MCP config (`mcp`):** inspect detected configs read-only, stripping a leading UTF-8 BOM before parsing non-empty JSON:
  - Codex (`$CODEX_HOME/config.toml` or `~/.codex/config.toml`), Claude Code (`$CLAUDE_CONFIG_DIR/.claude.json` or `~/.claude.json`), Gemini CLI (`~/.gemini/settings.json`), and Antigravity (`~/.gemini/config/mcp_config.json`). When zero supported agents are detected, status is `'ok'` with empty `agents`.

| MCP state | Condition | Severity & code | Remediation |
|---|---|---|---|
| `'ok'` | Regular file, valid JSON/TOML, `pdd` MCP entry has an existing executable command resolving via realpath, Volta shim, or pnpm wrapper to this `pdd` install (or bare `pdd` only when `PATH` selects this install with zero conflict) | Pass | None |
| `'symlink'` | Config file or parent within the agent boundary is a symlink | Advisory (no exit `1`) | Reported clearly |
| `'missing'` | Config file absent or missing the `pdd` MCP entry | Actionable issue | `pdd setup --yes` |
| `'stale'` | `pdd` MCP entry points to another or missing `pdd` install or missing command binary | Actionable issue | `pdd setup --yes` |
| `'empty'` | 0-byte, whitespace-only, or UTF-8 BOM-only JSON config (deduplicated with `'missing'`, aligned with `#3646`; never suggest manual edits or deletion) | Actionable `'warn'`, `code: 'mcp-empty'` | `pdd setup --yes` |
| `'malformed'` / `'unreadable'` / `'non-regular'` | Parse error, I/O error, or non-regular file | Actionable issue | For `'non-regular'`, move or remove the path before `pdd setup --yes` |

- **GitHub CLI (`gh`):** read-only bounded check (`1500` ms, `maxBuffer: 65536`) for hosted interpreter runs (`pdd test`, `pdd <PROMPT.md|STORY>`).
  - Recognize `GH_TOKEN`/`GITHUB_TOKEN` without spawning `gh`; check `gh` on `PATH` and `hosts.yml` (including `%APPDATA%\GitHub CLI\hosts.yml` on `win32`) before invoking `gh auth token` with `GH_NO_UPDATE_NOTIFIER=1`.
  - Status is `'ok'` when authenticated, else `'advisory'` with `method` `'missing'`, `'signed-out'`, or `'timeout'` and remediation (`gh auth login` or install hint). Unauthenticated `gh` never causes exit `1` because local offline PDD works without it.

### Exit codes and output format

- Exit `0`: all checks pass cleanly; advisories (optional `gh` sign-in or intentional symlinked MCP config) may still appear.
- Exit `1`: one or more actionable problems exist across `runtime`, `installs`, `skills`, or `mcp`.
- Human output (`json: false`): concise ~10–15 line summary (`✓` pass, `⚠` actionable problem, `–` advisory) with `$HOME` paths shortened to `~/...` and exact 1-line fix commands beneath each problem.
  - Emit zero ANSI escape codes and sanitize untrusted config/path text against ANSI escapes, control characters, and newlines. Write to `stdout` on both exit `0` and exit `1`.
- JSON output (`json: true`): pretty-printed `pdd.doctor.v1` JSON with trailing newline written to `stdout` on both exit `0` and exit `1`.

## Operations

Module: `src/setup/doctor.mjs`

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `collectDoctorReport` | `{ cwd?, env?, packageRoot?, home?, probeTimeoutMs? }`, `ports?` | `DoctorReport` (`pdd.doctor.v1`) | `diagnoseHostInstalls`, `hasClaudePluginInstall` | None |
| `formatDoctorReport` | `report`, `{ home? }` | Newline-terminated plain-text summary | — | None |
| `runDoctor` | `{ cwd?, env?, packageRoot?, home?, json = false, probeTimeoutMs? }`, `ports?` | `{ exitCode, report, output }` (writes to `ports.stdout` when provided) | `collectDoctorReport`, `formatDoctorReport` | None |

`DoctorReport` (`pdd.doctor.v1`) fields:

| Field | Type / Shape |
|---|---|
| `schema_version` | `'pdd.doctor.v1'` |
| `ok` | `boolean` (`true` when `exit_code` is `0`) |
| `exit_code` | `0` or `1` |
| `summary` | `{ issues: number, advisories: number }` |
| `checks` | `{ runtime, installs, skills, mcp, gh }` |
| `findings` | Array of `{ check, severity: 'error' | 'warn' | 'advisory', code, message, path: string | null, remediation: string | null }` |
| `remediations` | Deduplicated array of actionable remediation command strings |

## Caller navigation

[CLI](pdd-cli.prompt.md) dispatches `pdd doctor [--json]` to this module.
