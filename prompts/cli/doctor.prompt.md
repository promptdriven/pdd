# Host health check and clean uninstall

Runs a fast, strictly read-only health check across the local `pdd` install, shell `PATH`, skills, agent MCP configs, and GitHub sign-in, and cleanly previews or removes PDD-managed files on uninstall.

A health check that writes files or triggers logins makes a broken machine worse and surprises scripts. Uninstall must remove PDD-managed files cleanly without ever harming a person's own skills, personal agent data, or repository files.

**In short**
- Starts when a person runs `pdd doctor` to inspect their machine or `pdd uninstall` to preview or clean up PDD-managed files.
- Limits: every diagnostic probe finishes within 1,500 ms; `pdd doctor` runs 6 checks and writes zero files.
- When it fails: `pdd doctor` exits `1` for actionable issues and `0` for advisories only; `pdd uninstall` returns `io_error` if cleanup cannot write or delete a managed path.

![Inputs, outputs and dependencies of cli/doctor](doctor.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `collect_doctor_report` | `{ cwd, env, package_root?, home?, probe_timeout_ms? }` | [DoctorReport](../../contracts/setup.md#doctorreport) | — | `install-kind.classify_install_kind`, `path-diagnostic.diagnose_host_installs`, `skills-install.find_skills`, `agent-mcp-setup.plan_agent_mcp`, `fs.read`, `process.spawn` |
| `format_doctor_report` | `{ report, home? }` | `{ text: text }` | — | — |
| `run_doctor` | `{ cwd, env, package_root?, home?, json: bool }` | `{ exit_code: int, report, output: text }` | — | `collect_doctor_report`, `format_doctor_report` |
| `run_uninstall` | `{ env, dry_run: bool, yes: bool }` | [UninstallPlan](../../contracts/setup.md#uninstallplan) | `io_error` | `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`
- `process.spawn`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [PATH, multi-manager, and cross-shell install diagnostics](path-diagnostic.prompt.md)
- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [Register PDD MCP tools with coding agents](agent-mcp-setup.prompt.md)
- [DoctorReport](../../contracts/setup.md#doctorreport)
- [UninstallPlan](../../contracts/setup.md#uninstallplan)
- [PrerequisiteProbe](../../contracts/setup.md#prerequisiteprobe)
- [PathDiagnostic](../../contracts/cli.md#pathdiagnostic)
- [SkillRoot](../../contracts/setup.md#skillroot)
- [McpRegistration](../../contracts/setup.md#mcpregistration)

</details>

## One machine check from start to end

Sam runs `pdd doctor` after updating `pdd` on her laptop. All six probes finish in under a second without writing a single byte to `$HOME`, `$PDD_STATE_DIR`, or her project folder. Five checks pass cleanly, while the skills check spots an outdated `/pdd` copy in `~/.codex/skills`. `pdd doctor` prints a plain report with `~`-shortened paths, lists `fix: pdd setup`, and exits `1`.

## Six read-only diagnostic checks

Every `pdd doctor` run is strictly read-only: it never creates, writes, changes permissions on, renames, or deletes any file in `$HOME`, `$PDD_STATE_DIR`, or `cwd`. **Each probe is capped at `1500` ms, never crashes on missing shells, missing `$HOME`, empty files, bad JSON or TOML, or symlinks, and never spawns `gh` unless `GH_TOKEN`, `GITHUB_TOKEN`, or a `hosts.yml` file already exists.**

Always set `GH_NO_UPDATE_NOTIFIER=1` when probing `gh` so `gh` creates no state directories on disk.

The six checks in `pdd.doctor.v1` are:

1. `runtime`: running `pdd` version, install kind, canonical binary path, `runtime_engine: "rust"`, and informational Node version (`ok` when readable, else `error`).
2. `version_pin`: compares the running `pdd` version against optional top-level `cli_version` and `min_cli_version` in the nearest regular `pdd.json` file, reporting `cli-version-drift` or `invalid-cli-version-constraint` as an actionable `warn`.
3. `installs`: calls `diagnose_host_installs` with `check_login_shells: true`; `ok` when no conflict exists, else actionable `warn` with per-conflict cleanup commands.
4. `skills`: inspects global skill roots read-only through `find_skills` (respecting Claude plugins), flagging missing primary, stale, or retired skills with exact fixes (`pdd setup` for marked copies, `npx skills add` for unmarked stale copies, manual removal for unmarked retired folders), and flagging installed PDD skills whose strict SemVer is strictly newer than the running CLI (inspecting both `.pdd-skill.json` and `SKILL.md` `pdd-skills:` frontmatter and using the newer SemVer so an older marker never masks newer frontmatter) with a deduplicated `skills-newer-than-cli` finding across roots per installed version (naming both versions) and fix `pdd upgrade`.
5. `mcp`: classifies each detected agent (`Codex`, `Claude Code`, `Gemini`, `Antigravity`) as `ok`, `symlink` (advisory only), `missing`, `stale`, `empty` (0-byte, whitespace, or BOM JSON pointing to `pdd setup --yes`), or `malformed`, `unreadable`, or `non-regular`.
6. `gh`: checks `GH_TOKEN`, `GITHUB_TOKEN`, or bounded `gh auth token`. Missing or signed-out `gh` is strictly `advisory` because offline PDD works without `gh`.

For example: Sam has no `gh` sign-in and a symlinked Codex MCP file, with all other checks healthy. Both findings are advisories, so `summary.issues` is `0`, `ok` is `true`, and `pdd doctor` exits `0`.

## Running checks, formatting, and uninstalling

### `collect_doctor_report`

Runs all six read-only host checks and returns a structured `pdd.doctor.v1` [DoctorReport](../../contracts/setup.md#doctorreport). **The report sets `ok: true` and `exit_code: 0` whenever `summary.issues` is `0`, even if advisories exist.**

Populates `ok`, `exit_code`, `summary: { issues, advisories }`, `checks`, `findings`, and deduplicated `remediations`.

### `format_doctor_report`

Turns a [DoctorReport](../../contracts/setup.md#doctorreport) into clean plain terminal text. **Output contains zero ANSI escape sequences, shortens home directory prefixes to `~`, sanitizes untrusted file text, and deduplicates `fix:` lines.**

For example: two skill roots both suggest `pdd setup`. `format_doctor_report` prints `fix: pdd setup` once instead of repeating it.

### `run_doctor`

Collects the diagnostic report, renders plain text or `pdd.doctor.v1` JSON to `stdout`, and returns `{ exit_code, report, output }`. **Both exit `0` (healthy) and exit `1` (actionable issues) write the complete report to `stdout`, while invalid arguments exit `2`.**

### `run_uninstall`

Previews and cleans up PDD-managed skill folders, PDD MCP server entries, managed runtime-client cache, local PDD state directories, and legacy shell auto-switch blocks. **Unrelated user skills, other MCP servers, developer Git checkouts, personal `~/.claude` or `~/.codex` data, and repository files are never touched.**

When `dry_run` is `true`, it returns the full [UninstallPlan](../../contracts/setup.md#uninstallplan) without modifying or deleting anything.

It says no when:

- reading or deleting a managed path fails with a filesystem error → `io_error`

For example: Sam runs `pdd uninstall --dry-run`. She sees the exact PDD skill folders and MCP blocks slated for removal, her own custom skill in `~/.codex/skills/my-helper` is listed as skipped, and zero files change on disk.
