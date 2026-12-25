# Global PDD CLI updater and companion tool installer

Updates user-owned global `pdd` installations and installs optional companion tools such as `herdr`.

Running an updater against a Git checkout, a root-owned prefix, or the wrong package manager can break a developer's environment or strip away native binaries. Channel-aware guards, optional native-binary preservation, safe repeat companion checks, and post-update verification keep global installs safe and reversible.

**In short**
- Starts in the background after eligible interactive commands, or on demand with `pdd update` or `pdd install herdr`.
- Automatic checks run at most once every `24` hours per supported installation. Standalone upgrades require a verified SHA-256 digest and an atomic swap.
- A failed automatic update leaves the installed CLI usable and preserves the command's output and exit code. Manual updates and tool installs report their own errors.

![Inputs, outputs and dependencies of cli/cli-update](../../.pdd/cards/cli/cli-update.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_auto_update` | `{ eligible_command: bool, interactive: bool, stdin_tty: bool, stdout_tty: bool, stderr_tty: bool, env, install_kind: text, writable: bool, elapsed_seconds?: int, busy?: bool }` | `{ start: bool, wait: bool }` | — | — |
| `apply_auto_update` | `{ install_kind: text, current_version: text, candidate?, command_result: {stdout: text, stderr: text, exit_code: int} }` | `{ installed_version: text, command_result }` | — | `install.activate` |
| `run_cli_update` | `{ cwd, env, package_root?, dry_run: bool, json?: bool }` | `{ exit_code: int }` | `unowned_prefix`, `git_checkout_refused`, `npm_failed`, `native_binary_missing` | `install-kind.classify_install_kind`, `install-kind.npm_command_for_install`, `release-notice.pick_latest_release`, `path-diagnostic.format_host_install_warnings`, `skills-install.sync_owned_user_skills`, `cli-update.preview_runtime_client_update`, `process.spawn`, `http.get` |
| `preview_runtime_client_update` | `{ active_version?: text, active_source?: "managed" \| "bundled" \| "override" \| "none", override_path?: text, registry_versions?: text[], registry_available: bool, hint_version?: text, no_install?: bool }` | `{ status: "update_available" \| "up_to_date" \| "override" \| "install_disabled" \| "check_unavailable", active_version: text or null, active_source: text, latest_compatible: text or null, apply_command: text or null, line: text, writes_marker: bool, writes_files: bool }` | — | — |
| `run_install_tool` | `{ tool?: text, dry_run: bool, json: bool, yes?: bool, interactive?: bool, cwd, env }` | `{ exit_code: int, ok: bool, tool?, installed: bool, version?, path?, platform, command?, executed: bool, error? }` | `unsupported_tool`, `confirmation_required`, `install_failed` | `process.spawn` |

## External ports

- `process.spawn`
- `http.get`
- `install.activate`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [PATH, multi-manager, and cross-shell install diagnostics](path-diagnostic.prompt.md)
- [Cached CLI release notice](release-notice.prompt.md)
- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [InstallState](../../contracts/setup.md#installstate)
- [PathDiagnostic](../../contracts/cli.md#pathdiagnostic)

</details>

## An update while Tessa works

Tessa runs `pdd test` in a terminal using her user-owned standalone `0.2.3` binary. The test command returns its normal result and a background check finds the stable `0.2.4` release. PDD verifies the downloaded executable's SHA-256 digest and replaces the installed binary atomically. Tessa's next invocation uses `0.2.4`.

### `plan_auto_update`

**An eligible terminal command can start a quiet background update without waiting for any network, download, or install work.**

```mermaid
flowchart TD
  A["CLI command finishes"] --> B{"Automatic check allowed?"}
  B -- No --> C["Keep command result"]
  B -- Yes --> D["Check in background"]
  D --> E{"Newer verified release?"}
  E -- No --> F["Keep installed CLI"]
  E -- Yes --> G{"Safe activation succeeds?"}
  G -- No --> F
  G -- Yes --> H["Use new CLI next time"]
```

Use the automatic update in place of the warn-only release notice for eligible invocations of supported installs. Eligibility starts with the interactive CLI routes that previously offered a post-command release notice, including `pdd test`. Help, version probes, offline commands, explicit installation or maintenance commands such as `pdd update`, MCP, and machine-readable modes such as `--json` cannot start an automatic update. Those invocations retain their existing behavior.

The invocation must be interactive and all three streams must be terminals. Skip before any automatic-update I/O when `PDD_NO_AUTO_UPDATE=1`, `PDD_NO_UPDATE_CHECK=1`, or `PDD_PATH_PROBE=1`, or when `CI`, `CONTINUOUS_INTEGRATION`, `GITHUB_ACTIONS`, `GITLAB_CI`, `BUILDKITE`, `TF_BUILD`, `PDD_AGENT_SESSION`, or `PDD_AUTOPILOT_CONTEXT` is set, even to an empty value. The automatic opt-out leaves explicit `pdd update` available.

Classify the active executable with the existing install-kind safety rules. The normalized supported kinds are `npm`, `volta`, `uv`, `pipx`, and `standalone`. Use `uv` or `pipx` for a managed PyPI wheel and `pip` for a plain PyPI wheel. Unknown, ambiguous, ephemeral, project-local, and foreign or root-owned installs never reach the update source. A writable, user-owned install is required. Restricted installations can still use the existing manual notice where allowed by its own guards.

Return `start: true` only when eligible, supported, writable, idle, and due. A missing `elapsed_seconds` means no previous attempt. An elapsed time of `0` through `86399` seconds suppresses a retry, and `86400` seconds makes the installation due. Treat a future timestamp as due. Return `start: false` otherwise and `wait: false` in all cases. Record attempts even when the source is offline. Only one automatic or manual upgrade may change the same installation at a time. If PDD cannot safely record the attempt or claim the installation, it skips the update.

### `apply_auto_update`

**The background updater activates only a strictly newer stable release for the same installation and preserves the command's stdout, stderr, and exit code exactly.**

Candidate discovery and staging run with bounded timeouts in the background. The checkable operation receives those external results as `candidate`, with `null` or omission for an unavailable candidate. A candidate carries `version` and `source`. Accept a stable SemVer only. A draft, prerelease, equal version, or older version never changes the install. The channel determines which source, preparation, and activation are allowed:

| Install kind | Source | Activation |
|---|---|---|
| `npm` or `volta` | `npm` | Use the detected npm or Volta manager and prefix rules. Require the selected GitHub release to be published at the same version on npm. Keep the platform-native optional package with `--include=optional`. |
| `uv` | `pypi` | Use `uv tool upgrade pdd-cli` for the existing managed tool. |
| `pipx` | `pypi` | Use `pipx upgrade pdd-cli` for the existing managed tool. |
| `standalone` | `github` | Download the direct `pdd` executable for the current OS and architecture from the official `promptdriven/pdd` GitHub Releases download hosts. |

Package-managed candidates require `integrity_verified: true` from the package manager after staged package verification. The selected version must be the version staged and verified. The manager must preserve the old working installation on failure and keep ownership of the launcher and package. Skip if the channel cannot provide that guarantee. Automatic updates skip migrations that require uninstalling the working package first.

Standalone candidates require `executable: true` and a matching `expected_sha256` and `downloaded_sha256`. The expected digest must come from the trusted release metadata for that exact platform asset. Compare the two 64-digit hexadecimal SHA-256 values without regard to letter case. Reject missing or malformed digests, archives, wrappers, wrong-platform assets, and downloads or redirects outside trusted release hosts. Check the staged bytes and their executable format before changing the installed path. Atomically replace the executable on the same filesystem so any invocation sees a complete old or new binary. Preserve executable permissions and leave the installed path intact if an atomic replacement is unavailable.

Call `install.activate` with `{ install_kind, version }` only for a verified candidate. It reports `{ ok: true }` after activation succeeds or `{ ok: false }` on failure. Recheck ownership and installed version before activation so concurrent or manual updates cannot redirect the swap or cause a downgrade. On success return the candidate as `installed_version`. An offline source, a checksum mismatch, an install or permission error, or any other failure leaves `installed_version` at `current_version`, discards staged files, and adds no automatic-update output. The original command remains in the current process and returns its original `command_result` even if the update fails.

## One upgrade with Tessa

Tessa runs `pdd update` on her user-owned global npm installation. PDD classifies her install, checks GitHub releases, and confirms the npm `latest` version matches via `npm view @promptdriven/pdd@latest version --json --prefer-online`. It installs the new release with `--include=optional` so her platform-native binary stays intact, and verifies the native binary matches the new version. PDD clears `release-check.json` and runs `setup --update` using the newly installed executable. The managed runtime-client refresh installs the exact release selected by the preview rules. PDD prints any competing-install warnings to `stderr` and exits `0`.

## Safety guards and package-manager channels

**The updater never mutates Git checkouts, foreign or root-owned prefixes, or unsupported package-manager stores, and never suggests `sudo pdd update`.**

Read how each install kind is handled:

| Install kind | Action |
|---|---|
| Git checkout | Refused with `git_checkout_refused` and exit `1` |
| Foreign or root-owned prefix, `pnpm` global store, `npx` cache, local `node_modules/`, or plain `pip` wheel | Refused with exit `1` and four-part remediation (`pip install -U pdd-cli` for plain `pip`; user-prefix migration defaults to `~/.npm-global`, or `~/.local/npm-global` if already at `~/.npm-global`) |
| User-owned `uv tool` or `pipx` wheel | Runs `uv tool upgrade pdd-cli` or `pipx upgrade pdd-cli` (or prints the exact command on `--dry-run`); never overwrites a wheel binary with a standalone release asset |
| User-owned npm or Volta | Checks GitHub via `pick_latest_release`, confirms npm `latest` via `npm view @promptdriven/pdd@latest version --json --prefer-online` (accepting a JSON string or 1-element array), and installs with `--include=optional` |
| Standalone native binary | Updates the user-owned standalone binary from a verified direct `pdd` release asset for this platform |

A release can list `pdd-codex`, `pdd-claude`, and `pdd-agy` assets before the main binary. Skip all wrapper assets when choosing the standalone `pdd` binary. Automatic replacement requires a direct binary for the current OS and architecture, with a download URL at a trusted release host. The downloaded file must have a recognized executable format and match the release SHA-256 digest. If verification fails or the release has only an archive for this platform, show manual download instructions and leave the installed executable in place.

If npm still lags behind a brand-new GitHub release, the updater reports that the release is still publishing rather than falling back to a Git source install. Volta installs omit `--prefix`, scrub Volta environment variables, and migrate legacy unscoped Volta `pdd` by uninstalling `pdd` before installing `@promptdriven/pdd`. On `EEXIST`, the updater prints four-part remediation naming the conflicting `bin/pdd` path and `npm uninstall -g pdd`. Passing `--main` exits `2` with the one-line `cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts` hint.

For example: Tessa runs `pdd update` while her global npm prefix is `/usr/local` owned by root; PDD refuses with `unowned_prefix`, exits `1`, and shows migration steps to `~/.npm-global` without ever suggesting `sudo pdd update`.

## Running the update and post-update sync

### `run_cli_update`

Classifies the install, checks the latest release, performs the channel-appropriate upgrade (or prints the plan when `dry_run` is `true`), refreshes `@promptdriven/runtime-client`, syncs skills and stale MCP entries, and warns about competing installs.

**Post-update skill and stale-MCP sync always delegates to the newly installed executable so newly bundled skills apply immediately.**

After a successful update (or up-to-date check), it clears cached `release-check.json` and invokes the newly installed executable with `setup --update` (`PDD_NO_UPDATE_CHECK=1`, 60-second timeout). If an older binary exits `2` on unknown `--update`, it retries once with `setup --upgrade` and falls back to local skill sync if needed. It runs `format_host_install_warnings` fail-open to `stderr`. The explicit update refreshes `@promptdriven/runtime-client` into `~/.pdd/runtime-client/current` using the exact version selected by the same registry rules as the preview. An unavailable release leaves the managed installation intact. A `PDD_RUNTIME_CLIENT_PATH` override stays in effect even when the managed installation is refreshed. Exit codes are `0` on a clean update or up-to-date sync, `1` on install refusal or failed upgrade or sync, and `2` on unsupported flags such as `--main` and `--check`.

On explicit `pdd update --dry-run`, PDD reports the CLI update status and the managed `@promptdriven/runtime-client` preview separately by calling `preview_runtime_client_update`, so an already current CLI (such as `pdd 0.2.6 is already up to date.`) never hides an available managed runtime-client release during the 24-hour background cooldown. When `dry_run` is `true`, the command preserves the installed client (`~/.pdd/runtime-client/current`), bundled and installed skills, `release-check.json`, and the daily background check timestamp (`last-npm-check`). Normal interactive commands keep their existing 24-hour background schedule.

With `--json`, the preview writes one JSON object to stdout with `cli` and `runtime_client` entries. `cli` includes `exit_code`, `from_version`, and `to_version` from the CLI release check, with `null` for unknown versions. `runtime_client` contains the fields returned by `preview_runtime_client_update`. The CLI release check retains its exit code, and the runtime-client result is reported even if the CLI check fails. `--json` also selects this read-only preview when used alone with `pdd update`.

For example: npm finishes upgrading `@promptdriven/pdd`, but the optional native binary package is absent afterward; the version verification fails with `native_binary_missing` and exits `1`.

It says no when:

- the install prefix is owned by root or another user, or sits in an unsupported store (`pnpm`, `npx`, local `node_modules/`, plain `pip`) → `unowned_prefix`
- `pdd` is running from a Git checkout → `git_checkout_refused`
- npm, Volta, `uv tool`, or `pipx` upgrade returns a failure or hits `EEXIST` → `npm_failed`
- the platform-native binary is missing or does not match the installed CLI version after upgrade → `native_binary_missing`

### `preview_runtime_client_update`

Previews whether a compatible managed `@promptdriven/runtime-client` update is available for `pdd update --dry-run` without changing any files or timestamps.

**A runtime-client preview is read-only and recommends the same selected release as `pdd update` when that release is newer than the active client.**

Always return `writes_marker: false` and `writes_files: false`. Normalize a missing or `null` `active_version` to `null` and a missing or `null` `active_source` to `"none"`. Echo the normalized `active_version` and `active_source` in every response (with `active_source` set to `"override"` in case 1).

Check these cases from top to bottom and stop at the first match:

| # | Case | Returned fields |
|---|---|---|
| 1 | `active_source` is `"override"`, or `override_path` is a non-empty string | `status: "override"`, `active_source: "override"`, `latest_compatible: null`, `apply_command: null`; `line` states that `@promptdriven/runtime-client` is pinned by `PDD_RUNTIME_CLIENT_PATH` (naming `active_version` when present and `override_path` when provided) and includes `` The override stays in effect after `pdd update`. `` |
| 2 | `no_install` is `true` (`PDD_RUNTIME_CLIENT_NO_INSTALL=1`) | `status: "install_disabled"`, `latest_compatible: null`, `apply_command: null`; `line` states that managed `@promptdriven/runtime-client` updates are disabled by `PDD_RUNTIME_CLIENT_NO_INSTALL=1` (naming `active_version` and `active_source` when present) |
| 3 | `registry_available` is `false` | `status: "check_unavailable"`, `latest_compatible: null`, `apply_command: null`; `line` states that the `@promptdriven/runtime-client` update check could not be completed (naming `active_version` and `active_source` when present, such as `Runtime client: @promptdriven/runtime-client@2.5.0 (managed) — update check could not be completed.`) |
| 4 | `registry_available` is `true` | Use the selected version below as `latest_compatible`, or `null` if no release qualifies |

A valid `hint_version` from `PDD_RUNTIME_CLIENT_HINT_VERSION` takes precedence. Trim whitespace and accept an optional `v` or `V` prefix. A hint must be a SemVer in `>=2.2.0 <3.0.0` and may name a prerelease within that range. Look up the exact hinted version. A failed lookup returns `check_unavailable` as in case 3. With an absent or invalid hint, select the highest strict `MAJOR.MINOR.PATCH` stable release in `registry_versions` within `>=2.2.0 <3.0.0`. Use ASCII digits only and skip strings with leading zeros, a `v` prefix, prerelease or build suffixes, or invalid syntax. A missing list is empty. The npm `latest` tag has no effect on the selection.

In case 4, pick the outcome from `latest_compatible` and `active_version`:

- If `latest_compatible` is non-null and either `active_version` is `null` or `latest_compatible` is strictly newer than `active_version` by numeric SemVer comparison, return `status: "update_available"`, `apply_command: "pdd update"`, and `line` reporting the active client version and source (or `not installed` when `active_version` is `null`), the available `latest_compatible` version, and `pdd update` (such as `Runtime client: @promptdriven/runtime-client@2.5.0 (managed) -> 2.6.0 available. Run \`pdd update\` to apply.`).
- Otherwise, if `active_version` is non-null, return `status: "up_to_date"`, `apply_command: null`, keep the selected `latest_compatible` (or `null` if none qualified), and set `line` to `Runtime client: @promptdriven/runtime-client@<active_version> (<active_source>) is up to date.`.
- Otherwise (both `active_version` and `latest_compatible` are `null`), return `status: "check_unavailable"`, `apply_command: null`, and `line` stating that no compatible `@promptdriven/runtime-client` release was found and the check could not be completed.

For example: Tessa has `active_version: "2.5.0"` (`active_source: "managed"`) and `registry_versions: ["2.5.0", "2.6.0", "2.7.0-beta.1", "3.0.0"]` with `registry_available: true`; `preview_runtime_client_update` returns `status: "update_available"`, `latest_compatible: "2.6.0"`, `apply_command: "pdd update"`, `writes_marker: false`, `writes_files: false`, and `line` naming `2.5.0`, `2.6.0`, and `pdd update`.

## Optional companion tool installer

### `run_install_tool`

Installs an optional companion tool (`herdr` for Herdr Mission-Control) using its official platform installer, or reports what would run under `--dry-run`.

**When `herdr` is already on `PATH` (or `~/.local/bin/herdr` on Unix), doing it twice changes nothing and never re-runs the installer.**

The tool name is normalized case-insensitively and accepts `herdr` only. On Linux and macOS the installer downloads to a temporary file before running so a `curl` failure is never masked by a pipeline: `(set -eu; tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT; curl -fsSL https://herdr.dev/install.sh -o "$tmp"; sh "$tmp")`. On Windows it downloads to a temporary `.ps1` file under PowerShell (`powershell -NoProfile -ExecutionPolicy Bypass -c "$ErrorActionPreference = 'Stop'; $tmp = [System.IO.Path]::Combine([System.IO.Path]::GetTempPath(), \"herdr-install-$([guid]::NewGuid()).ps1\"); try { Invoke-WebRequest -UseBasicParsing -Uri 'https://herdr.dev/install.ps1' -OutFile $tmp; & $tmp; if ($LASTEXITCODE) { exit $LASTEXITCODE } } finally { Remove-Item -Force -ErrorAction SilentlyContinue $tmp }"`). Because outer PowerShell expands `$tmp` and `$LASTEXITCODE` inside double quotes, plain-text prompts, dry-run output, and manual retry hints on Windows explicitly state to run that command from Command Prompt (`cmd.exe`).

When `herdr` is already present, PDD reads `herdr --version` best-effort (skipping even the version probe under `--dry-run`), prints its path and version, hints `herdr update`, and exits `0` with `executed: false`. Under `--dry-run`, PDD makes no shell or network calls and prints the detected install state and platform command with exit `0` and `executed: false`.

When `herdr` is not installed and `--dry-run` is false, explicit consent is always required before downloading or executing the remote installer:
- When `yes` is `true` (`--yes`), PDD executes the platform installer without prompting.
- When `yes` is false or omitted, `interactive` is `true` (an interactive terminal with `CI` unset/empty), and `json` is `false`, PDD displays the exact command and prompts `Run installer? [y/N] `; declining prints `Canceled. herdr was not installed.` and exits `0` with `ok: true`, `installed: false`, and `executed: false`.
- When `yes` is false or omitted and either `interactive` is `false` (piped stdin, non-TTY stdout, or any non-empty `CI` env var, including whitespace-only strings) or `json` is `true`, PDD **fails closed** with `confirmation_required` (`exit_code: 2`, `ok: false`, `installed: false`, `executed: false`, zero subprocess or network calls) and tells the caller to re-run interactively, pass `--yes`, or pass `--dry-run`.

Under `--json`, stdout carries only the structured JSON payload (`ok`, `tool`, `installed`, `version`, `path`, `platform`, `command`, `executed`, and `error` on failure; usage errors for missing or unsupported tools also include `ok: false`, `installed: false`, `executed: false`, `tool`, `supported_tools`, `platform`, and `error`) and never installer subprocess output or interactive prompts.

For example: Tessa runs `pdd install herdr --dry-run --json` on Linux before installing Herdr; PDD returns `installed: false`, `executed: false`, the `mktemp` Linux install command, and exit `0`. Running `pdd install herdr` with piped stdin (`interactive: false`, `yes: false`) or `pdd install herdr --json` (`yes: false`) when `herdr` is absent refuses with `confirmation_required` (`exit_code: 2`, `ok: false`, `executed: false`, `error` naming `--yes` and `--dry-run`) without running `curl`.

It says no when:

- the tool name is missing or not `herdr` → `unsupported_tool` (exit `2`, listing supported tools)
- `herdr` is not installed, `dry_run` is `false`, `yes` is `false` (or omitted), and either `interactive` is `false` (or non-empty `CI` in `env`) or `json` is `true` → `confirmation_required` (exit `2`, `ok: false`, `executed: false`, telling the caller to pass `--yes` or `--dry-run`)
- the official installer exits non-zero, times out after 180 seconds, or `herdr` is still missing afterward → `install_failed` (exit `1` with manual retry command)
