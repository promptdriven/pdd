# Global PDD CLI updater

Safely updates user-owned global `pdd` installations across npm, Volta, standalone native binaries, `uv tool`, and `pipx`, refreshes `@promptdriven/runtime-client`, delegates post-update skill and stale-MCP sync to the new binary, and warns about competing host installs.

Running an updater against a Git checkout, a root-owned prefix, or the wrong package manager can break a developer's environment or strip away native binaries. Channel-aware guards, optional native-binary preservation, and post-update verification keep global upgrades safe and reversible.

**In short**
- Starts when a person runs `pdd update` (optionally with `--dry-run`).
- Limits: post-update `setup --update` times out at 60 seconds; refuses Git checkouts, plain `pip`, `pnpm`, `npx`, local `node_modules/`, foreign/root prefixes, and `--main`.
- When it says no: it exits `1` with four-part remediation (never suggesting `sudo pdd update`), or exits `2` on unsupported flags like `--main`.

![Inputs, outputs and dependencies of cli/cli-update](cli-update.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_cli_update` | `{ cwd, env, package_root?, dry_run: bool }` | `{ exit_code: int }` | `unowned_prefix`, `git_checkout_refused`, `npm_failed`, `native_binary_missing` | `install-kind.classify_install_kind`, `install-kind.npm_command_for_install`, `release-notice.pick_latest_release`, `path-diagnostic.format_host_install_warnings`, `skills-install.sync_owned_user_skills`, `process.spawn`, `http.get` |

## External ports

- `process.spawn`
- `http.get`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [PATH, multi-manager, and cross-shell install diagnostics](path-diagnostic.prompt.md)
- [Cached CLI release notice](release-notice.prompt.md)
- [Global PDD skill installation and automatic sync](skills-install.prompt.md)
- [InstallState](../../contracts/setup.md#installstate)
- [PathDiagnostic](../../contracts/cli.md#pathdiagnostic)

</details>

## One upgrade with Tessa

Tessa runs `pdd update` on her user-owned global npm installation. PDD classifies her install, checks GitHub releases, and confirms the npm `latest` version matches via `npm view @promptdriven/pdd@latest version --json --prefer-online`. It installs the new release with `--include=optional` so her platform-native binary stays intact, and verifies the native binary matches the new version. Next it clears `release-check.json`, refreshes `@promptdriven/runtime-client@latest` into `~/.pdd/runtime-client/current`, and runs `setup --update` using the newly installed `pdd` executable. It prints any competing-install warnings to `stderr` and exits `0`.

## Safety guards and package-manager channels

**The updater never mutates Git checkouts, foreign or root-owned prefixes, or unsupported package-manager stores, and never suggests `sudo pdd update`.**

Read how each install kind is handled:

| Install kind | Action |
|---|---|
| Git checkout | Refused with `git_checkout_refused` and exit `1` |
| Foreign or root-owned prefix, `pnpm` global store, `npx` cache, local `node_modules/`, or plain `pip` wheel | Refused with exit `1` and four-part remediation (`pip install -U pdd-cli` for plain `pip`; user-prefix migration defaults to `~/.npm-global`, or `~/.local/npm-global` if already at `~/.npm-global`) |
| User-owned `uv tool` or `pipx` wheel | Runs `uv tool upgrade pdd-cli` or `pipx upgrade pdd-cli` (or prints the exact command on `--dry-run`); never overwrites a wheel binary with a standalone release asset |
| User-owned npm or Volta | Checks GitHub via `pick_latest_release`, confirms npm `latest` via `npm view @promptdriven/pdd@latest version --json --prefer-online` (accepting a JSON string or 1-element array), and installs with `--include=optional` |
| Standalone native binary | Updates the user-owned standalone binary from the published release |

If npm still lags behind a brand-new GitHub release, the updater reports that the release is still publishing rather than falling back to a Git source install. Volta installs omit `--prefix`, scrub Volta environment variables, and migrate legacy unscoped Volta `pdd` by uninstalling `pdd` before installing `@promptdriven/pdd`. On `EEXIST`, the updater prints four-part remediation naming the conflicting `bin/pdd` path and `npm uninstall -g pdd`. Passing `--main` exits `2` with the one-line `cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts` hint.

For example: Tessa runs `pdd update` while her global npm prefix is `/usr/local` owned by root; PDD refuses with `unowned_prefix`, exits `1`, and shows migration steps to `~/.npm-global` without ever suggesting `sudo pdd update`.

## Running the update and post-update sync

### `run_cli_update`

Classifies the install, checks the latest release, performs the channel-appropriate upgrade (or prints the plan when `dry_run` is `true`), refreshes `@promptdriven/runtime-client`, syncs skills and stale MCP entries, and warns about competing installs.

**Post-update skill and stale-MCP sync always delegates to the newly installed executable so newly bundled skills apply immediately.**

After a successful update (or up-to-date check), it clears cached `release-check.json` and refreshes `@promptdriven/runtime-client@latest` into `~/.pdd/runtime-client/current` (failing open when offline). It then invokes the newly installed executable with `setup --update` (`PDD_NO_UPDATE_CHECK=1`, 60-second timeout); if an older binary exits `2` on unknown `--update`, it retries once with `setup --upgrade` and falls back to local skill sync if needed. Finally it runs `format_host_install_warnings` fail-open to `stderr`. Exit codes are `0` on a clean update or up-to-date sync, `1` on install refusal or failed upgrade or sync, and `2` on unsupported flags such as `--main`.

For example: npm finishes upgrading `@promptdriven/pdd`, but the optional native binary package is absent afterward; the version verification fails with `native_binary_missing` and exits `1`.

It says no when:

- the install prefix is owned by root or another user, or sits in an unsupported store (`pnpm`, `npx`, local `node_modules/`, plain `pip`) → `unowned_prefix`
- `pdd` is running from a Git checkout → `git_checkout_refused`
- npm, Volta, `uv tool`, or `pipx` upgrade returns a failure or hits `EEXIST` → `npm_failed`
- the platform-native binary is missing or does not match the installed CLI version after upgrade → `native_binary_missing`
