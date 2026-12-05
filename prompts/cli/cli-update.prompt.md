# Global PDD CLI updater

Own `src/setup/cli-update.mjs`. The Rust npm/Volta updater in `crates/pdd-setup/src/install/update.rs` follows the same contract. Export `detectGlobalInstallPrefix(packageRoot, ports)`, `classifyInstallKind(packageRoot, ports)`, `hasLegacyUnscopedPdd(prefixOrInstall, ports)`, `resolveReleaseUpdateTarget(options)`, `resolveMainCommitTarget(options)`, and `runCliUpdate(options, ports)`.

## Domain decisions

- **Zero Autopilot dependency:** lives in Layer-1 `setup` (`src/setup/cli-update.mjs`), importing only `src/setup/*`, `src/shared/*`, `src/release-notice.mjs`, and Node stdlib.
- **Install safety guards & Volta support (via `src/shared/install-kind.mjs`):**
  - Never mutate a Git checkout (`packageRoot/.git` present), PyPI `pdd-cli` wheel (`site-packages/(pdd|pdd_cli|pdd-cli)` or `dist-packages/...` → advise `pip install -U pdd-cli`), `pnpm` global store (`/.pnpm/` or `/pnpm/global/` → advise `pnpm add -g @promptdriven/pdd@latest`), ephemeral `npx` cache (`/_npx/` → advise `npm install -g @promptdriven/pdd && pdd setup`), local project `node_modules/` (parent directory holds `package.json` → advise `npm install @promptdriven/pdd@latest`; never check `prefix/.git` because Apple Silicon Homebrew `/opt/homebrew/.git` is a valid global npm prefix!), or foreign/root-owned prefix.
  - Accept both user-owned `npm-global` and user-owned Volta (`<voltaHome>/tools/image/packages/(@promptdriven/pdd|pdd)(?:/...)?`) installations.
  - Return a clear 4-part remediation message (shortening checkout paths under `$HOME` with `shortenHomePath`) on refusal and exit `1` without invoking `npm`.
- **Volta-safe update and legacy unscoped migration:**
  - For Volta installations, invoke `<voltaHome>/bin/npm` (or `<voltaHome>/bin/npm.cmd` on Windows) **without `--prefix`** and with `_VOLTA_TOOL_RECURSION`, `VOLTA_UNSAFE_GLOBAL`, and `npm_config_prefix` stripped from child env (and `VOLTA_HOME` set to `<voltaHome>`) so Volta updates `tools/user/{packages,bins}/*.json` and `<voltaHome>/bin/` shims atomically.
  - When a Volta install is legacy unscoped `pdd` (`packages/pdd`), trigger migration even at the same version: first uninstall `pdd` via Volta `npm uninstall -g --ignore-scripts --no-audit --no-fund pdd` (no `--prefix`), then install `@promptdriven/pdd` (no `--prefix`), and re-resolve `targetPkgRoot` under `<voltaHome>/tools/image/packages/@promptdriven/pdd`.
  - All manual recovery commands for Volta omit `--prefix` (never print `--prefix <volta-image-dir>`).
- **Release updates use npm packages:**
  - Check the newest GitHub release with `pickLatestRelease`. When it is newer than the installed version or a Volta migration is needed, read the npm registry's `latest` version with `npm view @promptdriven/pdd@latest version --json --prefer-online` through the configured npm/Volta executable. Validate that the reply is a stable numeric version before building an install spec.
  - If npm serves an older version than the new GitHub release, say that the new version is still publishing and to try again in a few minutes. Install the available registry version if it is newer than the current version, or migrate a legacy Volta package when that registry version is at least current. Otherwise keep the installed version and sync its skills. When npm has no latest version (a successful blank reply, `E404`, or `ETARGET`), keep the current installation and show the publishing message. Any other lookup failure or malformed version exits 1 before install or uninstall. Release updates never install GitHub source after an npm error. Keep the standalone native updater's verified prebuilt release asset path.
  - On `--main`, resolve the 40-hex commit SHA of `promptdriven/pdd` `main` and install `github:promptdriven/pdd#<sha>`. Warn before installing that this source install has no native engine and agy launch and enrollment will not work. The native standalone binary still refuses `--main`.
  - Build every npm lookup/install/uninstall invocation and printed recovery command through `npmCommandForInstall` and `formatNpmInstallCommand`. The command helper adds `--allow-git=root` only for source installs.
- **Clean `EEXIST` remediation (no legacy backup/rollback):**
  - When `npm install` fails with `EEXIST`, print a clear 4-part remediation naming the conflicting `bin/pdd` path, the `npm uninstall -g pdd` fix, and the retry command without running destructive backup/rollback logic.
- **Two-step post-update delegation, skill & MCP refresh, and honest reporting (`#3645`):**
  - Clear stale `release-check.json` under `resolvePddStateBase(env)` (and `ports.stateHome` when injected).
  - Resolve `targetPkgRoot` via `resolveInstalledRoot` after an installation and use the classified current package root when keeping the installation and delegate post-update skill and stale-MCP sync to the **newly installed binary** by spawning `[nodeBin, resolveInstalledBinEntry(targetPkgRoot, fs), 'setup', '--update']` (with scrubbed Volta env when Volta, clean `env`, `PDD_NO_UPDATE_CHECK: '1'`, and bounded 60-second timeout) — both after a CLI update and when the CLI is already up to date — so post-update skill layouts never clash with pre-update in-RAM `PDD_SKILL_NAMES`.
  - If delegated setup exits 2 and names the unknown `--update` flag, retry once with `setup --upgrade` for a target from PDD 0.1.60 or earlier. Treat other failures as delegated setup failures.
  - Keep a safe fallback to `skills-install.mjs` (passing `env` to `syncOwnedUserSkills`) only when a unit test explicitly injects `ports.skillsInstall`, when `resolveInstalledBinEntry` returns `null`, or when spawning an older target binary (for example via `--main`) rejects both setup flags with exit `2`, using consistent `npx skills add promptdriven/pdd [-g] -a codex -a claude-code -y` recovery advice.
  - Forward non-empty sync lines cleanly, report failures to `stderr` with exit `1`, and never print `"PDD skills are current."` when skills were updated, skipped, failed, or retired skills remain.
- **Proactive dual-install and login-shell check:**
  - After update and post-update sync, invoke `formatHostInstallWarnings` (from [PATH & host install diagnostics](path-diagnostic.prompt.md), or optional injected `ports.hostInstallWarnings`) fail-open and write any competing-install or login-shell split warnings (with exact cleanup commands) to `stderr` without altering the update exit code.

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- Uses [install kind](install-kind.prompt.md), [skills install](skills-install.prompt.md) (fallback only), [PATH & host install diagnostics](path-diagnostic.prompt.md), [cached release notice](release-notice.prompt.md), and Layer-0 `src/shared/{state-dir,package-root}.mjs`.
