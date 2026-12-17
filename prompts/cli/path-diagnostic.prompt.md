# PATH, multi-manager, and cross-shell install diagnostics

Finds competing `pdd` binaries across `PATH`, version managers, and login shells without changing anything on disk, and writes copy-pasteable cleanup commands.

A stale `pdd` binary earlier on `PATH` or in a login shell silently runs an older release even after a person updates. Read-only checks surface hidden install conflicts while recognizing legitimate shims so clean machines never get false alarms.

**In short**
- Starts when `pdd --version`, `pdd setup`, `pdd update`, or `pdd doctor` checks whether another `pdd` install shadows the running binary.
- Limits: fast version probes cap at `2` seconds and `64 KiB`; full host scans cap at `32` version folders and `12` probes (`1500` ms default each).
- When it fails: a timed-out or unreadable probe is skipped or marked `timeout`, and no file, shell profile, or package manager is ever changed.

![Inputs, outputs and dependencies of cli/path-diagnostic](../../.pdd/cards/cli/path-diagnostic.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `path_diagnostic` | `{ package_root, cwd, env, mode: "version" \| "setup" \| "workflow" }` | `{ lines: text[] }` | — | `install-kind.classify_install_kind`, `fs.stat`, `process.spawn` |
| `diagnose_host_installs` | `{ package_root?, current_bin?, cwd, env, home?, check_login_shells: bool, probe_timeout_ms? }` | [PathDiagnostic](../../contracts/cli.md#pathdiagnostic) | — | `install-kind.classify_install_kind`, `fs.stat`, `fs.read`, `process.spawn` |
| `format_host_install_warnings` | `{ diagnosis, home? }` | `{ lines: text[] }` | — | — |
| `shorten_home_path` | `{ target_path: text, home?: text }` | `{ display_path: text }` | — | — |

## External ports

- `fs.stat`
- `fs.read`
- `process.spawn`

## Dependencies

- [Global installation kind and Volta detection](install-kind.prompt.md)
- [PathDiagnostic](../../contracts/cli.md#pathdiagnostic)
- [InstallState](../../contracts/setup.md#installstate)

</details>

## Finding a shadowed install with Dev

Dev updates `pdd` with Volta to `0.2.1`, then runs `pdd doctor`. The diagnostic sees that Dev's running binary lives under `~/.volta/bin/pdd`, walks `PATH` and common manager folders, and spots an older global npm binary at `/usr/local/bin/pdd` (`0.1.9`). It reads that binary's sibling `package.json` without spawning a subprocess and checks `/bin/zsh` with a fixed login-shell probe. Both checks finish in under a second without touching any file. The formatter prints two warning lines telling Dev to run `npm uninstall -g @promptdriven/pdd` and pointing to `pdd doctor`.

## Read-only checks and deduplication

**This module never writes files, deletes binaries, edits `PATH`, prompts, or runs a package manager.**

Two installs count as the same running binary when they are symlinks to the same file, an npm-native launcher pair (`PDD_LAUNCHER=npm-native` with `bin/pdd.mjs` and its platform binary), Volta shims, pnpm or npm POSIX and Windows wrappers, mise or asdf shims, or PyPI `pdd-cli` console scripts pointing to the active wheel binary. Before spawning `--version` on another candidate, the diagnostic reads versions statically from `package.json` or PyPI `pdd_cli-*.dist-info/METADATA`. Whenever `PDD_PATH_PROBE=1` or `PDD_PATH_DIAG_DONE=1` is set in the environment, subprocess version probes and login-shell probes are skipped so probes never recurse.

### `path_diagnostic`

Checks `PATH` quickly for a shadowed `pdd` binary and returns concise warning lines, or an empty list when clean.

It walks `PATH` entries in order, deduplicates canonical paths through `fs::canonicalize` (so usr-merged aliases such as `/usr/bin/pdd` and `/bin/pdd` count as one binary) and aliases pointing to the running install, and probes only a shadowed first candidate with `--version` capped at `2` seconds and `64 KiB` with `PDD_PATH_PROBE=1` and `PDD_PATH_DIAG_DONE=1` set. In `mode: "version"`, when a genuine conflict remains after canonical deduplication, it returns at most one concise hint line pointing to `pdd doctor` (naming `PATH selects: <path> (<version>)` when shadowed, or the competing path when unshadowed). **It never spawns login shells or scans unrelated version-manager roots, so `pdd --version` stays instant.** For example: if `/usr/local/bin/pdd` is a symlink to the running Volta install, or `/bin/pdd` canonicalizes to `/usr/bin/pdd`, it deduplicates the alias and returns `[]`.

### `diagnose_host_installs`

Audits the running `pdd` binary, competing installs across version managers, unscoped legacy npm packages, and POSIX login-shell `PATH` parity.

It scans `PATH` plus common manager locations (Volta, nvm, fnm, mise, asdf, pnpm, global npm, Homebrew, `~/.local/bin`, and Python or conda) capped at `32` version folders and `12` subprocess probes (`1500` ms default timeout). It never scans unexposed internal `uv` or `pipx` virtualenv directories directly so non-colliding wrappers are not flagged.

When `check_login_shells` is `true` on POSIX without recursion guards, it probes available `/bin/zsh` and `/bin/bash` using a fixed `-lc` command with no user-path interpolation, ignoring shell aliases and functions, requiring exit `0` and the tagged `__PDD_WHICH__=` path marker, and classifying each shell as `match`, `mismatch`, `not-found`, `timeout`, or `skipped`.

**It sets `has_conflict` to `true` whenever `PATH` is shadowed, another competing install exists, a login shell disagrees, or an unscoped npm `pdd` package is present.** For example: if the current shell runs `~/.volta/bin/pdd` while `/bin/zsh -lc` resolves `/opt/homebrew/bin/pdd`, the report marks `path_split: true` and `has_conflict: true`.

### `format_host_install_warnings`

Formats safe, single-command cleanup advice for each competing install and adds a pointer to `pdd doctor`.

When `diagnosis.has_conflict` is `false`, it returns `[]`. Otherwise it strips ANSI and control bytes from every line and picks the matching cleanup command for each competing install kind: `volta uninstall ...`, `npm uninstall -g ...`, `pnpm remove -g ...`, `brew uninstall pdd`, `uv tool uninstall pdd-cli`, `pipx uninstall pdd-cli`, `pip uninstall pdd-cli`, or a shell-quoted `rm -f` command. **It never wraps `~` in single quotes, because single quotes stop the shell from expanding the home folder.** For example: a competing install under `~/bin/pdd` prints `rm -f ~/bin/pdd` rather than `rm -f '~/bin/pdd'`.

### `shorten_home_path`

Replaces a leading `home` directory prefix with `~` for readable warning output while leaving all other paths unchanged.

**It replaces the prefix only at a full path boundary so sibling folder names are never mangled.** For example: with `home` set to `/home/dev`, `/home/dev/.local/bin/pdd` becomes `~/.local/bin/pdd`, while `/home/dev2/pdd` stays `/home/dev2/pdd`.
