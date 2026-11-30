# PATH, multi-manager, and cross-shell install diagnostics

Inspect `PATH`, common package-manager roots, and POSIX login subshells read-only to detect shadowed, duplicate, or legacy unscoped `pdd` installations. Produce canonical deduplicated diagnostics and shell-safe single-command cleanup instructions without modifying host state.

## Dependencies

- [install kind](install-kind.prompt.md): `classifyInstallKind`, `quoteShellArg`, `resolveInstalledRoot`.
- Layer-0 `src/shared/package-root.mjs`.

## Domain decisions

### Read-only invariant

- Every exported function is strictly read-only: never write files, delete binaries, modify `PATH`, ask questions, or invoke package managers.

### Fast PATH diagnostic (`pathDiagnostic`)

- Read this package's version and executable identity locally. Discover executable `pdd` paths in order via `which -a pdd`; if `which` is unavailable, enumerate executable files in `PATH` with the same relative and empty-directory semantics.
- Deduplicate repeated paths via `resolveCanonicalPddTarget`, recognizing symlinks to this `pdd`, matching Volta shims, and matching shell/cmd wrappers (such as `pnpm` global wrappers) as the same program so clean Volta and pnpm installs stay quiet on `--version` and `setup`.
- Probe only a shadowed first candidate with `--version` (bounded to 2 s and 64 KiB, with `PDD_PATH_PROBE=1` and `PDD_PATH_DIAG_DONE=1` recursion guards) and sanitize child output to one readable line.
- Never spawn login shells (`zsh -lc` or `bash -lc`) or scan unrelated version-manager directories so `pdd --version` stays instant.
- Quiet when clean: `mode: 'version'` and `mode: 'setup'` return `[]` when `PATH` cleanly selects this `pdd` with no conflict, no extra distinct `pdd`, and no unscoped npm `"pdd"` package. `mode: 'workflow'` returns a one-line shadowing warning only when shadowed (including `"$PDD_BIN"`).
- When an unrelated or legacy unscoped npm `"pdd"` package sits next to a `PATH` directory, recommend `npm uninstall -g pdd && npm install -g @promptdriven/pdd` (never `--force`, never the old `github:promptdriven/pdd` URL).

### Universal host install discovery (`diagnoseHostInstalls`)

```mermaid
flowchart TD
  A["Scan PATH and manager roots"] --> B["Resolve canonical targets and deduplicate"]
  B --> C["Classify install kind and read versions"]
  C --> D{"Login-shell check enabled and unguarded?"}
  D -->|Yes| E["Probe POSIX login shells"]
  D -->|No| F["Build conflict summary and fixes"]
  E --> F
```

- Pure filesystem discovery (zero subprocesses) scans `PATH` entries in order, then common multi-manager roots. Handle missing or empty `$HOME` cleanly without scanning relative `cwd` paths.

| Manager | Probed locations |
|---|---|
| Volta | `$VOLTA_HOME/bin/pdd`, `~/.volta/bin/pdd`, Volta `tools/image/packages/{@promptdriven/pdd,pdd}` |
| nvm | `$NVM_DIR/versions/node/*/bin/pdd`, `~/.nvm/versions/node/*/bin/pdd` (newest-first, bounded to `maxVersionDirs`) |
| fnm | `$FNM_DIR`, `~/.local/share/fnm`, `~/Library/Application Support/fnm` under `node-versions/*/installation/bin/pdd`, `aliases/*/bin/pdd`, `current/bin/pdd` (bounded) |
| mise & asdf | `$MISE_DATA_DIR/shims/pdd`, `~/.local/share/mise/shims/pdd`, `installs/node/*/bin/pdd`; `$ASDF_DATA_DIR/shims/pdd`, `~/.asdf/shims/pdd`, `installs/nodejs/*/bin/pdd` (bounded) |
| pnpm | `$PNPM_HOME/pdd`, `~/Library/pnpm/pdd`, `~/.local/share/pnpm/pdd` |
| Global npm / Homebrew / user bin | `~/.npm-global/bin/pdd`, `$NPM_CONFIG_PREFIX/bin/pdd`, `~/.yarn/bin/pdd`, `~/.local/bin/pdd`, `/usr/local/bin/pdd`, `/opt/homebrew/bin/pdd` |
| Python / conda | `~/miniconda3/bin/pdd`, `~/anaconda3/bin/pdd`, `~/miniforge3/bin/pdd`, `~/mambaforge/bin/pdd`, `/opt/homebrew/anaconda3/bin/pdd`, `$CONDA_PREFIX/bin/pdd`, `$VIRTUAL_ENV/bin/pdd` |

- Never scan unexposed internal `uv` (`~/.local/share/uv/tools/pdd-cli/bin`) or `pipx` (`~/.local/pipx/venvs/pdd-cli/bin`) tool venv directories directly; exposed `uv` and `pipx` installs are found via `PATH`, `~/.local/bin/pdd`, or login-shell resolution so intentional non-colliding wrappers (such as `pdd-v1`) are not flagged.

### Deduplication, classification, and version lookup

- `resolveCanonicalPddTarget` resolves realpaths (case-insensitively on `win32`) and recognizes matching Volta shims (prioritizing `<binParent>`, `$VOLTA_HOME`, and `~/.volta` ahead of Homebrew Cellar `volta-shim` targets via `<voltaHome>/tools/user/bins/pdd.json` or `tools/image/packages/...`).
- Also recognize pnpm/npm POSIX (`$basedir` / `${basedir}`) and Windows (`%dp0%` / `%~dp0`) wrappers, plus mise/asdf shims (including custom `$MISE_DATA_DIR` / `$ASDF_DATA_DIR`) targeting the running install. Merge aliases sharing a canonical target while preserving `PATH` order and `isCurrent`.
- Classify each binary as `'npm-global'`, `'volta'`, `'pnpm'`, `'homebrew'`, `'pypi'`, `'legacy-unscoped-pdd'`, `'git-checkout'`, or `'other'`, reusing `classifyInstallKind` plus Homebrew formula (`Cellar/pdd`) and Python/conda/shebang detection (keeping `Cellar/node/.../node_modules/@promptdriven/pdd` as `'npm-global'`, not `'homebrew'`).
- Read `package.json` version directly with zero subprocesses when available.
- For `pypi` installs without `package.json`, read only header bytes before any blank line for `Version:` in `<prefix>/lib/python*/{site,dist}-packages/pdd_cli-*.dist-info/METADATA` (also `lib64/python*/...` and Windows `<prefix>/Lib/site-packages/...`, resolving symlinked or shebang-referenced venv prefixes) with zero subprocesses.
- Otherwise probe `--version` (skipping direct Windows `.cmd`/`.bat` spawns) with `timeout: probeTimeoutMs` (default `1500` ms, clamped `100..5000`), `maxBuffer: 65536`, `stdio: ['ignore', 'pipe', 'pipe']`, and env `PDD_PATH_DIAG_DONE: '1'`, `PDD_PATH_PROBE: '1'`, `PDD_NO_UPDATE_CHECK: '1'`.
- Recursion guard: when `env.PDD_PATH_DIAG_DONE` or `env.PDD_PATH_PROBE` equals `'1'`, skip all subprocess probes (both version probes and login-shell probes).

### Login-shell parity, remediation, and warnings

- When `checkLoginShells` (on `options` or `ports`) is `true` without recursion guards, probe POSIX login shells (`/bin/zsh`, `/bin/bash`; skipped on `win32` or absent shell) with constant argv `['-lc', LOGIN_PROBE_CMD]` (no interpolation; rejects aliases/functions) bounded by `probeTimeoutMs` (`1500` ms).
- Require exit status `0`, `__PDD_WHICH__=` with a path, and (when `spawnSync` is not injected) an existing executable file. Deduplicate with the same rules and set `status` to `'match'`, `'mismatch'`, `'not-found'`, `'timeout'`, or `'skipped'`, recording conflicting path, version, kind, and remediation on `'mismatch'`.
- Shell-safe cleanup command per non-current install kind:
  - `volta uninstall @promptdriven/pdd`, `volta uninstall pdd`, `npm uninstall -g @promptdriven/pdd [--prefix '...']`, `npm uninstall -g pdd [--prefix '...']`, `pnpm remove -g @promptdriven/pdd`, `brew uninstall pdd`.
  - `uv tool uninstall pdd-cli`, `pipx uninstall pdd-cli`, `pip uninstall pdd-cli`, Git-checkout PATH removal hint, or `rm -f <quoted-path>`.
- Never wrap `~` inside single quotes; quote paths via `quoteShellArg` (ANSI-C `$'...'` for control chars) and strip ANSI/control characters from warning lines.
- `formatDualInstallWarnings` and `formatHostInstallWarnings` return `[]` when `diagnosis.hasConflict` is `false`; else return warning lines naming each duplicate install, login-shell split, or unscoped npm `"pdd"` conflict with its cleanup command and a `pdd doctor` pointer (used by `pdd setup` and `pdd upgrade`, never `pdd --version`).

## Operations

Module: `src/path-diagnostic.mjs`

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `pathDiagnostic` | `{ packageRoot, cwd, env, mode }` | `string[]` warning lines | `resolveInstalledRoot` | None |
| `diagnoseHostInstalls` | `options` (`packageRoot`, `currentBin`, `cwd`, `env`, `home`, `checkLoginShells = true`, `probeTimeoutMs = 1500`, `systemRoots`, `loginShells`, `maxVersionDirs = 32`, `maxProbes = 12`), `ports?` (`fs`, `spawnSync`, `platform`, `uid`, `homedir` on `ports` or `options`) | `HostInstallDiagnosis` | `classifyInstallKind`, `quoteShellArg`, `resolveInstalledRoot` | None |
| `formatHostInstallWarnings` | `options`, `ports?` | `string[]` | `diagnoseHostInstalls`, `formatDualInstallWarnings` | None |
| `formatDualInstallWarnings` | `diagnosis`, `options?` | `string[]` | — | None |
| `resolveCanonicalPddTarget` | `binPath`, `options?` | Canonical target info | `resolveInstalledRoot` | None |
| `shortenHomePath` | `targetPath`, `home?` | `string` | — | None |

`HostInstallDiagnosis` fields:

| Field | Shape |
|---|---|
| `current` | `{ path, realPath, packageRoot, version, kind, prefix, packageName }` |
| `installs` | Array of `{ path, aliases, realPath, version, versionTimedOut, kind, prefix, packageName, source, onPath, pathIndex, isCurrent, shadowsCurrent, remediation }` |
| `pathSelected` | `{ path, realPath, version, isCurrent, kind }` or `null` |
| `shadowedOnPath` | `boolean` |
| `duplicates` | Array of non-current install records |
| `unscopedNpm` | `{ foreign: string | null, legacy: string | null, remediation: string | null }` |
| `loginShells` | Array of `{ shell, name, status, resolvedPath, realPath, version, kind, remediation }` |
| `shellSplits` | Login-shell records whose `status` is `'mismatch'` |
| `hasConflict` | `boolean` (`true` when `shadowedOnPath`, non-empty `duplicates`, non-empty `shellSplits`, or either `unscopedNpm.foreign` or `unscopedNpm.legacy` is set) |

## Caller navigation

[CLI](pdd-cli.prompt.md), [Host doctor](doctor.prompt.md), and [CLI upgrade](cli-upgrade.prompt.md) consume these helpers.
