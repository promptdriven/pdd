# Global installation kind and Volta detection

Classifies how `pdd` was installed on this machine, checks user ownership before upgrades, scrubs Volta environment variables, validates Git install specifiers for npm 12+, and formats shell-safe install and uninstall commands.

Auto-updating a Git checkout, a local project dependency, or a root-owned directory breaks a developer's workspace or fails on permissions. Detecting Volta before generic `node_modules` and failing closed on unsafe Git specifiers also stops package-manager flags from doing the wrong thing.

**In short**
- Starts when `pdd doctor`, `pdd update`, or `pdd uninstall` inspects an installation or builds an npm or Volta command.
- Limits: checks 8 install kinds in fixed precedence order, refuses foreign or root-owned prefixes, and keeps resolved binary entries inside `package_root`.
- When it says no: unmanaged installs classify as `git-checkout`, `local-project`, `unowned-prefix`, or `invalid` and print a safe manual command instead of modifying files.

![Inputs, outputs and dependencies of cli/install-kind](../../.pdd/cards/cli/install-kind.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_install_kind` | `{ package_root: text, uid?: int, platform?: text }` | [InstallState](../../contracts/setup.md#installstate) | — | `fs.stat` |
| `is_git_install_spec` | `{ spec: text }` | `{ is_git: bool }` | — | — |
| `npm_command_for_install` | `{ install, action: "install" \| "uninstall" \| "view", spec: text, env }` | `{ bin: text, args: text[], env }` | — | — |
| `format_npm_command` | `{ install, action: "install" \| "uninstall", spec: text }` | `{ command: text }` | — | — |
| `resolve_installed_bin_entry` | `{ package_root: text }` | `{ bin_path?: text }` | — | `fs.read` |

## Shared state

- `install_state` — `r/w` — [InstallState](../../contracts/setup.md#installstate)

## External ports

- `fs.stat`
- `fs.read`

## Dependencies

- [InstallState](../../contracts/setup.md#installstate)
- [UninstallPlan](../../contracts/setup.md#uninstallplan)

</details>

## One install check from start to end

Sam runs `pdd update` on her laptop where `pdd` lives inside `~/.volta/tools/image/packages/@promptdriven/pdd`. `classify_install_kind` checks Volta before generic `node_modules`, verifies that Sam's UID owns both the real package path and `~/.volta`, and chooses `~/.volta/bin/npm`. Next `npm_command_for_install` strips `_VOLTA_TOOL_RECURSION`, `VOLTA_UNSAFE_GLOBAL`, and `npm_config_prefix`, sets `VOLTA_HOME`, omits `--prefix`, and passes `--ignore-scripts --no-audit --no-fund`.

## Classifying how PDD is installed

### `classify_install_kind`

Determines the installation channel, ownership safety, legacy unscoped package flag, and exact manual remediation hint for `package_root`. **Git checkouts, local project installs, and foreign or root-owned prefixes are never auto-mutated.**

Read these eight checks from top to bottom. The first check that matches gives the install kind:

| # | Path or condition | Kind | Notes and ownership rules |
|---|---|---|---|
| 1 | `package_root` is missing or not a directory | `invalid` | Stops immediately |
| 2 | `<package_root>/.git` exists | `git-checkout` | Never auto-mutated |
| 3 | PyPI wheel (`site-packages` or `dist-packages` holding `pdd`, `pdd_cli`, or `pdd-cli`) | `pypi` | Hint is `uv tool upgrade pdd-cli` (when env root has `uv-receipt.toml` for `pdd-cli`), `pipx upgrade pdd-cli` (under `pipx/venvs/pdd-cli/`), or `pip install -U pdd-cli`. Managed upgrade requires user ownership of wheel, env root, and tool store (never root-owned on Unix); plain `pip` has no managed auto-upgrade |
| 4 | Path contains `/.pnpm/` or `/pnpm/global/` | `pnpm` | Manual pnpm remediation |
| 5 | Path contains `/_npx/` | `npx` | Ephemeral npx run |
| 6 | Volta (`<voltaHome>/tools/image/packages/(@promptdriven/pdd\|pdd)`) checked before generic `node_modules` | `volta` (or `unowned-prefix`) | Requires user ownership of both `real_package_root` and `voltaHome`; resolves `npmBin` to `<voltaHome>/bin/npm` (or `npm.cmd`/`npm.exe` on Windows); flags `is_legacy_unscoped` when package name is `pdd` |
| 7 | Classic global npm (`<prefix>/[lib/]node_modules/(@promptdriven/pdd\|pdd)`) | `npm` (or `local-project` / `unowned-prefix`) | Rejects `<prefix>/package.json` as `local-project` without checking `<prefix>/.git` so `/opt/homebrew` works; requires user ownership of both package root and prefix, else `unowned-prefix` with a root-only `sudo npm ... --prefix '<prefix>'` hint followed by non-sudo `pdd setup` |
| 8 | Standalone native binary or anything else | `standalone` or `unknown` | No npm upgrade command |

For example: `pdd` is installed under `/opt/homebrew/lib/node_modules/@promptdriven/pdd` where `/opt/homebrew` has a `.git` folder and no `package.json`, and Sam owns the directory. Case 7 classifies it as `npm`, not `local-project`.

## Safe Git specifiers and package commands

### `is_git_install_spec`

Tests whether `spec` is a genuine Git install specifier for npm 12+. **Any ambiguous, malformed, local, or registry string fails closed with `{ is_git: false }`.**

- Returns `false` for empty strings, leading `-`, whitespace or control characters, shell metacharacters, empty `#` fragments, archive filenames, `file:`, `npm:`, or `workspace:` schemes, local paths, and plain registry names.
- Returns `true` only for hosted Git shortcuts (`github:`, `gitlab:`, `bitbucket:`, `sourcehut:`, `gist:`), explicit Git URLs (`git://`, `ssh://`, `git+https://`), HTTP(S) `.git` or known-host repo URLs, SCP Git specs, bare `owner/repo`, and `pkg@<git-spec>`.

For example: `"github:promptdriven/pdd#v0.2.0"` returns `{ is_git: true }`, while `"@promptdriven/pdd@0.2.0"` and `"--registry=https://example.com"` both return `{ is_git: false }`.

### `npm_command_for_install`

Builds `{ bin, args, env }` for `install`, `uninstall`, or `view` against the classified installation. **Volta runs scrub `_VOLTA_TOOL_RECURSION`, `VOLTA_UNSAFE_GLOBAL`, and every case variant of `npm_config_prefix`, set `VOLTA_HOME`, and never pass `--prefix`.**

- Classic global npm passes `--prefix <prefix>`.
- `install` and `uninstall` always pass `--ignore-scripts --no-audit --no-fund`; `view` passes `version --json --prefer-online`.
- `--allow-git=root` is added only when `action` is `"install"` and `is_git_install_spec` returns `true` — never for registry specs, `view`, or `uninstall`.

For example: building `action: "install"` for `"@promptdriven/pdd@latest"` on a classic npm install at `/Users/sam/.npm-global` passes `--prefix /Users/sam/.npm-global --ignore-scripts --no-audit --no-fund` without `--allow-git=root`.

### `format_npm_command`

Formats a shell-safe display command for manual install or uninstall hints. **Classic npm prefixes are single-quoted cleanly while Volta commands omit `--prefix`.**

For example: a classic npm install under `/Users/sam/My Tools` formats `--prefix '/Users/sam/My Tools'` so copying and pasting the hint into a shell stays safe.

### `resolve_installed_bin_entry`

Reads `package.json` `bin` inside `package_root` and returns `{ bin_path? }` for the verified executable entry. **Absolute paths, `..` traversal, and escaping symlinks are rejected so the resolved path is always a regular file inside `package_root`.**

For example: if `package.json` points `"pdd"` to `"../../etc/passwd"`, `resolve_installed_bin_entry` returns empty instead of following the traversal.
