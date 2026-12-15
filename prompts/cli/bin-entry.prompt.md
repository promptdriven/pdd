# PDD npm launcher

Finds the platform-native Rust binary for `pdd`, `pdd-codex`, `pdd-claude`, or `pdd-agy` from environment overrides or optional npm platform packages and runs it with clean launcher metadata and signal forwarding.

Silently falling back to a stale script, leaking parent launcher variables, or delivering Ctrl+C twice breaks interactive sessions and hides broken installs. Native-only resolution with exact channel reinstall steps keeps every npm install honest and predictable.

**In short**
- Starts when a person invokes the npm-installed `pdd`, `pdd-codex`, `pdd-claude`, or `pdd-agy` executable.
- Limits: prebuilt packages cover 5 targets (`darwin-arm64`, `darwin-x64`, `linux-x64`, `linux-arm64`, `win32-x64`); only Node built-ins are used, with zero JavaScript CLI fallback.
- When it fails: it writes a reinstall or build command to `stderr`, leaves `stdout` empty, and exits with `1` (or `128 + signal_number` if a signal ends the child).

![Inputs, outputs and dependencies of cli/bin-entry](../../.pdd/cards/cli/bin-entry.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `findNative` | `{ command: text, env, platform, arch, root }` | `{ path?: text, missing?: text, unsupported?: text }` | — | `fs.stat` |
| `launchNative` | [CliInvocation](../../contracts/cli.md#cliinvocation) | [CliOutput](../../contracts/cli.md#clioutput) | `missing_package`, `unsupported_platform`, `spawn_failed` | `process.spawn` |

## External ports

- `fs.stat`
- `process.spawn`

## Dependencies

- [CliInvocation](../../contracts/cli.md#cliinvocation)
- [CliOutput](../../contracts/cli.md#clioutput)
- [InstallState](../../contracts/setup.md#installstate)

</details>

## One launch with Jordan

Jordan installs `@promptdriven/pdd` globally on a macOS Apple Silicon laptop and runs `pdd status`. The launcher checks for overrides, finds none, and locates `@promptdriven/pdd-darwin-arm64/bin/pdd` inside the npm install tree. It overwrites `PDD_LAUNCHER=npm-native`, `PDD_PACKAGE_ROOT`, and `PDD_NODE_EXEC_PATH`, removes any inherited `PDD_AGY_LAUNCHER_PID`, and spawns the native binary with inherited stdio. When `pdd status` finishes, the launcher exits with `0` without touching skills or running any JavaScript CLI code.

## Finding and running the native binary

### `findNative`

Resolves the native Rust binary path for one of the four executable names (`pdd`, `pdd-codex`, `pdd-claude`, `pdd-agy`), or reports a `missing` package or `unsupported` platform without spawning any subprocess.

**Overrides always take precedence over optional platform packages so source-built Cargo binaries work on any platform.**

Read these three locations from top to bottom:

| # | Source | Rule |
|---|---|---|
| 1 | `PDD_NATIVE_BIN` | Applies only when `command` is `pdd`, and is returned verbatim so a broken override fails naming its own path |
| 2 | `PDD_NATIVE_BIN_DIR/<command>` | Appends `.exe` on Windows; applies to all four commands |
| 3 | `@promptdriven/pdd-<os>-<cpu>/bin/<command>` | Resolved from `root` across nested, hoisted, pnpm, and Volta layouts for `darwin-arm64`, `darwin-x64`, `linux-x64`, `linux-arm64`, and `win32-x64` |

The launcher uses only Node built-in modules covered by `engines.node`, never falls back to a JavaScript CLI, never reads legacy fallback flags, and never installs skills (only `pdd setup` installs skills).

For example: `PDD_NATIVE_BIN` is set to `/tmp/custom-pdd` while Jordan runs `pdd-codex`; rule 1 applies only to `pdd`, so `findNative` skips `PDD_NATIVE_BIN` and checks `PDD_NATIVE_BIN_DIR` and the platform package instead.

### `launchNative`

Spawns the resolved native binary with inherited stdio, normalized launcher environment variables, and POSIX signal forwarding, returning the child's exit status.

**Launcher metadata is always overwritten with this install's own values, and `PDD_AGY_LAUNCHER_PID` is set only for Antigravity launches.**

Before spawning, the launcher always overwrites `PDD_LAUNCHER=npm-native`, `PDD_PACKAGE_ROOT`, and `PDD_NODE_EXEC_PATH` so inherited parent values cannot misidentify the active install. It sets `PDD_AGY_LAUNCHER_PID` exclusively for `pdd-agy` and `pdd agy ...`, and strips any inherited `PDD_AGY_LAUNCHER_PID` for all other launches. It forwards `SIGTERM` to the child, forwards `SIGINT` only when non-TTY so interactive Ctrl+C reaches the child once, and exits with the child's exit code or `128 + signal_number`.

On any launcher failure, it writes clear remediation to `stderr`, leaves `stdout` empty, and exits `1`:

- the platform optional package is missing → `missing_package` (names the missing package and shows the channel reinstall command: `volta install @promptdriven/pdd@latest`, `pnpm add -g @promptdriven/pdd@latest`, or `npm install -g @promptdriven/pdd@latest --include=optional`)
- `<os>-<cpu>` is not one of the 5 prebuilt targets and no override is set → `unsupported_platform` (names `<os>-<cpu>`, lists the 5 prebuilt targets, and shows `cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts` with `PDD_NATIVE_BIN_DIR`)
- spawning the resolved binary fails → `spawn_failed` (reports the path, error, and reinstall command)

For example: Jordan runs `pdd` on `freebsd-x64` without `PDD_NATIVE_BIN_DIR`; `stdout` stays empty, `stderr` names `freebsd-x64` with the `cargo install` command, and the process exits `1`.
