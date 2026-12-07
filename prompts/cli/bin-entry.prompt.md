# PDD npm launcher

Own `bin/launcher.mjs` and the four npm executables `bin/pdd.mjs`, `bin/pdd-codex.mjs`, `bin/pdd-claude.mjs` and `bin/pdd-agy.mjs`. Keep the bin names. The npm package runs only the native Rust program. It has no JavaScript CLI and no fallback to one.

## Find the native program

`findNative(command, { env, platform, arch, root })` returns `{ path }`, `{ missing: <package> }` or `{ unsupported: '<os>-<cpu>' }`. Check in this order:

1. `PDD_NATIVE_BIN`, only for `pdd`.
2. `PDD_NATIVE_BIN_DIR/<command>` (`.exe` on Windows).
3. `@promptdriven/pdd-<os>-<cpu>/bin/<command>`, resolved from the package root the way Node resolves a dependency (nested, hoisted, pnpm and Volta layouts).

An explicit override is used as given, so a wrong value fails with its own path. The five prebuilt targets are `darwin-arm64`, `darwin-x64`, `linux-x64`, `linux-arm64` and `win32-x64`. Overrides work on every platform, so a person on another platform can use a pdd they built with cargo.

## When there is no program

Write a message to stderr, nothing to stdout, and exit 1.

- Missing package: name the missing package, say that npm leaves it out when optional packages are skipped, and give one reinstall command for the install channel. Volta (package root under `tools/image/packages/`): `volta install @promptdriven/pdd@latest`. pnpm (`.pnpm` or `pnpm/global` in the root): `pnpm add -g @promptdriven/pdd@latest`. Otherwise: `npm install -g @promptdriven/pdd@latest --include=optional`.
- Unsupported platform: name the platform and the prebuilt targets, and show how to build from source with `cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts` and use it through `PDD_NATIVE_BIN_DIR`.
- The program fails to start: name the path and the error, and give the reinstall command.

## Run it

Spawn the program with the same arguments and inherited stdio. Pass the environment plus `PDD_LAUNCHER=npm-native`, `PDD_PACKAGE_ROOT` (the npm package root) and `PDD_NODE_EXEC_PATH` (the running Node). Always set them to this launcher's values, because values inherited from a parent pdd can name another install. `bin/pdd-agy.mjs`, and `bin/pdd.mjs` when the first argument is `agy`, also pass `PDD_AGY_LAUNCHER_PID` (this process id) so the agy session cleans up if the launcher dies. Other launches drop an inherited `PDD_AGY_LAUNCHER_PID`, so no child watches a parent's launcher.

Forward `SIGTERM` to the child. Forward `SIGINT` only when stdin and stdout are not a terminal: on a terminal Ctrl+C already reaches the child, so the launcher ignores it and the child gets one `SIGINT`. Set `process.exitCode` to the child's exit code, or `128 + signal number` when a signal ended it.

The launcher reads no `PDD_USE_JS`, `PDD_SHADOW_RUST` or `PDD_REQUIRE_RUST`, imports nothing from `src/`, and needs only Node built-ins that `engines.node` covers. It installs no skills: only `pdd setup` does that.

## Dependencies

Read the entire [Prompting guide](../../skills/pdd/references/prompting.md) before authoring prompts or Stories. Follow [public alpha boundary](public-boundary.prompt.md) for scope and the shared local command contract.
