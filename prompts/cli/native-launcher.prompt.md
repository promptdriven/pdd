# Native Rust CLI launcher

Own `src/shared/native-launcher.mjs`. Resolve an installed platform-native Rust binary for `pdd`, `pdd-codex`, or `pdd-claude` and run it with zero-downtime fallback to the bundled JavaScript implementation.

## Core behavior

- Support the five release targets (`darwin-arm64`, `darwin-x64`, `linux-x64`, `linux-arm64`, `win32-x64`) mapping to `@promptdriven/pdd-<os>-<arch>` optional packages and bundled `bin/native/<os>-<arch>/<cmd>` binaries.
- Resolve native binaries in order: explicit `PDD_NATIVE_BIN` (for `pdd`; if set to an unreadable, missing, or non-executable path, return `null` instead of silently falling through to another binary), `PDD_NATIVE_BIN_DIR`, installed `@promptdriven/pdd-<os>-<arch>` optional dependency, and bundled `bin/native/<os>-<arch>/<cmd>`.
- **Instant rollback (`PDD_USE_JS=1`):** When `PDD_USE_JS` is truthy (`1`, `true`, `yes`, `on`), never resolve or execute a native binary; invoke the bundled JavaScript callback directly.
- **Shadow verification (`PDD_SHADOW_RUST=1`):** For read-only commands (or when `PDD_SHADOW_FORCE=1` / `PDD_SHADOW_RUST=all`), run the JavaScript implementation for the user while running the native binary in parallel and logging normalized diff fingerprints to `$HOME/.pdd/shadow-mismatches.jsonl` (falling back to `$TMPDIR/pdd-shadow-<uid>/shadow-mismatches.jsonl` if `$HOME` is read-only). When `PDD_SHADOW_WAIT_MS` expires before the shadow child exits, kill and `.unref()` the shadow child (destroying its stdio pipes) so exit never stalls. Allow `update` and its alias `upgrade` in this read-only set only when it includes `--help`. Shadow logging must never change the user's exit code or output.
- **Zero-crash fallback and TTY signal safety:** If no native binary is installed, or spawning the native binary fails synchronously or asynchronously (`ENOENT`, `ENOEXEC`, `EACCES`, etc.), fall back cleanly to the bundled JavaScript implementation unless `PDD_REQUIRE_RUST=1` is set. Always forward `SIGTERM` to the native child process; ignore `SIGINT` in the parent without re-sending when attached to a foreground TTY (`stdin.isTTY` or `stdout.isTTY`) so interactive Ctrl+C delivers only one `SIGINT` to the child process group, and forward `SIGINT` when stdio is non-TTY.

- **Native-only Antigravity diagnostics:** Export `formatAgyNativeRequired(subject, { env, packageRoot, platform, arch, nativeCommand } = {})` for both launcher spellings and agy enrollment. If `PDD_USE_JS` is truthy, explain that it forces JS mode, which agy cannot use, and give `unset PDD_USE_JS` for bash/zsh and `set -e PDD_USE_JS` for fish. If shadow mode forced JavaScript, advise disabling `PDD_SHADOW_RUST`. If an invalid explicit `PDD_NATIVE_BIN` prevented resolving native `pdd`, advise correcting or unsetting it. Otherwise, for a supported OS and CPU, name the required native npm package and give `npm install -g @promptdriven/pdd@latest` or `volta install @promptdriven/pdd@latest` when the installed package is managed by Volta. For an unsupported OS and CPU, state the platform and the absence of native support.

## Dependencies

Read the entire [Prompting guide](../../skills/pdd/references/prompting.md) before authoring prompts or Stories. Follow [public alpha boundary](public-boundary.prompt.md). Use [install kind](install-kind.prompt.md) to identify a Volta install from its package root.
