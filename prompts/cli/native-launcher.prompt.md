# Native Rust CLI launcher

Own `src/shared/native-launcher.mjs`. Resolve an installed platform-native Rust binary for `pdd`, `pdd-codex`, or `pdd-claude` and run it with zero-downtime fallback to the bundled JavaScript implementation.

## Core behavior

- Support the five release targets (`darwin-arm64`, `darwin-x64`, `linux-x64`, `linux-arm64`, `win32-x64`) mapping to `@promptdriven/pdd-<os>-<arch>` optional packages and bundled `bin/native/<os>-<arch>/<cmd>` binaries.
- Resolve native binaries in order: explicit `PDD_NATIVE_BIN` (for `pdd`), `PDD_NATIVE_BIN_DIR`, installed `@promptdriven/pdd-<os>-<arch>` optional dependency, and bundled `bin/native/<os>-<arch>/<cmd>`.
- **Instant rollback (`PDD_USE_JS=1`):** When `PDD_USE_JS` is truthy (`1`, `true`, `yes`, `on`), never resolve or execute a native binary; invoke the bundled JavaScript callback directly.
- **Shadow verification (`PDD_SHADOW_RUST=1`):** For read-only commands (or when `PDD_SHADOW_FORCE=1` / `PDD_SHADOW_RUST=all`), run the JavaScript implementation for the user while running the native binary in parallel and logging normalized diff fingerprints to `$HOME/.pdd/shadow-mismatches.jsonl` (falling back to `$TMPDIR/pdd-shadow-<uid>/shadow-mismatches.jsonl` if `$HOME` is read-only). Shadow logging must never change the user's exit code or output.
- **Zero-crash fallback:** If no native binary is installed, or spawning the native binary fails with a spawn error (`ENOENT`, `ENOEXEC`, `EACCES`), fall back cleanly to the bundled JavaScript implementation unless `PDD_REQUIRE_RUST=1` is set. Forward `SIGINT` and `SIGTERM` cleanly to the native child process.

## Dependencies

Read the entire [Prompting guide](../../skills/pdd/references/prompting.md) before authoring prompts or Stories. Follow [public alpha boundary](public-boundary.prompt.md).
