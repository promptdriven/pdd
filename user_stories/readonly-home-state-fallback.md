# Fall back safely when HOME is read-only

As a developer running PDD inside a sandboxed environment with a read-only HOME directory, I want PDD to use a safe writable fallback state directory or give clear `PDD_STATE_DIR` guidance, so that hosted commands never fail with a raw `EACCES` or `ENOENT` error.

## Acceptance criteria

1. **explicit-override-control** Passing a writable explicit `PDD_STATE_DIR` uses that exact directory directly with `used_fallback: false`, no warning, and `exit_code: 0`.
2. **readonly-home-tmpdir-fallback** When `HOME` is read-only (`default_state: "unwritable"`) and `TMPDIR` is writable outside the repository, `plan_runtime_state_dir` selects the per-user temporary fallback path under `TMPDIR` (`pdd-runtime-` plus the caller UID) with `used_fallback: true`, a warning naming `PDD_STATE_DIR`, and `exit_code: 0`.
3. **both-unwritable-actionable-error** When both `HOME` and `TMPDIR` are unwritable on a write command, `plan_runtime_state_dir` fails closed with `error_code: "state_dir_unwritable"`, `exit_code: 2`, and a hint explaining how to set `PDD_STATE_DIR`.
4. **explicit-unwritable-no-fallback** When an explicit `PDD_STATE_DIR` is unwritable on a write command, `plan_runtime_state_dir` fails closed with `error_code: "explicit_state_dir_unwritable"`, `exit_code: 2`, and a `PDD_STATE_DIR` hint instead of falling back to `TMPDIR`.
5. **symlink-and-in-repo-refused** A symlinked state directory fails closed with `error_code: "symlink_refused"` and `exit_code: 5`, and a `TMPDIR` fallback inside the repository is rejected with `error_code: "state_dir_unwritable"` and `exit_code: 2`.
6. **readonly-command-reuse-and-quiet** On a read-only command (`needs_write: false`) with a read-only `HOME`, an existing writable fallback directory is reused quietly without a warning, and an absent fallback keeps the default path cleanly with `exit_code: 0`.

## Rules to check

- An explicit `PDD_STATE_DIR` override never silently falls back to `TMPDIR`. Forbidden: returning `used_fallback: true` when `explicit_state_dir` is set.
- Runtime state directories are never placed inside the repository or through a symlink. Forbidden: returning `ok: true` when `explicit_state` or `fallback_state` is `"symlink"` or `"inside_repo"`.

```pdd-boundary
prompts/cli/runtime-seam.prompt.md
```
