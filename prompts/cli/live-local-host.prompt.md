---
kind: native-only
reason: Filesystem custody, shared terminal input ownership, and physical child process-group cleanup require native host tests.
---
# Local command host primitives

Provides physical OS host ports consumed by the [PDD to Runtime seam](runtime-seam.prompt.md) for owner-local command execution. As a Layer-1 `core` adapter importing only `node:*` built-ins, it handles filesystem custody, executable lookup, child process groups, terminal consent, and private journaling while `@promptdriven/runtime-client` owns manifest compilation, admission, command matching, dispatch authority, and write policy.

## Dependencies

- [Shared secret redaction](secret-redaction.prompt.md): injected redaction registry (`remember`, `redact`, `known`).

## Domain decisions

### Host construction and manifest custody

- Creating the host via `createLiveLocalHost` performs zero filesystem, terminal, or child-process effects; never infer read or write authority here. `terminal` is `true` only when both `process.stdin.isTTY` and `process.stdout.isTTY` are `true`.
- **`readManifest`:** Resolve `actualRoot = realpath(root)` and `actualPath = realpath(resolve(actualRoot, path))`, open with `O_RDONLY`, `O_NOFOLLOW`, `O_NONBLOCK`, and verify a regular file at most `1 MiB` (`1048576` bytes) via bounded read, unchanged `fstat`, and unchanged `lstat(actualPath)`.
- Decode strict UTF-8, parse strict JSON rejecting duplicate keys at any nesting level (including escaped spellings) and depth above `128`, deep-freeze, record (`actualPath`, `stat`) keyed by `resolve(actualRoot, path)`, update `sourceRoot`, and return the manifest (supporting expanded `pdd.live-local-manifest.v1` and command-map shorthand).
- **`manifestInSource`:** Verify the retained snapshot for `resolve(realpath(root), path)` still matches current `realpath` and unchanged `stat` (`dev`, `ino`, `size`, `mtimeMs`, `ctimeMs`).
- Validate every repository-relative entry in `files` (rejecting non-strings, absolute paths, `..`, `\`, and NUL) and return `true` if any captured file matches `actualPath` or `(dev, ino)` (covering symlinks and hardlinks), else `false`.

### Executable lookup, environment, and process execution

- **`resolveExecutable`:** Accept one fixed basename matching `/^[A-Za-z0-9][A-Za-z0-9_.+-]{0,127}$/`, search absolute `env.PATH` entries in order without shell lookup, resolve via `realpath`, verify regular file and `X_OK`, and return its absolute real path.
- **`environment`:** Validate each name against `/^[A-Z][A-Z0-9_]{0,127}$/`, return a null-prototype map of available string values for `names` plus local `HOME`, `USERPROFILE`, `XDG_CONFIG_HOME`, `GH_CONFIG_DIR`, `APPDATA`, and register explicitly named values with `redaction.remember` without serializing them.
- **`execute` validation:** Check `request`, string `resolvedExecutable`, explicit plain/null-prototype `environment` (NUL-free string keys/values; never `process.env`), argument counts/sizes, stdin bounds, timeout (`1..120000` ms), and stream caps (`0..65536` bytes) before launch.
- **`execute` launch:** Spawn `resolvedExecutable` with `request.argv` after index `0`, literal `request.stdin`, explicit sanitized `environment`, `shell: false`, and `detached: true` in verified real `cwd` under `realpath(root)`.
- **`execute` output and cleanup:** Capture up to `1 MiB` per stream and redact each full stream before UTF-8 code-point truncation, stepping back if needed so truncated text stays a `redaction.redact` fixed point and passes journal `safeValue`.
- Terminate the entire process group on exit, timeout, abort, or overflow before settling, and return `{ stdout, stderr, exit_code, timed_out, stdout_truncated, stderr_truncated }`.

### Terminal consent and private journaling

```mermaid
flowchart TD
  R["Write request"] --> T{"TTY stdin and stdout?"}
  T -- "No" --> N["Resolve unconfirmed"]
  T -- "Yes" --> Q["Queue on shared FIFO tail"]
  Q --> D["Drain typeahead and prompt"]
  D --> Y{"Exact fresh yes?"}
  Y -- "Yes" --> A["Resolve confirmed"]
  Y -- "No" --> N
```

- **`confirm`:** Require actual `terminal` and one module-level FIFO queue (`confirmationTail`) shared across hosts. Drain complete and partial typeahead before rendering a sanitized control-free, bidi-escaped, line-separator-escaped JSON label (`Allow this local write? ... Type yes to confirm: `); confirm only on exact fresh `yes`.
- **`journal.read` / `journal.write`:** Persist SHA-256 lowercase-hex keys under `<PDD_STATE_DIR or HOME/.local/state/pdd>/live-local-journal/<key>.json`, strictly outside `realpath(sourceRoot)`. Reject symlink ancestors (outside `/var`, `/tmp`), non-regular entries, wrong owner, or group/world permissions (`0o077` nonzero).
- Open reads with `O_RDONLY`, `O_NOFOLLOW`, `O_NONBLOCK`; write atomically via `O_WRONLY`, `O_CREAT`, `O_EXCL`, `O_NOFOLLOW` (`0600`), `fsync` file, `rename`, and `fsync` dir.
- On both read and write, enforce `<= 1 MiB`, strict JSON, zero known secrets in serialized JSON, unchanged string keys/leaves under `redaction.redact`, and no unredacted values under secret-named keys.

### Error mapping and failure behavior

| Failure condition | Behavior |
|---|---|
| `readManifest` violation (missing, FIFO/non-regular, TOCTOU swap, `> 1 MiB`, stat mutation, invalid UTF-8, bad JSON, depth `> 128`, duplicate key) | Reject with `Error` carrying `code: 'live-local-manifest-invalid'` |
| Fail-closed host errors (`win32`, invalid paths/bounds, symlink escapes, missing binary, `> 1 MiB` stream overflow, non-integer exit code, redaction error, mutated manifest in `manifestInSource`, unsafe/secret journal entry) | Kill process group and drop partial output on overflow; reject fail-closed without leaking raw output or credentials |
| Execution timeout | Kill child process group; resolve `{ ..., exit_code: null, timed_out: true }` |
| `AbortSignal` in `execute` or `sleep` | Kill process group or clear timer; reject with `name: 'AbortError'` |
| Consent failure (headless, piped stdin, blank, `no`, Ctrl-C, EOF, read error, or `AbortSignal` before/during queue, drain, or prompt) | Resolve `{ confirmed: false }` without poisoning queued calls, leaking listeners/raw mode, or granting consent to another call |

### Real-host verification cases

- `test/live-local-host.test.mjs` (custody): non-mocked tests for nested/escaped duplicate keys, invalid UTF-8, deep-freeze immutability, symlink/hardlink `manifestInSource`, and post-read mutation refusal.
- `test/live-local-host.test.mjs` (execution & journal): real `PATH` execution without shell, redaction before UTF-8 truncation, `cwd` traversal/symlink refusal, process-group kill on timeout/abort/exit, `> 1 MiB` overflow suppression, and `0600` atomic journal custody.
- `test/live-local-consent.test.mjs` (`test/helpers/live-local-consent-pty.py`, `live-local-consent-child.mjs`): 16 POSIX PTY tests for fresh `yes` per call, concurrent queue ordering across hosts, typeahead drain, decline/blank/SIGINT/EOF/read-error isolation, and `executeLocalCommand` / `createLocalCommandBridge` writes.
- `test/live-local-cancel.test.mjs` (`test/helpers/live-local-cancel-pty.py`, `live-local-cancel-child.mjs`): 9 POSIX PTY `AbortSignal` tests (before queue, drain, queued, active, active+queued, race with `yes`, bridge service/remote/close aborts) verifying zero leaked listeners, restored terminal mode, and zero writes.

## Operations

Owned module: `src/core/live-local-host.mjs`. `createLiveLocalHost({ env = process.env, redaction, root = process.cwd() } = {})` returns:

| Host port | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `terminal` | Property | Boolean | None | None |
| `readManifest` | `{ path, root }` | Frozen manifest | None | `live-local-manifest-invalid` |
| `manifestInSource` | `{ path, root, files }` | Boolean | None | Host custody error |
| `resolveExecutable` | `{ executable }` | Absolute real path | None | Host validation error |
| `environment` | `{ names }` | Null-prototype map | `redaction.remember` | Host validation error |
| `execute` | `{ request, resolvedExecutable, signal, environment, root }` | Execution result | `redaction.redact` | `AbortError`, host error |
| `confirm` | `{ binding_id, executable, argv, signal }` | `{ confirmed }` | None | None |
| `journal.read` / `journal.write` | `key` / `key`, `value` | Value or `null` / `undefined` | `redaction.redact`, `redaction.known` | Host custody error |
| `redact` | `{ text }` | `{ text }` | `redaction.redact` | Redaction error |
| `randomUUID` | None | `node:crypto` UUID | None | None |
| `sleep` | `ms`, `signal` | Promise resolving after `ms` | None | `AbortError` |

- `redact` verifies string output from `redaction.redact(text)` before returning `{ text }`; `sleep` cleans up both its timer and `AbortSignal` listener on settle.
