---
kind: native-only
reason: Uses OS subprocesses, process groups, signals, executable metadata and terminal streams.
---

# Local subprocess execution and executable lookup

Runs local commands with explicit environments, captures their results, and resolves executable paths.

Callers need predictable output and status when a command fails or times out.

**In short**
- Starts when a caller runs a shell or direct command, finds an executable, or writes terminal output.
- Capture retains up to 16 MiB per stream. A zero timeout disables the wait deadline.
- The result distinguishes launch errors, timeouts, signals and nonzero exit codes.

![Inputs, outputs and dependencies of cli/infra-subprocess](../../.pdd/cards/cli/infra-subprocess.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Function | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_shell_command`, `run_direct_command`, `run_command_with_stdin` | Command, working directory, environment, timeout and applicable arguments or stdin | Execution result | — | OS process |
| `spawn_shell_isolated`, `signal_process_group` | Shell command inputs, or PID and force flag | Child or OS error, or no output from signaling | OS error | OS process |
| `current_env_map`, `lookup_env_ci`, `lookup_env_var`, `lookup_env_var_for_platform`, `lookup_path_env` | Current process or environment map and key | Environment map or optional value | — | OS environment |
| `executable_candidate_names`, `is_executable_file` | Command, environment and Windows flag, or a path | Ordered candidates or boolean | — | Filesystem for file check |
| `find_executable_on_path`, `executable_missing` | Command and environment, with cwd for missing check | Optional path or boolean | — | Filesystem |
| `install_sigpipe_ignore`, `write_stdout_epipe_safe`, `write_stderr_safe` | Signal setup or text | Stdout success flag, or no value | — | OS signals and stdio |

## Dependencies

- [Child environment redaction](secret-redaction.prompt.md)

</details>

## Running a local check

Sam runs a command in his checkout with a `500` ms wait limit. The subprocess receives the chosen working directory and environment. PDD captures stdout and stderr separately. On Unix, a child still running at the deadline is killed along with its process group. **The caller receives the exit code, signal, timing and captured output in one result.**

Shell operations run `/bin/sh -c`. The blocking shell operation scrubs its environment through the shared redactor unless the caller marks it already scrubbed. Direct and isolated spawn calls use the supplied environment as given. Start with a cleared child environment. Use null stdin unless input bytes are supplied, then write those bytes on a separate thread and close stdin when that write finishes. Capture up to `16 MiB` per stream while draining output and decode it lossily as UTF-8. The duration is elapsed milliseconds. A result is successful only with code `0`, no signal, no timeout and no spawn error.

Create a separate process group on Unix. The wait deadline is measured from the start, with checks about every `10` ms after starting any stdin writer. On timeout, the Unix process group receives SIGTERM, then SIGKILL after a `100` ms grace period. Attempt to kill the immediate child on every platform and then wait for its status. The separate signal operation sends SIGTERM or, with the force flag, SIGKILL to a valid Unix process group and is a no-op on other platforms. Report named Unix signals or `SIG<number>` for an unmapped signal.

## Finding commands and writing output

**An executable search returns the first usable candidate in PATH order.** Case-insensitive environment lookup (`lookup_env_ci`) prefers an exact key and then the first ASCII case-insensitive key in map order; use it for `PATH` and Windows `PATHEXT`. Platform-aware lookup (`lookup_env_var` / `lookup_env_var_for_platform`) matches exact case on Unix and case-insensitively on Windows. `current_env_map` reads process variables via `vars_os` without panicking on non-UTF-8 ambient entries, canonicalizing `PDD_ACCOUNTS_URL`, `PDD_CLOUD_URL`, and `PDD_RUNTIME_URL` to uppercase on Windows and preserving undecodable values for those endpoint keys lossily (`U+FFFD`) so endpoint validators fail closed instead of silently falling back. Windows candidates use normalized, deduplicated PATHEXT suffixes followed by defaults `.exe`, `.cmd`, `.bat`, and `.com`, then the bare command. If the name already ends in a known extension, use that name alone. Other platforms use the bare command. Search directly for a qualified path, skip empty PATH entries during ordinary search, and require a regular file with at least one executable bit on Unix.

The missing-command probe checks directory entries conservatively. Interpret relative paths against the caller’s working directory and empty PATH entries as that directory. When PATH is absent, use `/usr/bin:/bin` on Unix and an empty PATH string on Windows. A bad working directory, any existing entry including a symlink, or an uncertain lookup gives `false`.

Ignore SIGPIPE when requested on Unix. Stdout returns whether writing and flushing succeeded. Stderr writes and flushes best effort.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Executable or working directory is missing at spawn | OS error and `ENOENT`, with empty output and no exit status | Returns immediately. |
| Another spawn error occurs | OS error text and no error code | Returns immediately. |
| Child reaches its wait deadline | `timed_out: true` and `ETIMEDOUT` with available process status | Ends the child and drains the captured output. |
| Output pipe closes or stdout fails | `false` from the safe stdout writer | Returns control to the caller. |

## Local process checks

1. Run `cargo test --locked -p pdd-infra` and check signal and executable lookup cases.
2. Run a shell with a child that stays alive beyond its deadline. On Unix, expect timeout status and teardown of the process group.
