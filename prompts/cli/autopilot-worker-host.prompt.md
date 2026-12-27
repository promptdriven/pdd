---
kind: native-only
reason: Inspecting and removing Git worktrees, holding OS file locks on leases, enforcing process-group deadlines, and reading the host filesystem and load require the local machine.
---

# Autopilot worker preparation on this machine

Prepares a destination for an Autopilot worker and can launch its command with repository settings, kernel lease locking, process-group isolation, deadline enforcement, and atomic exit records.

A reclaimed worktree may hold gigabytes of ignored build artifacts, and an unguarded child process can lose liveness tracking or hang indefinitely after the watcher exits. Reclaiming finished checkouts, holding an exclusive OS `flock` on the lease file for the child's lifetime, isolating the worker's process group, and writing an atomic exit record keep disk usage safe and liveness exact.

**In short**
- Starts with `pdd autopilot preflight`.
- Reads the trusted base policy, accepts retired worktree paths, prepares one destination, and optionally wraps a child worker under `--lease-file`, `--exit-record`, and `--deadline-seconds`.
- Stops before spawning a process when the emergency disk guard or lease lock refuses the launch.

![Inputs, outputs and dependencies of cli/autopilot-worker-host](../../.pdd/cards/cli/autopilot-worker-host.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `pdd autopilot preflight` | `--worktree-dir PATH`, repeatable `--reclaim RECORD`, optional `--dry-run`, `--lease-file PATH`, `--exit-record PATH`, `--deadline-seconds N`, `--json`, and `-- COMMAND [ARG...]` | Worker preflight report or child exit status | `1` blocked, `2` invalid arguments | `worker_preflight` |

## Dependencies

- [Worker preflight](autopilot-preflight.prompt.md)
- [Autopilot safety gates](autopilot-gates.prompt.md)

</details>

## Prepare the checkout

Maya finishes the worker on `pdd/issue-17-docs` and confirms its push and exit. From the coordinator checkout, she calls `pdd autopilot preflight --worktree-dir .. --reclaim <record> --json`. The record is a JSON object with the checkout `path`, local `branch`, and full pushed `head_sha`. The command reclaims the retired worktree and checks the drive that contains the destination directory. She can use `--dry-run` to check the drive without removal. For a repair, she fetches and recreates the worktree from `origin/pdd/issue-17-docs` before handing it back to the worker.

**Only registered retired worktrees from this repository can be reclaimed.** The registered checkout must still have the branch and exact head recorded at retirement. Use Git's normal worktree removal protections and preserve the branch. Never remove the main checkout, current worktree, or a locked worktree. Check status with all ordinary untracked files and submodule changes visible. A branch missing from `origin`, a mismatched head, or an indeterminate status preserves the worktree. Ignored artifacts require no language-specific rules.

When the preflight passes, an optional child command after `--` inherits the parent environment with the trusted remote default branch's `WORKFLOW.md` `env` mapping overlaid on top (replacing case-insensitively matching parent keys on Windows so workflow overrides win), stripping all Herdr pane environment variables (`HERDR_PDD_WRAPPER`, `HERDR_PDD_WRAPPER_PID`, `HERDR_ENV`, `HERDR_PANE_ID`, `HERDR_SOCKET_PATH`, case-insensitively on Windows, whether inherited from parent or supplied by `WORKFLOW.md`) so detached workers never claim or report to a parent Herdr pane while preserving all unrelated parent, watcher, and workflow environment values. Pass each argument and remaining environment value directly to the process. JSON reports include the parsed non-secret `env` mapping when no child command is supplied so native and Herdr runners can pass it explicitly. The `--` separator is required before a child command. A dry run never executes a child command. The report uses the worker preflight result fields.

When `--lease-file PATH` is provided with a child command, `preflight` acquires a non-blocking exclusive OS `flock` lock on `PATH` before spawning the child (exiting `1` with `lease_locked` if already held) and holds that lock until the child terminates. On Unix, the child starts in its own process group (`setpgid(0, 0)`) so watcher restarts never signal the worker. When `--deadline-seconds N` is given, exceeding `N` seconds sends `SIGTERM` to the child's process group, waits briefly, and sends `SIGKILL` if still alive, returning exit `124`. When `--exit-record PATH` is given and the child finishes (either normally or via deadline), `preflight` writes a JSON exit record (`{ exit_code, finished_at, timed_out }`) to a temporary sibling file, `fsync`s it, and atomically renames it to `PATH` before releasing the lease lock. When host preflight itself refuses before launching a child (for example low disk or `policy_unavailable`) and `--exit-record PATH` is supplied, `preflight` writes `{ exit_code: 1, timed_out: false, preflight_blocked: true, code }` to `PATH` before exiting `1` so the watcher treats it as a transient pause rather than a crash. If `preflight` itself is killed with `SIGKILL`, the kernel releases the lease lock with no exit record so the next watch tick detects a crash cleanly.

| What goes wrong | What the person sees | What happens next |
|---|---|---|
| The retired checkout is dirty, locked, unpushed, or unavailable | Its path is absent from `reclaimed` | Preserve the checkout and check disk space |
| Disk space is low or cannot be read | The corresponding preflight code and exit `1` | Leave the worker unstarted |
| The base policy cannot be read or its environment mapping is invalid | A policy refusal and exit `1` | Leave the worker unstarted |
| `--lease-file` is already locked by another worker | `lease_locked` and exit `1` | Leave the duplicate worker unstarted |
| Child exceeds `--deadline-seconds` | Child process group terminated, exit `124`, exit record written with `timed_out: true` | Lease lock released cleanly |

## Check on a real machine

1. Reclaim a retired checkout with ignored build output. Verify its Git branch survives and dirty and unpushed siblings remain.
2. Run the read-only preflight from a real checkout and compare reported bytes with the destination filesystem. On Unix, verify that spaces in the filesystem name or mount point do not change how the available 1K-blocks field is read from `df -Pk`.
3. Start a command with arbitrary trusted environment values and `--lease-file` / `--exit-record` / `--deadline-seconds`. Verify the lease stays exclusively locked while the child runs, the exit record is atomically created on completion, and killing the wrapper with `SIGKILL` releases the lease lock with no exit record.
