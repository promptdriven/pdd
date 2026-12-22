---
kind: native-only
reason: Inspecting and removing Git worktrees and reading the host filesystem and load require the local machine.
---

# Autopilot worker preparation on this machine

Prepares a destination for an Autopilot worker and can launch its command with repository settings.

A reclaimed worktree may hold gigabytes of ignored build artifacts. The coordinator needs to get that space back without touching an active checkout or losing unpublished work.

**In short**
- Starts with `pdd autopilot preflight`.
- Reads the trusted base policy, accepts retired worktree paths, and prepares one destination.
- Stops before spawning a process when the emergency disk guard refuses the launch.

![Inputs, outputs and dependencies of cli/autopilot-worker-host](../../.pdd/cards/cli/autopilot-worker-host.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `pdd autopilot preflight` | `--worktree-dir PATH`, repeatable `--reclaim RECORD`, optional `--dry-run`, `--json`, and `-- COMMAND [ARG...]` | Worker preflight report or child exit status | `1` blocked, `2` invalid arguments | `worker_preflight` |

## Dependencies

- [Worker preflight](autopilot-preflight.prompt.md)
- [Autopilot safety gates](autopilot-gates.prompt.md)

</details>

## Prepare the checkout

Maya finishes the worker on `pdd/issue-17-docs` and confirms its push and exit. From the coordinator checkout, she calls `pdd autopilot preflight --worktree-dir .. --reclaim <record> --json`. The record is a JSON object with the checkout `path`, local `branch`, and full pushed `head_sha`. The command reclaims the retired worktree and checks the drive that contains the destination directory. She can use `--dry-run` to check the drive without removal. For a repair, she fetches and recreates the worktree from `origin/pdd/issue-17-docs` before handing it back to the worker.

**Only registered retired worktrees from this repository can be reclaimed.** The registered checkout must still have the branch and exact head recorded at retirement. Use Git's normal worktree removal protections and preserve the branch. Never remove the main checkout, current worktree, or a locked worktree. Check status with all ordinary untracked files and submodule changes visible. A branch missing from `origin`, a mismatched head, or an indeterminate status preserves the worktree. Ignored artifacts require no language-specific rules.

When the preflight passes, an optional child command after `--` inherits the trusted remote default branch's `WORKFLOW.md` `env` mapping over the parent environment. Pass each argument and environment value directly to the process. JSON reports include the parsed non-secret `env` mapping when no child command is supplied so native and Herdr runners can pass it explicitly. The `--` separator is required before a child command. A dry run never executes a child command. The report uses the worker preflight result fields.

| What goes wrong | What the person sees | What happens next |
|---|---|---|
| The retired checkout is dirty, locked, unpushed, or unavailable | Its path is absent from `reclaimed` | Preserve the checkout and check disk space |
| Disk space is low or cannot be read | The corresponding preflight code and exit `1` | Leave the worker unstarted |
| The base policy cannot be read or its environment mapping is invalid | A policy refusal and exit `1` | Leave the worker unstarted |

## Check on a real machine

1. Reclaim a retired checkout with ignored build output. Verify its Git branch survives and dirty and unpushed siblings remain.
2. Run the read-only preflight from a real checkout and compare reported bytes with the destination filesystem. On Unix, verify that spaces in the filesystem name or mount point do not change how the available 1K-blocks field is read from `df -Pk`.
3. Start a command with arbitrary trusted environment values. Verify the child receives literals and the working tree cannot override them.
