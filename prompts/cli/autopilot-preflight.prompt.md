# Autopilot worker preflight

Checks available disk space before Autopilot starts another worker.

A worker can fill the system disk even when earlier workers have finished. Reclaim finished clean checkouts first so the emergency stop reflects space the next worker can actually use.

**In short**
- Starts before a worker is created and when a worker finishes pushing.
- Stops new workers at `2 GB` available or less after reclaim. A busy host reduces concurrency.
- Reports `emergency_disk_low` when space is too low and `disk_unavailable` when available space cannot be confirmed.

![Inputs, outputs and dependencies of cli/autopilot-preflight](../../.pdd/cards/cli/autopilot-preflight.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `worker_preflight` | `{ destination: text, retired_worktrees: text[], dry_run?: bool }` | `{ ok: bool, code: text, free_bytes?: int, reclaimed: text[], concurrency_limit?: int }` | — | `worktrees.reclaim`, `host.measure` |

## External ports

- `worktrees.reclaim` takes `{ retired_worktrees: text[], dry_run: bool }` and returns `{ reclaimed: text[] }`.
- `host.measure` takes `{ destination: text }` and returns `{ available_bytes: int or null, load_average?: number, cpu_count?: int }`.

</details>

## Make room for the next worker

Maya pushes a finished worker branch and retires its worktree. Autopilot checks the retired worktree and removes it with its ignored build artifacts. It checks available space on the next worker's drive after reclaim. The drive has `5000000000` available bytes and the worker can start. On a busy host, Autopilot runs fewer workers until the load drops.

### `worker_preflight`

**Autopilot reclaims eligible retired worktrees before checking how much disk space is available at the next worker's destination.**

```mermaid
flowchart TD
  A["Prepare for a worker"] --> B["Reclaim retired worktrees"]
  B --> C{"Enough disk space?"}
  C -- No --> D["Pause worker launches"]
  C -- Yes --> E{"Busy host?"}
  E -- Yes --> F["Allow one worker"]
  E -- No --> G["Allow worker launch"]
```

Call `worktrees.reclaim` once before `host.measure`. Return its `reclaimed` paths, including when the disk check refuses the next launch. Reclaim is limited to finished Autopilot worktrees supplied by the coordinator. The worktree must be linked, unlocked, idle, on a branch, clean according to `git status --porcelain` including ordinary untracked files, and have its head equal to the commit at `refs/remotes/origin/<branch>`. Leave all others in place. A dry run never removes a worktree and returns an empty `reclaimed` list.

At `2000000000` available bytes or less, return `ok: false` and `code: "emergency_disk_low"`. This is the only disk threshold. At `5000000000` available bytes, even on a one-terabyte disk, return `ok: true` and `code: "ready"`. When available bytes are missing or null, return `ok: false` and `code: "disk_unavailable"` with no `free_bytes` field. Otherwise return the measured `free_bytes`.

When disk space is sufficient and one-minute load meets or exceeds the available CPU count, keep `ok: true` and report `concurrency_limit: 1`. The coordinator warns and lets active workers finish before adding work above the limit. When load is lower or unavailable, omit `concurrency_limit`.
