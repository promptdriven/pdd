# Machine resource observations

Provides the single local machine observation port for health checks and machine-sized check slots (#3067). Gathers bounded CPU, load, memory, pressure, disk, cgroup, and check-slot host metrics without reading credentials or making network or model calls.

## Dependencies

None (no peer prompts). Node `fs` and `os` supply native local observations only; native tests cover this port.

## Domain decisions

### Platform observations and fail-safe nulls

Failed or malformed individual observations always return `null` for that metric and never fabricate a healthy value. An unreadable pressure file never hides other observations, and every subprocess read uses a 2 s spawn timeout.

| Metric | Unit / format | Platform rule |
|---|---|---|
| `cpuCount` | positive integer | Native CPU count (or `cpuCount()` port) |
| `load` | number or `null` | One-minute OS load average |
| `memory` (`{available, total}`) | bytes (`number` or `null`) | Linux: `MemAvailable` and `MemTotal` (KiB converted to bytes). macOS: `available` is `(free + inactive + purgeable pages)` times page size from one `vm_stat` read (falling back to OS free memory if `vm_stat` fails or lacks page size/counts), `total` is OS total memory. Other OS: OS free/total. Injected `memory()` replaces the platform rule. |
| `pressure` (`{io, memory}`) | Linux PSI `some avg10` % or `null` | Linux PSI percentages; `null` for each metric on non-Linux |
| `disk` (`{available, total}`) | bytes (`number` or `null`) | `statfs` on `cwd`'s volume: `bavail` (user-available space) and `blocks` times `bsize` |

> [!NOTE]
> macOS excludes reclaimable pages from OS free memory, so raw free memory reads near zero on a healthy Mac and would falsely pause Autopilot; `vm_stat` prevents that false pause.

### Optional guard and check-slot extensions

- **Guard facts (`ports.includeGuard` is `true`):**
  - `pressure.level`: macOS `sysctl -n kern.memorystatus_vm_pressure_level` integer (`1` normal, `2` warn, `4` critical); `null` on other platforms or when unreadable.
  - `cgroup` (`{cpus, memoryMax, memoryFree}`): Linux cgroup v2 only, inspecting the process's own cgroup from `/proc/self/cgroup` line `0::PATH` and every parent up to `/sys/fs/cgroup`; all three fields are `null` elsewhere.
  - `cgroup.cpus`: lowest `cpu.max` quota divided by its period, or `null` when every level says `max`.
  - `cgroup.memoryMax`: lowest `memory.max` or `memory.high` across all levels, or `null` when no level has a limit.
  - `cgroup.memoryFree`: lowest room (`min(memory.max, memory.high) - memory.current`, clamped to at least `0`) across levels with a limit, or `null` when no level has a limit.
- **Check-slot facts (`ports.includeChecks` is `true`):** Adds `check: {cpuIds, platform, battery, virtualized, taskset}`.
  - `cpuIds`: allowed Linux affinity IDs, else available parallelism indices.
  - `battery`: detected from Linux power-supply types.
  - `virtualized`: `true` only after a successful bounded `systemd-detect-virt` probe; unknown reserves personal capacity.
  - `taskset`: executable absolute `PATH` selection or `null`.
- **Legacy compatibility (`machineCheckPorts`):** Exposes synchronous adapters (`cores`, `platform`, `battery`, `virtualized`, `taskset`, `memory`, `load`) backed by the same native readers, with `memory` returning available bytes under the same platform rule; capacity policy remains with the queue and callers.

## Operations

Owned module: `src/machine-resources.mjs`. Callers may inject `machineResources` matching `readMachineResources`'s contract; policy belongs to those callers.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `readMachineResources` | `{cwd}`, `ports={}` (async) | `{cpuCount, load, memory, pressure, disk, cgroup?, check?}` | None | None |
| `machineCheckPorts` | `env`, `ports` | `{cores, platform, battery, virtualized, taskset, memory, load}` | None | None |

### Injectable ports

| Port | Purpose | Default |
|---|---|---|
| `readFile(path)` | Read local proc/sys/cgroup files | Node `fs` |
| `statfs(path)` | Read volume block stats for `cwd` | Node `fs` |
| `cpuCount()`, `load()`, `freeMemory()`, `totalMemory()`, `platform` | Host CPU, load, memory, and OS identity | Node `os` |
| `memory()` | Override platform memory rule (`{available, total}`) | Platform rule |
| `vmStat()` | Raw macOS `vm_stat` text | Bounded `vm_stat` |
| `sysctl(name)` | Raw `sysctl -n` text | Bounded `sysctl` |
| `includeGuard`, `includeChecks` | Boolean flags enabling `pressure.level`/`cgroup` and `check` | `false` |
