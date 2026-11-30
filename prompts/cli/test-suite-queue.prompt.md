# Shared full-suite queue

Coordinate one machine-wide full-suite execution queue with isolated clean environments, durable redacted validation evidence, detached recorder custody, and machine-capacity CPU affinity across all repositories and parallel workflow runs. Run only explicit operator or worker commands without scheduling tests, writing to GitHub, approving publication, touching private paths, or making live agent calls.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md): required shared rules for every persisted receipt string and captured output, also used by agent guide.
- [Machine observations](machine-resources.prompt.md): required shared native readers and tick observation shape for machine-sized checks.
- Self-contained PID/token admission lock (`acquireSuiteLock`) inside `src/test-suite-queue.mjs` using atomic `wx` + `.claim` stale-PID recovery (`code: "run_busy"`), with zero runtime dependency on `workflow-runner.mjs`.
- Native Node filesystem, OS, child process, and clock facilities implement default ports; injectable ports are listed under `## Operations`.

## Domain decisions

### Queue selection, CLI entrypoints, and VM scripts

- **Shared queue root (`suiteQueueRoot`):** One shared local queue independent of repository, worktree, `HOME`, and agent profile. Select explicit absolute `PDD_SUITE_QUEUE`, else compatibility `PDD_VM_SUITE_LOCK` as `VALUE.queue`, else `/tmp/pdd-full-suite-UID` (OS user ID).
  - Throw on relative paths; reject blank commands and invalid timeouts before execution.
- **Timeout rules:** Integer `1..120` minutes (default `30`), measured only after admission. Timeout `0` means no time limit (`timeoutMs` `0`: `executeSuite` starts no timer) for self-watching callers. Timeout returns exit code `124` with a suite-specific reason.
- **Direct CLI (`src/test-suite-entry.mjs`):** Accepts `[suite] --command COMMAND [--timeout MIN]` (default `30`, or `0` for no time limit), running `runTestSuite` directly and returning exit code `2` with an actionable diagnostic when `--command` or `--timeout` is invalid.
- **Compatibility lock script (`scripts/vm-suite-lock.sh`):** Accepts `--check` without executing (creates zero validation logs); runs nonblank `SUITE`, else `POCKET_BROWSER_BIN=/usr/bin/google-chrome npm test`, returning child status. Sets `announceReceipt: false` to keep lifecycle-only stdout while receipts/logs stay in the queue.
  - Preserves queued/started/finished log lines and history at `PDD_VM_SUITE_LOCK.history`, else `HOME/.local/state/pdd/vm-suite/fullsuite.lock.history`. Explicit legacy lock paths require an existing writable parent; default log parent is created.
- **VM suite runner (`scripts/vm-suite.sh`):** Runs `node --import ./test/helpers/test-home.mjs --import ./test/helpers/test-net-guard.mjs --test` with TAP reporting and concurrency `4` across test files from `scripts/list-tests.mjs` in its isolated checkout so offline tests use isolated homes and fail fast on non-loopback calls.
- **Caller state directory (`PDD_STATE_DIR`):** Both VM scripts preserve nonempty caller `PDD_STATE_DIR`; else set `PDD_SUITE_QUEUE.state` when a nonempty queue selector exists, or `LOCK.queue.state` beside the resolved compatibility lock (including its default).
  - Retain durable validation logs after suite cleanup, including nonzero exits. External lock/queue prevents writing into caller `HOME` (legacy history stays beside lock); factory/test callers keep state in disposable fixtures, while `HOME` fallback tests use a private `HOME`.
- **Canonical `cwd`:** Canonicalize `cwd` via `fs.realpathSync(resolve(cwd))` (falling back to `resolve(cwd)` when unavailable/missing) across `runTestSuite`, `readSuiteProgress`, and `reconcileSuiteQueue` so symlinked worktrees and platform temp paths (`/var/folders` vs `/private/var/folders`) match identically.

### Ticket lifecycle, process custody, signals, and progress

```mermaid
stateDiagram-v2
  [*] --> waiting: Ticket created under admission lock
  waiting --> running: Slot and CPUs admitted
  waiting --> finished: Signaled or dead runner reconciled
  running --> finished: Suite exited or timed out cleanly
  running --> running: Uncertain descendant ownership retained
```

- **Admission serialization:** Serialize ticket creation and admission via `acquireSuiteLock` (`wx` + `.claim`, `code: "run_busy"`); never hold admission ownership during a suite or wait. Preserve submission order among waiters even with equal clock times; every waiter ahead contributes to `position`.
- **Persisted ticket records:** Write waiting, running, and completed records atomically outside the checkout (`0600` in private queue dir) without ever recording inherited env values; older tickets without newer fields remain readable with `null` values.
  - Lifecycle fields: `ticket` (positive submission sequence), owner PID, `pidIdentity` (`processIdentity(pid)` or `null`), `executionStarted` (`false` initially, flipped to `true` right before `execute`), `childPid` when known, `cwd`, `state`, epoch-ms `queuedAt`/`startedAt`/`finishedAt` (`null` when absent).
  - Scheduling and evidence fields: `reason`, `cpuIds`, `coresPerCheck`, `taskset` path, `environmentPolicy: "clean-v1"`, plus all durable validation evidence fields.
- **Pre-start signal handling:** Immediately after creating the waiting ticket, attach `SIGINT` and `SIGTERM` listeners on `ports.signals` (default `process`) with a cancellable wait sleep.
  - If signaled while waiting or after admission before `executionStarted` becomes `true`, save terminal receipt under the admission lock (`state: "finished"`, `finishedAt: now()`, `outcome: "interrupted"`, `exitCode: null`, `signal`, `counts: null`, and a `reason` naming the signal and stating no tests ran).
  - Then remove allocated private temp dirs, announce receipts if enabled, detach listeners, and return `{ exitCode, signal, message }` with `exitCode` `130` for `SIGINT` or `143` for `SIGTERM`.
- **Native execution (`executeSuite`):** Runs command in supplied `cwd` with closed stdin (`startGate: true` blocks execution until `onChild(pid)` succeeds, then supplies EOF).
  - Optional `onOutput(stream, bytes)` receives raw stdout/stderr buffers; otherwise output inherits caller streams. `signal` is `null` or termination signal on a closed child, and absent on spawn error.
- **Cleanup and ownership confirmation:** Terminate the owned process group on timeout or `SIGINT`/`SIGTERM` before releasing capacity; native cleanup probes its own process group up to `2` seconds after `SIGKILL`.
  - Linux zombies count as stopped; unreadable observations are uncertain (injectable `groupAlive(pgid)` Boolean/`null`, `kill(pid, signal)` negative owned pgid, `sleep(ms)`).
  - If bounded cleanup cannot confirm all owned group members stopped, set `ownershipConfirmed: false`: retain `state: "running"`, `outcome: "unknown"`, `null` exit/counts, temp environment, and slot reservation. Never signal an unrelated or recovered PID; process-group signaling applies only to children started by that executor.
- **Setup vs. post-execution errors:** If setup (including private temp dir/subdir creation) fails before calling the execution port, mark ticket finished with `finishedAt` and failure `reason`, return exit `1`, release capacity, and remove allocated temp dirs.
  - After execution is invoked, a rejection releases the slot only when a reported child group is confirmed dead; a missing `childPid` is uncertain ownership and retains the reservation.
- **Liveness and reconciliation (`reconcileSuiteQueue`):** Owner liveness requires both `alive(pid)` and (when `pidIdentity` is saved) matching `processIdentity(pid)`; mismatch proves PID recycling. A live detached recorder keeps custody even after original caller dies. Dead waiters never block the queue.
  - When neither recorder nor owner is live and `state` is `"waiting"` (or `executionStarted` is `false` with no `recorderPid` and no `childPid`), report `state: "finished"`, `outcome: "interrupted"`, `exitCode: null`, `counts: null`, and a reason stating the runner ended while waiting or before starting tests.
  - `reconcileSuiteQueue` persists that terminal receipt under the admission lock (recording `signal` when supplied) and returns the reconciled count.
  - Otherwise, if neither recorder nor suite group is live and no terminal receipt exists, report `outcome: "unknown"`, `exitCode: null`, and `counts: null`—never inventing an exit, inferring failure from output tails, or repeating an uncertain command.
  - Live or uncertain descendants retain their slot with a reason describing an interrupted runner with uncertain descendant ownership.
- **Read-only progress (`readSuiteProgress`) and status (`suiteStatusWords`):** Return `null` without records; if queue selection, directory reading, or any ownership record cannot be read, return `{ state: "unavailable", reason, pausedMs: 0 }` (secret-safe, byte-bounded read error) without throwing or mutating records.
  - Unavailable means unknown activity, never a failed suite or idle evidence; admission still fails closed. Status is read-only and never mutates workflow state or touches live chat.
  - `position` is a positive integer only while waiting (else `null`); `reason` is `null` unless failed or interrupted; `pausedMs` is the union of suite intervals after `since` and before now.
  - Retain completed intervals so the stuck clock excludes queue wait and execution after restart; a successful suite resumes the prior stuck clock, while failure, timeout, or interruption carries its own reason.
  - Announce changed queue positions as `waiting for a check slot (position N)` (including full builds and busy-machine waits); callers report shared work as check slots.
  - `suiteStatusWords(suite)` checks `outcome` `"interrupted"` before generic `suite.reason` so interrupted runs render `"full test suite interrupted: <reason>"` instead of `"full test suite failed: ..."`, and covers waiting with position, running, failure with reason, successful completion, and unavailable queue with cause.

### Clean suite environment (`environmentPolicy: "clean-v1"`)

- Admission uses caller queue selectors and machine ports; execution must not inherit agent sessions or config.
- After admission, create one private temp directory under queue root with empty `home`, `state`, `config`, and `tmp` subdirectories: set `HOME`/`USERPROFILE` -> `home`, `PDD_STATE_DIR` -> `state`, `XDG_CONFIG_HOME` -> `config`, and `TMPDIR`/`TMP`/`TEMP` -> `tmp`.
  - Remove this private directory after execution settles (including nonzero exit, timeout, or error, and only once child group stops); never remove caller folders.
- **Child environment allowlist:** Caller `PATH` (fallback `/usr/bin:/bin`), `LANG`, `LANGUAGE`, `LC_*`, `TZ`, `TERM`, `CI`, `SystemRoot`, `WINDIR`, toolchain roots (`GOPATH`, `CARGO_HOME`, `RUSTUP_HOME`, `VIRTUAL_ENV`), explicit `PDD_TEST_ENV_*`, `POCKET_BROWSER_BIN` (caller value or `/usr/bin/google-chrome`), and assigned `PDD_CHECK_CPUS`.
- Omit all other inherited variables (`CODEX_HOME`, `PDD_AUTOPILOT_CONTEXT`, `HERDR_*`, agent credentials/session/config, `NODE_OPTIONS`, `BASH_ENV`, npm config). Execute the command unchanged (commands may set their own variables), preserving `cwd`, status, timeout, and CPU affinity without modifying parent env.
- Store `environmentPolicy: "clean-v1"` on every new ticket and receipt (never env values, temp directory names, or secrets); the compatibility entrypoint uses the same policy so clean and agent callers match. Offline proofs use real CLI children, a controlled suite, and fake capacity with no live agents.

### Durable validation evidence and detached recorder custody

- **Pre-start metadata:** Save `command: "[redacted]"`, `commandFingerprint` (lowercase hex one-shot SHA-256 of original UTF-8 command bytes—an attempt ID, never password storage; run original only in memory and never reconstruct), `cwd`, `source`, `logPath`, `receiptPath`, and recorder ownership before starting. Keep every attempt separate.
  - `source`: `{ head, fingerprint, runId, issue, error }` (`head`: Git commit or `null`; `fingerprint`: SHA-256 of Git-visible tracked changes and untracked file contents across the whole checkout even from nested `cwd`, or `null`; `runId`/`issue`/`error`: workflow match or `null`).
  - `source` describes start state only; it neither authorizes a merge nor proves the checkout stayed unchanged.
- **Log file isolation:** Store bounded logs mode `0600` under caller state (`PDD_STATE_DIR`, else `HOME/.local/state/pdd`) in a queue-unique validation subfolder. Combine queue-path hash, ticket, and random attempt ID with exclusive creation, retrying with a fresh attempt ID on collision so resets/reboots never overwrite retained logs.
- **Redaction and bounded stream scanning:** Redact every receipt string, error (setup, source, custody, save), and stdout/stderr via [Secret redaction](secret-redaction.prompt.md). Transfer known secret inventory to the detached recorder in memory over IPC only (never into clean env).
  - Apply exact-value stream redaction before line handling, pattern matching, or clipping using separate bounded overlap windows for stdout and stderr (sized by longest known secret; covers values with LF or spanning transport/line/overflow boundaries).
  - Buffer sanitized streams per line up to `MAX_EVIDENCE_LINE_BYTES` (`262144`). Suppress oversized lines in full (including continuations), emitting a marker with exact raw byte count at newline or EOF. Scan raw bytes too so discarding never resets bounded pattern state.
  - Best-effort pattern redaction tracks pending assignment fields and Basic/Bearer schemes across whitespace/LF/omitted lines and suppresses their following values.
  - While a quoted secret or private key stays open, suppress continuations through closing delimiter or EOF (escaped quotes do not close; detect later openers even on discarded lines; resume normal output on next safe line). Never require unbounded raw text; forward only sanitized output after saving; track raw byte counts independently.

Per-attempt byte budgets (not an aggregate history quota; earlier tickets and logs remain intact):

| Constant | Limit (bytes) | Enforcement rule |
|---|---|---|
| `MAX_EVIDENCE_LINE_BYTES` | `262144` | Bounds each pending sanitized line before full-line suppression with raw byte-count marker. |
| `MAX_VALIDATION_LOG_BYTES` | `1048576` | Bounds saved log including markers; never append past limit even temporarily. On overflow retain first and last `(MAX_VALIDATION_LOG_BYTES - 128) / 2` sanitized bytes + `N bytes omitted` marker. Write once on initial overflow, buffer later tail chunks in bounded memory with checkpoints every `flushBytes` (default `(MAX_VALIDATION_LOG_BYTES - 128) / 2`), and call `flush()` in `finally` and on completion so `evidence.logBytes` matches disk bytes (completion flush failures surface as evidence-save failures, never fabricated success; UTF-8 replacement chars allowed only if final log fits). |
| `MAX_VALIDATION_RECEIPT_BYTES` | `65536` | Bounds every serialized ticket including temp writes. Fail closed before command starts if required metadata alone cannot fit; never truncate ownership/source hashes or delete prior attempts. Post-admission save failures retain last saved custody and report failure or `unknown`. |
| `MAX_RECEIPT_TEXT_BYTES` | `4096` | Bounds free-text `reason`, source `error`, `runId`, and string `issue` with an explicit omission marker. |

- **Evidence, TAP counts, and signal diagnostics on receipts and progress:**
  - `evidence`: `{ outputBytes, logBytes, omittedBytes, truncated }` (`outputBytes`: all raw stdout/stderr bytes; `logBytes`: saved file size; `omittedBytes`: oversized-line suppressed bytes plus overflow-removed sanitized bytes, excluding ordinary secret replacement; `truncated`: `true` if either omission occurred).
  - `outcome`: `"running"`, `"completed"`, `"interrupted"`, or `"unknown"`; `exitCode` (integer or `null`); `signal` (termination signal or `null`).
  - `counts`: `null` without a complete final top-level stdout TAP summary after a TAP 13 header and top-level plan, else `{ tests, suites, pass, fail, cancelled, skipped, todo }` (nonnegative integers).
  - Parse TAP counts from the original complete stream independently of retention; later non-summary output or an unfinished final line invalidates counts (duration and blank lines may follow); exit `0` alone is not a count receipt. Preserve nonzero status and bounds on nonzero output.
  - `signalDiagnostics`: `null` unless interrupted or signal-terminated, else `{ signal, exitCode, phase, source, pid, ppid, parentCommand, cgroup, elapsedMs, waitedMs, at }` with secret-safe bounded strings.
  - Read `/proc/<pid>/cgroup` and `/proc/<ppid>/comm` ONLY live inside a signal handler for the current running process (`source` `"process-signal"`, `phase` not `"reconciled"`, `pid` equal to `process.pid`), never for a dead/recycled PID during reconciliation or post-exit.
  - When `announceReceipt` is not `false` (default `true`), native CLI announces receipt/log locations after registration before completion (preventing terminal truncation from hiding them) and emits one secret-safe `Signal diagnostic:` line on signal.
- **Detached recorder (`src/test-suite-recorder.mjs`):** Save `recorderPid` and `recorderIdentity` (Linux start ticks or `null`) before permitting start; recorder saves `childPid` before releasing child `startGate` (no command runs if save fails).
  - Save bounded sanitized output at `logPath` before forwarding; flush buffered tail in `finally` and on completion. Closed callers never stop recording or trigger resend; native timeout and explicit caller `SIGINT`/`SIGTERM` cancel via recorder while unexpected caller loss lets recorder finish to original timeout.
  - On completion, stop descendants, drain output, remove private temp env, and atomically write terminal receipt before returning or forwarding completion.

### Machine capacity and CPU affinity

```mermaid
flowchart TD
  Probe["Read unexpired snapshot or machine ports"] --> Valid{"Valid observations?"}
  Valid -- "No" --> Fail["Fail closed before admission"]
  Valid -- "Yes" --> Busy{"Load exceeds usable cores?"}
  Busy -- "Yes" --> Wait["Hold admission without killing running checks"]
  Busy -- "No" --> Alloc{"Disjoint CPUs available?"}
  Alloc -- "No" --> Wait
  Alloc -- "Yes" --> Run["Assign CPUs and launch with taskset or bash"]
```

- **Host probes:** Native Linux reads usable `cores()` from current affinity list (fallback: available parallelism), `battery()` from power-supply types, `taskset()` by searching `PATH`, and `virtualized()` via `systemd-detect-virt --quiet` (1-second timeout via injectable `spawnSync`).
  - Only exit `0` from `systemd-detect-virt` proves a VM or container; missing, timeout, or other results conservatively reserve personal-machine capacity. Zero AI calls; invalid observations fail closed before admission; `checks`/`runs` overrides must be positive safe integers when supplied.
- **Personal vs. server budget (`calculateCheckCapacity`):** `personal` is `true` on macOS, or Linux with a battery or without established virtualization (including Linux desktops without batteries; detected Linux VMs/containers without batteries keep full budget).
  - Usable CPU IDs: first `max(1, floor(cores / 2))` IDs on personal machines, else all IDs. Let `U` be `usableCores` and `M` be `freeMemory` bytes.
  - `calculatedChecks` = `max(1, min(floor(U / 12), floor(M / 4294967296)))`, capped at `1` without Linux `taskset`. Explicit `checks` overrides `calculatedChecks`.
  - `calculatedRuns` = `min(2 * chosenSlots, MAX_SAFE_INTEGER)`; explicit `runs` overrides `calculatedRuns`. `coresPerCheck` = `max(1, floor(U / chosenSlots))`.
  - `busy` is `true` when `load > U` (equality admits). Busy machines admit no new heavy work; running checks are not killed when capacity falls; next tick refreshes observations and shared capacity.
- **Shared snapshot (`capacity.json`):** `configureCheckCapacity` computes and atomically writes `capacity.json` under the admission lock with `owner` (launcher state-file identity or `null`), `observedAt`, and `expiresAt` (epoch ms; expires `31` minutes after observation so lost timers never hold overrides or busy state forever).
  - When optional `resources` (current shared machine observation) is passed to `configureCheckCapacity`, use its load, available memory, and check profile without re-reading host; legacy observations without check metadata keep injected check adapters for affinity, with native sync fallbacks from [Machine observations](machine-resources.prompt.md).
  - `releaseCheckCapacity` removes only the matching `owner`'s snapshot under the admission lock and returns Boolean removed (missing snapshots are harmless; another repo's snapshot and running tickets remain).
  - `readCheckStatus` reads active admission capacity without writing and adds machine-wide `busyChecks` and `waitingChecks` ticket counts (optional `checks`/`runs` accepted for compatibility without overriding shared limits).
  - Valid unexpired snapshots win across repos and resizes (retaining original `cores` and `personal`); absent or expired snapshots probe the host with default limits; malformed snapshots fail closed; unavailable observations or reads throw.
- **Disjoint CPU affinity and offline regressions:** On Linux with `taskset`, allocate a free disjoint slice from current usable `cpuIds` per slot and save `cpuIds` on the running ticket.
  - Legacy tickets without `cpuIds` keep their slot while new affinity admissions wait until unknown allocations finish; capacity shrink waits for disjoint IDs without changing running checks; overrides exceeding usable cores wait rather than share a CPU list.
  - Always set child `PDD_CHECK_CPUS` to assigned share. Native execution runs `taskset --cpu-list LIST /bin/bash -c COMMAND` when available, else bash with env hint only (injectable `spawn` port; timeout and signal cleanup still own process group).
  - Offline regressions inject every machine port and `spawn` to verify reserved CPU share, `taskset` args, child env, and finished ticket without reading host CPU IDs, discovering native tools, or skipping for host capacity; a separate boundary check refuses native host observations during the public affinity regression.

## Operations

Owned modules: `src/test-suite-queue.mjs`, `src/shared/suite-executor.mjs`, `scripts/vm-suite-lock.sh`, `src/test-suite-entry.mjs`, `src/test-suite-recorder.mjs`, `scripts/vm-suite.sh`, `src/validation-evidence.mjs`

| Operation | Input | Output | Errors |
|---|---|---|---|
| `suiteQueueRoot` | `env = process.env` | Shared absolute queue directory path | `Error` |
| `suiteStatusWords` | `suite` (progress record) | One human-readable status line | None |
| `executeSuite` (async) | `command`, `{ cwd, env, timeoutMs, onChild, onOutput, startGate = false, cpuIds, taskset }`, `ports = {}` | `{ exitCode, reason, signal, ownershipConfirmed }` | None |
| `runTestSuite` (async) | `{ cwd, command, timeout = 30, env }`, `ports = {}` | `{ exitCode, signal, message }` (`signal` omitted unless signal-terminated) | `Error` |
| `reconcileSuiteQueue` (async) | `{ cwd = null, env = process.env, signal = null } = {}`, `ports = {}` | Reconciled ticket count (integer) | `Error` |
| `readSuiteProgress` | `{ cwd, since = 0, env }`, `ports = {}` | `null`, `{ state: "unavailable", reason, pausedMs: 0 }`, or `{ ticket, state, position, queuedAt, startedAt, finishedAt, reason, pausedMs, ...evidence/outcome/counts/signalDiagnostics }` | None |
| `calculateCheckCapacity` | `{ checks, runs }`, `ports` | `{ cores, usableCores, cpuIds, freeMemory, load, personal, affinity, taskset, calculatedChecks, checks, calculatedRuns, runs, coresPerCheck, busy }` | `Error` |
| `configureCheckCapacity` | `{ env, checks, runs, owner, resources }`, `ports` | Capacity snapshot with `owner`, `observedAt`, `expiresAt` | `Error` |
| `releaseCheckCapacity` | `{ env, owner }`, `ports` | Boolean (whether matching snapshot was removed) | None |
| `readCheckStatus` | `{ env, checks, runs }`, `ports` | Active capacity snapshot plus `busyChecks`, `waitingChecks` | `Error` |

Injectable ports (all optional with native defaults):

| Group | Ports |
|---|---|
| Queue & lifecycle | `fs`, `now`, `sleep(ms)`, `alive(pid)`, `acquireLock(directory)`, `execute(command, { cwd, env, timeoutMs, onChild })`, `pid`, `uuid()`, `queueRoot`, `say(text)`, `source(cwd)`, `git(args, cwd)`, `processIdentity(pid)`, `stdout`, `stderr`, `signals`, `announceReceipt` |
| Executor & cleanup | `spawn`, `groupAlive(pgid)`, `kill(pid, signal)`, `sleep(ms)` |
| Machine capacity | `cores()`, `memory()`, `load()`, `platform`, `battery()`, `virtualized()`, `taskset()`, `spawnSync` |
