---
kind: native-only
reason: Durable SQLite writes, subprocess isolation with resource limits, wall-clock deadlines and line-delimited JSON-RPC over real pipes need verification against real processes and storage.
---
# Client JIT host

Own `runtime-jit/module-host.mjs`, `runtime-jit/sim-ast-vm.py`, `runtime-jit/cache.mjs`, `runtime-jit/operations.mjs` and `runtime-jit/bridge.mjs`. Together they are the PDD host side of Client JIT. The published `@promptdriven/runtime-client` package owns the protocol, the artifact inventory policy, `prepareClientJit`, the client root and `executeArtifact`. This host supplies the ports that those modules call: `ports.moduleHost`, `ports.cache` and `config.operations`. The modules use Node 22 built-ins and Python 3 standard library only, with no npm dependencies.

## Domain decisions

- The execution ABI is `prompt-runtime.sim-ast.v1` with `vm_version` `"1"`: a closed JSON record with `schema_version`, `vm_version`, `classification` (`"compilable"`), `operations` (`{name: {mode: "ast", entry_fn}}`), `python_source` and an optional `notes` string. The host encodes it in one canonical byte form so equal programs share one SHA-256.
- Generation is blind. `generate(inputs, {signal})` accepts only the allowlisted fields `project_id`, `target`, `compiler_id`, `toolchain_id`, `execution_abi`, `platform`, `prompt`, `sources`, `interfaces` and `declared_ports`. Any other field (vectors, expected values, checks) throws a `TypeError` before any generator runs.
- Approved vectors come from `test/client-jit/*.json` or `tests/client-jit/*.json`: `{entry_path, operation, profile?, vectors: [{input, expected | expected_error, world?, world_fields?, expected_world?, effects?, dependencies?, clock?, randomness?}]}`. The person approves them like Story expectations. They are never part of a source closure.
- Never lie about an outcome. A timeout, a step or size budget, a killed executor or a malformed reply after start is `unknown`. A `port` or `call_prompt` dispatch that comes back `refused` or `unavailable` did not run; any other dispatch may have had an effect. Before such a dispatch, an artifact fault is `unavailable` (the caller may fall back to the hosted interpreter) and a missing capability is `refused`. After it, every non-domain stop is `unknown`.
- Generators: `builtin` lowers an authored ` ```sim-ast <operation> ` block from the prompt or its sources and makes 0 AI calls. An injected `generate(blind, {signal})` function serves tests. `codex`, `pdd-codex`, `claude` and `pdd-claude` run the provider CLI once per compile, never retry, never spend or request a usage-limit reset, and return no artifact on a non-zero exit.

## Boundary and runtime contract

| Export | Contract |
|---|---|
| `createPddModuleHost({provider, providerCommand, providerArgs, generate, python, limits, onEvent, invokeEffect, reconcileEffect})` | Returns `{generate, validate, execute}` plus `invokeEffect` and `reconcileEffect` only when given. Local ceilings default to `timeMs` 5000, `memoryBytes` 64 MiB, `outputBytes` 256 KiB, `artifactBytes` 256 KiB, `steps` 1,000,000, `providerMs` 300,000, `providerBytes` 1 MiB. |
| `generate(inputs, {signal})` | Returns a `Uint8Array`: the canonical artifact, or 0 bytes when there is no valid artifact or it is larger than `artifactBytes`. Provider runs use an empty temporary folder as the working folder, the prompt on stdin, `exec --skip-git-repo-check --sandbox read-only -` for Codex and `-p --output-format text` for Claude, bounded stdout and process-group kill on abort or timeout. |
| `validate(bytes, vectors, {signal, target, profile})` | Returns `{approved: true, profile: sorted copy, evidence: {abi, vm_version, vectors, uses}}` or `{approved: false, evidence: {code, vector?, vectors?}}`. Steps: decode; run `sim-ast-vm.py --validate`; refuse when a used capability is outside `profile` (`world_get` needs `world-read` or `world-write`, `world_set` and `world_delete` need `world-write`, `port` needs `simulated-resource`, `live-read` or `live-write`, `call_prompt` needs `nested-call`); run every vector in a fresh subprocess; compare result or domain error by deep equality after integer normalization, and the world after its writes with `expected_world`. A vector without `expected_world` allows no writes. Evidence never holds expected or actual values. |
| `execute({bytes, target, input, capabilities, limits, signal})` | Uses `min(limits.timeMs, local timeMs)` and the same rule for output and memory. Returns one closed outcome: `{status: "returned", result, world_delta?}`, `{status: "domain-error", error: {code, reason?, details?}, world_delta?}` (only when it wrote), or `{status: "unavailable" \| "refused" \| "cancelled" \| "unknown", error: {code, reason}}`. Caller abort is `cancelled`. |
| `openArtifactCache({stateDir, filename})` | Opens `<stateDir>/client-jit/inventory.sqlite` (folder `0700`, file `0600`, refuses a non-regular path) with `node:sqlite` `DatabaseSync`, `PRAGMA busy_timeout=5000` and `user_version` 1. `transact(workspace, update)` runs one synchronous read-modify-write inside `BEGIN IMMEDIATE`, commits, and on any throw or async update runs `ROLLBACK` and rethrows. Also `scratch(workspace).transact(key, update)`, `count`, `counters`, `status(workspace?)`, `invalidate(workspace, {path?, operation?})`, `invalidateStale(workspace, targets)` and `close()`. `stateDir` defaults to `PDD_STATE_DIR`, then `~/.local/state/pdd`. |
| `captureRepository(root)`, `discoverOperations({sources})`, `createOperationsPort()` | Capture `prompts/**/*.prompt.md`, the `.md` files they link under `## Dependencies`, `user_stories/**/*.md`, scenario JSON and vector files (regular files up to 1 MiB, 32 MiB in all). Rows match `config.operations`: `{path, operation, files, called_interfaces, declared_resources, declaration, vectors, profile}` from each prompt's Runtime interface block. Dependency edges to missing files are `optional: true`; edges into `test/`, `tests/` or `user_stories/` are dropped. |
| `node runtime-jit/bridge.mjs <status\|compile\|invalidate\|test>` | The JSON CLI for the Rust `pdd` command, specified in the [bridge contract](../../runtime-jit/CONTRACT.md). It also exports `createClientJitHost`, `loadRuntimeClient`, `operationTarget`, `localCheck` and `runBridge`. |

```sql
CREATE TABLE inventory (workspace TEXT PRIMARY KEY, data TEXT NOT NULL, updated_at INTEGER NOT NULL);
CREATE TABLE scratch (workspace TEXT NOT NULL, key TEXT NOT NULL, data TEXT NOT NULL, updated_at INTEGER NOT NULL, PRIMARY KEY (workspace, key));
CREATE TABLE counters (workspace TEXT NOT NULL, name TEXT NOT NULL, value INTEGER NOT NULL, PRIMARY KEY (workspace, name));
```

Row data is JSON in which unsafe integers keep their exact digits. Counters are `generations`, `ai_generations` (provider runs), `local_executions` (AI calls saved) and `invalidated` (artifacts removed by `invalidate` or a stale digest).

### Sandbox protocol

The host starts `python3 -I -S runtime-jit/sim-ast-vm.py --validate|--execute` in its own process group with an empty environment except `LANG`/`LC_ALL`. The first stdin line is the request `{artifact, operation, input?, limits: {steps, output_bytes, memory_bytes, cpu_seconds}}`. In execute mode the VM writes `{"rpc": n, "method": "world" | "port" | "call_prompt" | "clock" | "randomness", "params": {...}}` and reads `{"rpc": n, "value" | "outcome" | "refused" | "error"}`; the last line is `{"done": outcome}`. Validate mode prints `{"ok": true, "uses": [...]}` or `{"ok": false, "code", "reason"}`.

The VM parses with `ast` and walks an allowlist; it never calls `eval`, `exec` or `compile`. It admits only top-level functions with plain positional parameters and literal module constants; no imports, classes, lambdas, `try`, `with`, globals, decorators, starred arguments, format specs, names starting with `__`, or the names `eval`, `exec`, `open`, `getattr`, `setattr`, `globals`, `type` and similar. Functions and capabilities are only called by name; methods come from a fixed list for `str`, `list` and `dict`. Limits: 256 KiB source, 20,000 nodes, nesting depth 64, call depth 32, 1,000,000 items per value, 65,536-bit integers, `round` digits within ±400, 256 world writes. One step meter bounds work and allocation: each node, loop item, copied JSON node and materialized item costs a step, and each new or scanned string or list costs 1 step per 16 items, checked before large values are built. It sets `RLIMIT_CPU`, `RLIMIT_FSIZE=0`, `RLIMIT_NPROC=0` and, on Linux, `RLIMIT_AS` from `memoryBytes`; on macOS the step meter and the CPU and wall-clock limits are the memory bound. The world capability fetches the caller's view once, records each read field's version, refuses reads of fields outside the view's `field_versions`, stages writes and deletes, and returns `world_delta: {transaction_id, view_revision, reads, writes}`. The caller's world contract checks written field names and values.

## Error mapping and failure behavior

- Python missing or unable to start: `unavailable` `python-unavailable`; validation rejects with that code.
- Wall-clock deadline: kill the process group, `unknown` `executor-timeout`. Step, size or recursion budget: `unknown`. CPU limit kill or exit without a `done` line: `unknown` `executor-exited`. Too much stdout: `unknown` `output-limit`.
- Malformed VM line, malformed final outcome or a capability that throws or returns a non-closed outcome: `unknown`.
- Provider missing, non-zero exit, timeout, oversized or invalid output: 0 bytes, so the inventory rejects with backoff. Abort rejects with the signal's reason.
- Cache: a failed update leaves the row unchanged; a non-regular inventory path throws.
- Bridge exit codes: 0 done, 1 a check or compile did not pass, 2 usage, 3 not proved (nothing ran locally or a step needs the hosted interpreter), 4 an unexpected bridge error (JSON `bridge-failed`), 5 the Runtime Client or Python is unavailable.
- A dependency link that cannot be decoded is skipped, never fatal.

## Real-host verification cases

- `test/client-jit-host.test.mjs`: SQLite restart, `0600` mode, rollback and workspace isolation; AST rejection of imports, `__class__`, `eval`, `open`, `getattr` and lambdas; step, memory, power, recursion and wall-clock bombs end `unknown`; world, port, nested call, clock and randomness mediation; refused, malformed and domain-error paths; output ceiling and cancellation; blind generation; a fake provider executable in an empty folder with abort; wrong-artifact rejection; stale-digest refusal; the bridge JSON contract; and the Story scenario `test/runtime/client-jit-host.json`.
- `test/client-jit-host.formal.test.mjs`: seeded PRNG worlds against the real host code. Generator inputs with any validation field always throw; a local result is `returned` only when the host confirmed a `returned` outcome, and malformed, failing or hanging hosts end `unknown`.
- `scripts/prove-client-jit.mjs` with `PDD_RUNTIME_CLIENT_PATH`: a cold Check on a loopback Client JIT v1 server records demand and a compile hint, the hint compiles into SQLite, a changed input runs `local-jit` with 0 hosted calls, a contract edit is refused and invalidated, and a new process reuses the inventory.

## Dependencies

- [Client JIT bridge contract](../../runtime-jit/CONTRACT.md).
