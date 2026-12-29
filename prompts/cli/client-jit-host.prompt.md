---
kind: native-only
reason: Durable SQLite writes, subprocess isolation with resource limits, wall-clock deadlines and line-delimited JSON-RPC over real pipes need verification against real processes and storage.
---

# Client JIT host

Compiles, validates, caches, and runs approved prompt operations locally inside a locked-down Python sandbox and SQLite inventory so repeat `pdd test --jit` runs execute on the developer's machine with zero hosted AI calls.

A generated local artifact can cheat on tests, loop forever, or leak tokens if it sees expected answers or runs without strict resource limits. Blind generation, deterministic sandbox ceilings, durable SQLite storage, and an honest `unknown` verdict keep local execution safe and trustworthy.

**In short**
- Starts when `pdd jit status|compile|invalidate` or `pdd test --jit` invokes `runtime-jit/bridge.mjs`.
- Limits: default ceilings of 5,000 ms, 64 MiB memory, 256 KiB output and artifact size, 1,000,000 VM steps, 20,000 AST nodes, nesting depth 64, call depth 32, 65,536-bit integers, 256 world writes, and 300,000 ms / 1 MiB for local providers.
- When it fails: rejected artifacts save nothing, timeouts or killed sandboxes answer `unknown`. PDD-specific sign-in tokens stay out of output, local agents, and the sandbox.

![Inputs, outputs and dependencies of cli/client-jit-host](../../.pdd/cards/cli/client-jit-host.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Port | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `generate` | `{ inputs, signal? }` | `{ artifact_bytes }` | `blind_input_violation` | `provider.exec` |
| `validate` | `{ bytes, vectors, target, profile }` | `{ approved: bool, profile?, evidence }` | `python_unavailable` | `vm.exec` |
| `execute` | `{ bytes, target, input, capabilities, limits }` | `{ status, result?, world_delta?, error? }` | `executor_timeout`, `output_limit` | `vm.exec` |
| `open_artifact_cache` | `{ state_dir?, filename? }` | `{ transact, status, invalidate, artifact_for, close }` | `non_regular_path` | `sqlite.sync` |
| `discover_operations` | `{ root }` | `{ operations }` | — | `fs.read` |
| `run_bridge` | `{ command: "status" \| "compile" \| "invalidate" \| "test", args }` | `{ exit_code: int, json }` | `usage_error`, `bridge_failed`, `runtime_unavailable` | `sqlite.sync`, `vm.exec`, `runtime.check` |

## External ports

- `vm.exec`
- `sqlite.sync`
- `provider.exec`
- `runtime.check`
- `fs.read`

## Dependencies

- [Client JIT CLI bridge](client-jit-cli.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One prompt from hosted run to local cache: a run with Sam

This module runs real Node.js 22 processes, SQLite files, OS resource limits, and JSON-RPC pipes, so it is verified on a real machine. It supplies `ports.moduleHost`, `ports.cache`, and `config.operations` to `@promptdriven/runtime-client`.

Discover (`discover_operations`). Sam opens the example workspace `~/work/calc`, which holds `prompts/increment.prompt.md`, `contracts/increment.md`, and Story cases. The host discovers prompt operations under `prompts/**/*.prompt.md` (and under `runtime.root` when configured in `pdd.json`) named by explicit vector files (`test/client-jit/*.json` or `tests/client-jit/*.json`, which win when present) or approved Story scenarios (`test/runtime/*.json`, `tests/runtime/*.json`, `tests/*.json`, limited to steps whose checks fix the full outcome with `equals` and carry no `$` references). Source capture also follows scenario-only shared starting world (`initial_world.$seed`) JSON dependencies recursively—refusing path traversal, symlinks, protected paths, and cycles—so base-only edits change the capture digest; scenario expansion resolves `initial_world.$seed` and its RFC 6901 `set` overrides on a fresh copy identically to `@promptdriven/runtime-client` and fails explicitly on missing, unsafe, invalid, cyclic, or unsupported references rather than leaving directives unresolved. When expanding compact Story scenarios for both execution and Story-derived validation vectors, the host resolves named `seeds` and step `from` inputs first, applies RFC 7396 `patch` overrides second, and applies RFC 6901 `set` pointer assignments last (matching the canonical compact scenario compiler and preserving untouched fields); if a step uses an unsupported, conflicting, or unresolvable input form, expansion fails explicitly and discovery declines to derive a vector with a coded reason instead of defaulting the input to `{}`. When `pdd.json` configures `"runtime"` (`runtime.root`, `runtime.upload_allowlist`, and/or `runtime.include`) or legacy `pdd-source.json` is present, discovery and capture include resolved extra source files while failing closed on symlinks and excluding every path outside the allowlist.

Cold hosted run (`run_bridge`). Sam runs `pdd test --jit` with `PDD_RUNTIME_URL` set and no `--offline`. Before installing any compiled scenario overlay, the bridge measures pre-overlay authored line counts and binds `authoredLineCount` on the host ports passed to the Runtime Client. The bridge resolves `@promptdriven/runtime-client` from `PDD_RUNTIME_CLIENT_PATH`, else the higher SemVer between `~/.pdd/runtime-client/current` and the bundled copy. Her first pass runs `{"value": 1}` (expected `2`) on the hosted Prompt Interpreter (`route: "hosted"`, `state: "passed"`, `1` hosted AI call). Once warm passes send a compile hint, the host compiles locally.

Blind generation (`generate`). The host calls `generate(inputs, { signal })` with only the allowlisted fields (`project_id`, `target`, `compiler_id`, `toolchain_id`, `execution_abi`, `platform`, `prompt`, `sources`, `interfaces`, `declared_ports`). **The generator never sees approved vectors, expected values, or Story checks—if any appear, `generate` throws `TypeError` before any provider runs.** In `auto` mode, `builtin` lowers an authored ```` ```sim-ast <op> ```` block with `0` AI calls first; otherwise `auto` checks local agents on `PATH` in order `pdd-codex`, `codex`, `pdd-claude`, `claude` (returning `no-local-agent` if none exist). A provider runs once in an empty temp folder with zero retries and never spends usage-limit resets. The generated artifact is a closed canonical `prompt-runtime.sim-ast.v1` JSON object (`schema_version`, `vm_version: "1"`, `classification: "compilable"`, `operations`, `python_source`, optional `notes`) so equal programs produce one SHA-256.

The local compiler inherits ordinary runtime settings such as `PATH`, `HOME`, and `LANG`. Provider settings and credentials under `ANTHROPIC_*`, `OPENAI_*`, `AWS_*`, `GOOGLE_*`, and `GEMINI_*` pass through, along with `CLAUDE_CODE_USE_BEDROCK`, `CLAUDE_CODE_USE_VERTEX`, and `CLAUDE_CODE_USE_FOUNDRY`. The child also receives `CLAUDE_CONFIG_DIR`, `CODEX_HOME`, `PDD_STATE_DIR`, `PDD_NATIVE_BIN_DIR`, `GH_TOKEN`, and `GITHUB_TOKEN` when present so local tools can use the selected installation and sign-in. The Codex and Claude wrappers also keep their executable and runtime directory overrides (`PDD_CODEX_BIN`, `PDD_CLAUDE_BIN`, `PDD_CODEX_RUNTIME_ROOT`, and `PDD_CLAUDE_RUNTIME_ROOT`).

The compiler filter drops private PDD variables outside the wrapper settings above, including `PDD_RUNTIME_TOKEN`, `PDD_ACCESS_TOKEN`, and `PDD_AUTH_TOKEN`. It drops parent agent session settings such as `CODEX_THREAD_ID` and `CLAUDECODE`, shell and Node startup hooks such as `BASH_ENV`, `ENV`, and `NODE_OPTIONS`, and unrelated secrets such as `SSH_AUTH_SOCK`, `NPM_TOKEN`, `STRIPE_*`, `DATABASE_URL`, and names ending in `_TOKEN`, `_SECRET`, `_API_KEY`, or `_PASSWORD` outside the permitted provider settings. Name matching is case-insensitive.

Sandboxed validation (`validate`). Before storing anything, the host spawns `python3 -I -S runtime-jit/sim-ast-vm.py --validate` in its own process group with a clean environment (`LANG` and `LC_ALL` only) talking line-delimited JSON-RPC over stdin and stdout. The AST VM walks a strict Python AST allowlist with zero `eval`, `exec`, `compile`, imports, classes, lambdas, `try`, `with`, or dunder access. It enforces 256 KiB source, 20,000 AST nodes, nesting depth 64, call depth 32, 1,000,000 items, 65,536-bit integers, 256 world writes, a unified step and allocation meter, `RLIMIT_CPU`, `RLIMIT_FSIZE=0`, `RLIMIT_NPROC=0`, and Linux `RLIMIT_AS`. Default ceilings are `timeMs: 5000`, `memoryBytes: 64 MiB`, `outputBytes: 256 KiB`, `artifactBytes: 256 KiB`, `steps: 1000000`, `providerMs: 300000`, and `providerBytes: 1 MiB`. If Sam's candidate artifact returns `2` for every input, it fails the approved vector `{"value": 41}` (expected `42`), returns `status: "rejected"`, saves nothing, and waits 60 seconds before retry.

Durable SQLite inventory (`open_artifact_cache`). When validation passes, the host opens `<state_dir>/client-jit/inventory.sqlite` (directory `0700`, file `0600`, refusing symlinks and non-regular paths, `PRAGMA busy_timeout=5000`, `user_version = 1`, synchronous `BEGIN IMMEDIATE` transactions with rollback on throw, preserving exact integers beyond `2^53`).

```sql
CREATE TABLE inventory (workspace TEXT PRIMARY KEY, data TEXT NOT NULL, updated_at INTEGER NOT NULL);
CREATE TABLE scratch (workspace TEXT NOT NULL, key TEXT NOT NULL, data TEXT NOT NULL, updated_at INTEGER NOT NULL, PRIMARY KEY (workspace, key));
CREATE TABLE counters (workspace TEXT NOT NULL, name TEXT NOT NULL, value INTEGER NOT NULL, PRIMARY KEY (workspace, name));
```

Counters track `generations`, `ai_generations`, `local_executions`, `revalidations`, and `invalidated`. Sam runs `pdd jit status` and sees `1` validated artifact in `pdd.client-jit.v1` JSON.

Warm local runs, restart, revalidation, and invalidation (`execute`). Sam runs `pdd test --jit` with a new input `{"value": 4}` (expected `5`), and again after restarting `pdd` with `{"value": 7}` (expected `8`). Both run via `python3 -I -S runtime-jit/sim-ast-vm.py --execute` on her machine (`route: "client"`, `state: "passed"`, `execution_kinds: ["local-jit"]`, `0` hosted AI calls, `0` new generations). When only approved vectors change for the same `(path, operation, semantic_digest)`, the host revalidates the stored artifact in the VM with `0` AI calls (`revalidations`) before triggering generation.

When Sam edits the example contract `contracts/increment.md`, the cached artifact no longer matches and answers `artifact-mismatch`, and her next online run falls back to the hosted Prompt Interpreter and stores `1` new artifact.

Running `pdd test --jit --offline` runs locally with `0` network calls, and her PDD-specific sign-in token never appears in `stdout`, JSON, local agents, or the VM sandbox.

Bridge exit codes are `0` (done), `1` (check or compile failed), `2` (usage error), `3` (not proved), `4` (unexpected bridge error `bridge-failed`), and `5` (Runtime Client, hosted auth, or `python3` unavailable).

## When something goes wrong

**Any timeout, budget overflow, crash, or lost reply after execution starts returns `unknown`, never `returned`.** Before an external `port` or `call_prompt` dispatch, artifact faults return `unavailable` and missing capabilities return `refused`; after a dispatch, every non-domain stop returns `unknown`.

| What goes wrong | What Sam or the caller sees | What the host does next |
|---|---|---|
| `generate` receives vectors, expected values, or Story checks | `blind_input_violation` (`TypeError`) | Stops before running any provider |
| Candidate artifact fails an approved vector or AST rule | `status: "rejected"` with vector or `ast-*` reason | Stores nothing; waits 60 seconds before next attempt |
| Contract or prompt changes after caching | `artifact-mismatch` on old artifact | Invalidates stale entry; online `test` falls back to hosted interpreter |
| Artifact loops forever or passes its wall-clock deadline (for example 500 ms) | `status: "unknown"` (`executor_timeout`) | Kills the VM process group |
| Artifact exceeds output, memory, or step ceiling | `status: "unknown"` (`output_limit`) | Kills the VM process group |
| Artifact fault or missing capability happens before external dispatch | `unavailable` or `refused` | Stops cleanly without claiming `returned` |
| Non-domain stop happens after external `port` or `call_prompt` dispatch | `status: "unknown"` | Discards unconfirmed output |
| `python3` is missing on `PATH` | `unavailable` (`python_unavailable`); bridge exit `5` | Refuses `compile` and `test`; `status` and `invalidate` still work |
| Inventory path is a symlink or non-regular file | `non_regular_path` | Refuses to open or write SQLite |
| Runtime Client, hosted token, or hosted check entry is missing | `runtime_unavailable`; bridge exit `5` | Stops hosted run without leaking tokens |
| Bad bridge flags or `invalidate` without one target or `--all` | `usage_error`; bridge exit `2` | Writes usage error to `stderr` |
| Unexpected host exception | `bridge_failed`; bridge exit `4` (`{"ok": false, "error": {"code": "bridge-failed", "message"}}`) | Rolls back any open SQLite transaction |

## Checks on a real machine

**Each check runs real Node.js 22, real SQLite, and real `python3` sandbox processes in a temp workspace with no fakes for the host.**

1. Run a cold hosted check of the example prompt `prompts/increment.prompt.md` with `{"value": 1}` (expected `2`) against a loopback Prompt Interpreter that emits a compile hint; confirm `route: "hosted"`, `state: "passed"`, `1` hosted AI call, and `1` validated artifact in `pdd jit status`.
2. Run `pdd test --jit` with a new input `{"value": 4}` (expected `5`) and again after restarting `pdd` with `{"value": 7}` (expected `8`); confirm `route: "client"`, `execution_kinds: ["local-jit"]`, `0` hosted AI calls, and `0` new generations.
3. Submit an artifact returning `2` for every input against approved vector `{"value": 41}` (expected `42`); confirm `status: "rejected"` and `0` stored artifacts.
4. Edit the example contract `contracts/increment.md`. Confirm the cached artifact answers `artifact-mismatch`, and the next online run falls back to `route: "hosted"` and stores `1` new artifact.
5. Run an infinite-loop artifact with a `500 ms` deadline and memory/output bombs; confirm the VM process group is killed and the result is `status: "unknown"`, never `returned`.
6. In a fresh workspace, use a local generation executable that records its actual child environment. Confirm it runs and that `PATH`, `HOME`, provider credentials, and wrapper settings keep their original values while `SSH_AUTH_SOCK`, `NPM_TOKEN`, `BASH_ENV`, and `PDD_RUNTIME_TOKEN` are absent. Run cold and cached `pdd test --jit --offline` checks with a synthetic PDD-specific sign-in token present in the parent. Confirm `0` network calls and no token in `stdout`, JSON, or VM environments.
7. Verify SQLite `0600` file mode, symlink refusal, transaction rollback on throw, `auto` generator order, Story-derived vectors, and seeded property checks proving generator blindness and fail-closed `unknown` classification.

## Compiler model, reasoning effort, provenance, and strict mode

`pdd jit compile` accepts optional invocation-scoped `--model <MODEL>`, `--effort <LEVEL>`, and opt-in `--strict-compiler` without modifying user provider configs or making any extra model call solely to identify the provider.

- **Invocation-scoped selection**: validates `--model` and `--effort` against strict safe identifier allowlists (rejecting leading `-`, whitespace/control characters, path-like or secret-like values before spawning any provider) and preserves provider defaults when omitted. Passes `--model <MODEL>` and `-c model_reasoning_effort="<LEVEL>"` to `codex` / `pdd-codex`, and `--model <MODEL>`, `--effort <LEVEL>`, and `--output-format json` to `claude` / `pdd-claude`. Rejects unsupported settings (including `builtin` with `--model`/`--effort`, unsupported provider effort levels, or provider-rejected settings reported via stderr or structured JSON errors) as `outcome: "unsupported"` (`error_code: "unsupported_compiler_setting"`) with sanitized diagnostics.
- **Provider-specific independent observation without extra calls**: parses only provider-native metadata from the single compiler invocation — Claude JSON stdout envelope (requiring explicit `model` or a single-entry `modelUsage`, never guessing across multiple models) and Codex leading header block on stderr (stopping at the header separator so later output cannot spoof settings), recording unobservable or ambiguous values as `"unknown"`. Never exposes prompt contents, approved vectors, credentials, account/session IDs, local paths, or raw transcripts in receipts or diagnostics.
- **Atomic provenance and cache hits**: stores sanitized compiler `provenance` (`provider`, `requested_model`, `requested_effort`, `observed_model`, `observed_effort`) atomically on the accepted artifact record keyed by `artifact_digest` in SQLite. Cache hits (including concurrent claim hits with no local generate event) return `outcome: "reused"`, never overwrite stored provenance, and report the current caller's `requested_model`/`requested_effort` separately from the reused artifact's `provenance`.
- **Opt-in strict mode (`--strict-compiler`)**: rejects unverified (`compiler_unverified`, including cached artifacts with `"unknown"` provenance) or mismatched (`compiler_mismatch`) runs before storing newly generated artifacts and before accepting mismatched/unverified cached artifacts (`status: "rejected"`, exit `1`), without clearing retry backoff for unrelated operations. Ordinary mode continues accepting vector-valid artifacts and honestly reporting `verified` and `mismatch`.
