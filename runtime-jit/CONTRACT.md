# Client JIT bridge contract

`runtime-jit/bridge.mjs` is the JSON entry point that the `pdd` command calls for Client JIT. It needs Node.js 22.16 or later. `compile` and `test` also need `python3` on `PATH`.

```text
node runtime-jit/bridge.mjs status [--json] [options]
node runtime-jit/bridge.mjs compile [--json] [PROMPT] [--operation OP] [--force] [--provider NAME] [options]
node runtime-jit/bridge.mjs invalidate [--json] (PROMPT | --operation PATH[#OP] | --all) [options]
node runtime-jit/bridge.mjs test [--json] [--offline] [STORY...] [options]
```

## Options

| Option | Meaning | Default |
|---|---|---|
| `--json` | Print exactly one JSON object and a newline on stdout. | Human text |
| `--root DIR` | Repository root. | `PDD_JIT_WORKSPACE` when it is a path, else the nearest folder at or above the current folder with `.git` or `prompts/`, else the current folder |
| `--state-dir DIR` | State folder. The inventory is `<DIR>/client-jit/inventory.sqlite`. | `PDD_STATE_DIR`, then `~/.local/state/pdd` |
| `--workspace ID` | Inventory workspace: 1 to 160 of `A-Z a-z 0-9 _ . : -`. | `PDD_JIT_WORKSPACE` when it is an ID; when it is a path (it contains `/` or `\`), `repo-` + 16 hex characters of SHA-256 of that real path; else the same over the real root path |
| `--project-id ID` | Project ID that hosted compile hints must match. Same character rule as the workspace. Every command uses it. | `PDD_JIT_PROJECT_ID`, then `local-` + 16 hex characters of SHA-256 of the workspace ID |
| `--offline` | `test` runs only on this machine and makes no network call, also when `PDD_RUNTIME_URL` is set. | Off |
| `--provider NAME` | `auto`, `builtin`, `codex`, `pdd-codex`, `claude` or `pdd-claude`. Only `compile` generates. `auto` uses an authored ` ```sim-ast <operation> ` block (0 AI calls), else the first of `pdd-codex`, `codex`, `pdd-claude`, `claude` on `PATH`. | `auto` |
| `PROMPT` (compile) | Limit `compile` to the operations of one prompt path. | All |
| `--operation OP` | `compile`: one operation, as `OP` (with `PROMPT`, or matched in every prompt when the value has no `/` and does not end in `.md`), `PATH#OP` or `PATH`. `invalidate`: `PATH#OP` or `PATH`. | All |
| `--force` | `compile` removes the selected artifacts first, then compiles again. | Off |
| `--story NAME` | Limit `test` to Stories or scenario files whose path contains `NAME`. Positional `STORY` operands do the same. | All |
| `--all` | `invalidate` removes every artifact, journal and world row of the workspace. | Off |
| `PROMPT` (invalidate) | Same as `--operation PROMPT`. | None |

Options also accept the `--name=value` form. Unknown options and commands, positional operands on `status` or `compile`, an invalid workspace or project ID, and an `invalidate` without exactly one of `PROMPT`, `--operation` or `--all` exit with code 2 and print a message on stderr.

The bridge reads these variables:

| Variable | Use |
|---|---|
| `PDD_STATE_DIR` | State folder. |
| `PDD_JIT_WORKSPACE` | Repository path (as `pdd` sets it) or workspace ID. |
| `PDD_JIT_PROJECT_ID` | Project ID, when `--project-id` is not given. |
| `PDD_RUNTIME_CLIENT_PATH` | Runtime Client folder. |
| `PDD_PACKAGE_ROOT` | Installed `@promptdriven/pdd` package root (set by the npm launcher), used as a fallback root when resolving `@promptdriven/runtime-client`. |
| `PDD_RUNTIME_URL` | Hosted server. When set, `test` runs hosted Checks (see below) unless `--offline` is given. Only `test` makes network calls. |
| `PDD_RUNTIME_TOKEN`, then `GH_TOKEN`, then `GITHUB_TOKEN` | The sign-in token for hosted `test`. |

The token goes only into request headers to `PDD_RUNTIME_URL` and the `gh` port of the Runtime Client. The bridge never prints it and removes it from relayed stderr. Local agents get the caller's environment without `PDD_RUNTIME_TOKEN`, `GH_TOKEN`, `GITHUB_TOKEN`, `PDD_AUTH_TOKEN`, `PDD_RUNTIME_URL` and `PDD_JIT_MODE`; the sandbox gets only `LANG` and `LC_ALL`.

## Runtime Client resolution

The bridge loads `client-jit-entrypoints.mjs`, `artifact-inventory.mjs`, `local-module-host.mjs`, `client-jit.mjs` and `client-jit-root.mjs` from `src/runtime/` of the first folder that has them:

1. `PDD_RUNTIME_CLIENT_PATH` (a package root). When it is set but does not hold the modules, the bridge stops looking.
2. `runtime-jit/vendor/runtime-client` (a bundled copy).
3. The installed `@promptdriven/runtime-client` package, resolved from `runtime-jit/bridge.mjs` and (when set) from `PDD_PACKAGE_ROOT` (covering hoisted, nested, pnpm, and Volta layouts).

## Exit codes

| Code | Meaning |
|---|---|
| 0 | Done. For `test`, every scenario passed. For `compile`, every operation with vectors is ready (also when there are none). |
| 1 | A `test` scenario failed, or a `compile` result is not `ready`. |
| 2 | Usage error. |
| 3 | `test` did not prove a scenario: no local artifact, unsupported scenario, or a step that needs the hosted interpreter. |
| 4 | The bridge stopped on an unexpected error. With `--json` it prints `{"ok": false, "error": {"code": "bridge-failed", "message"}}`. |
| 5 | The Runtime Client (all commands except `status` and `invalidate`) or Python 3 (`compile`, `test`) is not available. For hosted `test`: no token (`runtime-auth-missing`), no hosted Check entry in the Runtime Client (`hosted-check-unavailable`), or no report (`hosted-check-failed`). |

## JSON output

Every object has `"schema": "pdd.client-jit.v1"` and `"command"`. Integers above 2^53 keep their exact digits.

### `status`

```json
{
  "schema": "pdd.client-jit.v1", "command": "status", "ok": true,
  "workspace": "repo-0123456789abcdef", "state_path": "/home/me/.local/state/pdd/client-jit/inventory.sqlite",
  "runtime_client": {"available": true, "source": "env", "version": "2.1.0"},
  "python": {"available": true},
  "operations": {"total": 3, "eligible": 2, "compiled": 1},
  "percent_compiled": 50,
  "artifacts": 1, "invalidated": 0, "ai_calls_saved": 12, "ai_generations": 1,
  "targets": [{"path": "prompts/increment.prompt.md", "operation": "increment", "eligible": true, "vector_source": "stories", "compiled": true}]
}
```

- `eligible`: a Story step or vector file names the operation of a plain-prose prompt under `prompts/`, its source closure is complete, and it has approved vectors.
- `vector_source`: `"vectors"` when explicit vector files `test/client-jit/*.json` or `tests/client-jit/*.json` name the operation (they win), `"stories"` when the vectors come from Story scenarios (`test/runtime/*.json`, `tests/runtime/*.json`, `tests/*.json`), else `null`. A Story step gives a vector only when its checks fix the whole outcome with `equals`: the whole result, the error code or whole error, and for world writes the whole world. The generator never sees vectors. A staged migration test's local comparison record (`.pdd/local-comparison/<test path>`) gives its vectors their starting resources, effects and trace. Discovery declines a vector whose starting state it cannot restore, or that gives the same input and state a different outcome than another test (`starting-state-unrepresented`, `starting-state-missing`, `ambiguous-starting-state`).
- `compiled`: the inventory pins the current spec (semantic digest, profile and vectors). `test` uses the same check, so the two never disagree. When only the vectors changed (for example, a new Story input), the host first validates the stored artifact for the same semantic digest against the new vectors on this machine with 0 AI calls. If it passes, it is stored again and counts as compiled (counter `revalidations`). If it fails, the operation is not compiled until the next `compile`.
- `percent_compiled`: `round(100 * compiled / eligible)`, or 0 when nothing is eligible.
- `ai_calls_saved`: local executions that returned or gave a domain error. Each one replaces a hosted interpreter call.
- `ai_generations`: provider runs (`codex`, `claude` and their `pdd-` forms). `auto` with an authored block adds 0.
- `invalidated`: artifacts removed so far by `invalidate`, `compile --force` and stale semantic digests.

Without the Runtime Client, `status` still exits 0 with `invalidated`, `"runtime_client": {"available": false}`, `"operations": null`, `"percent_compiled": null`, and `targets` from the inventory (`path`, `operation`, `semantic_digest`, `artifact_digest`, `profile`, `compiler_id`, `validated_at`).

Human form:

```text
Client JIT  [##########..........] 50% compiled
  1 of 2 eligible operations have a validated local artifact.
  1 cached artifact · 0 invalidated · 12 AI calls saved · 1 AI generation
```

### `compile`

```json
{"schema": "pdd.client-jit.v1", "command": "compile", "ok": true, "workspace": "repo-…", "provider": "auto",
 "results": [{"path": "prompts/increment.prompt.md", "operation": "increment", "status": "ready"}], "ai_generations": 0}
```

`status` per operation: `ready`, `rejected`, `backoff`, `busy`, `budget`, `revoked`, `queue-full` (from the Runtime Client inventory), `no-vectors` or `ineligible` (closure incomplete). A `rejected` operation waits 60 seconds before the next attempt.

A result that is not `ready` has `"reason"` (one sentence) and `"error": {"code", "message"}` when the host saw why. Codes: `no-local-agent` ("No local coding agent found. Install or log in to codex or claude, or pass --provider."), `provider-failed` (with the exit code and the agent's last stderr line, for example "claude exited with code 1: Not logged in"), `provider-timeout`, `provider-output-limit`, `interpreted-only`, `artifact-invalid`, `no-sim-ast-block`, and validation codes such as `vector-mismatch` ("The artifact gave a different outcome for approved vector 2 of 5.") and the sandbox codes `ast-*`, which name the refused construct ("The artifact uses Python that the sandbox does not allow (ast-rejected): is and is not may only compare with None, True or False."). The human form prints the reason after the status, and the exit code is 1.

### `invalidate`

```json
{"schema": "pdd.client-jit.v1", "command": "invalidate", "ok": true, "workspace": "repo-…",
 "removed": [{"path": "prompts/increment.prompt.md", "operation": "increment", "semantic_digest": "…"}]}
```

`invalidate` needs exactly one of `PROMPT`, `--operation` or `--all`. Otherwise it exits 2. It does not need the Runtime Client or Python.

### `test`

`test` has two modes, given in `"mode"`.

**`"hosted"`** (`PDD_RUNTIME_URL` is set and `--offline` is not given). The bridge runs the Runtime Client's own Check path (`runCheck` from `src/runtime-seam.mjs` when present, otherwise `runCheck` from `@promptdriven/runtime-client`'s `src/runtime/index.mjs` with PDD's test-selection and exit ports bound) with this host's `createClientJitHost(...).config` as its `clientJit` config, the same SQLite inventory, workspace and project ID as `status`:

- A Story whose steps have no validated artifact goes to the hosted interpreter. The server records demand and, after enough runs, answers with a compile hint.
- A hint compiles on this machine with the `auto` provider, is validated in `sim-ast-vm.py` and is stored before `test` returns, so `status` shows it at once.
- A Story whose steps all have validated artifacts runs on a client root on this machine: `local-jit` steps, 0 hosted interpreter calls. This includes new Story inputs (see `compiled` under `status`).
- A stale artifact (changed prompt or contract) is dropped, and the Story goes back to the hosted interpreter.

```json
{"schema": "pdd.client-jit.v1", "command": "test", "ok": true, "mode": "hosted", "workspace": "repo-…", "runtime_exit_code": 0,
 "rows": [{"test_path": "test/runtime/increment.json", "story": "increment", "state": "passed", "route": "client",
   "steps": [{"step_id": "add", "status": "returned", "execution_kind": "local-jit"}]}],
 "summary": {"passed": 1, "failed": 0, "not_run": 0, "other": 0, "local_steps": 1, "ai_calls_saved": 1, "hosted_rows": 0}}
```

`route` is `client` (the Story ran on this machine) or `hosted` (the hosted interpreter judged it; `steps` is empty). `state` is the Runtime Client's state with `_` for spaces. Human progress from the Runtime Client goes to stderr.

**`"offline"`** (no `PDD_RUNTIME_URL`, or `--offline`). No network call:

```json
{"schema": "pdd.client-jit.v1", "command": "test", "ok": true, "mode": "offline", "workspace": "repo-…",
 "rows": [{"test_path": "test/runtime/increment.json", "story_path": "user_stories/increment.md", "state": "passed",
   "root_owner": "client", "steps": [{"step_id": "add", "status": "returned", "execution_kind": "local-jit"}]}],
 "summary": {"passed": 1, "failed": 0, "not_run": 0, "other": 0, "local_steps": 1, "ai_calls_saved": 1}}
```

Offline `test` runs each scenario on a local client root. A step with a validated artifact runs `local-jit`. A step without one records `hosted-interpreter` with `fallback_reason` and the row is `not_run`, because offline mode makes no hosted call. A row that cannot run has `reason`: `no-local-artifact` or `unsupported-scenario` (with `error: { code, message }` when expansion explicitly rejects an unsupported or invalid scenario reference or form). Scenarios may use the expanded `prompt-runtime.program-scenario.v1` form or the compact form with `entry_path`, `seeds`, `id`, `op`, named step inputs (`from`, `patch`, `set`), shared `initial_world.$seed` starting worlds with JSON Pointer `set` overrides, and numbered or named `checks`.

## Hosted Check with Client JIT

Hosted `test` is this flow. Another host that runs hosted Checks passes `(await createClientJitHost(options)).config` as the Runtime Client's `clientJit` config. `config.operations` drops artifacts whose semantic digest changed and validates stored artifacts again for new vectors before it returns rows. `scripts/prove-client-jit.mjs` proves the full flow, through `bridge.mjs test`, against a loopback server (`test/helpers/client-jit-server.mjs`).

## Package files

The npm package must depend on `@promptdriven/runtime-client` and list `runtime-jit/` in `package.json` `files` for installed `pdd` to find both the bridge and the Runtime Client out of the box.
