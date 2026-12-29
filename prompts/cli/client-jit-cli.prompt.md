# Client JIT CLI bridge

Connects the opt-in Client JIT commands (`pdd jit status`, `pdd jit compile`, `pdd jit invalidate`, and `pdd test --jit`) of the native Rust `pdd` binary to the Node.js 22+ Client JIT host (`runtime-jit/bridge.mjs`) while keeping every other `pdd` command pure Rust.

Regular `pdd` commands must never require Node.js, and an untrusted repository must never hijack execution by planting a fake `runtime-jit/bridge.mjs` file. Upfront flag checks, safe bridge lookup that skips the working directory, and redacted token-scoped environments keep local execution fast and safe.

**In short**
- Starts only when a person runs `pdd jit status|compile|invalidate` or `pdd test --jit`.
- Limits: requires Node.js 22+, searches at most 8 ancestor folders above the running binary (never `cwd`), and passes hosted tokens only during online `pdd test --jit`.
- When it says no: invalid arguments, missing Node 22+, missing bridge, or a bad origin exit `2`; a child ended by a signal exits `1`.

![Inputs, outputs and dependencies of cli/client-jit-cli](../../.pdd/cards/cli/client-jit-cli.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `jit_request_for_plan` | [CliInvocation](../../contracts/cli.md#cliinvocation) | `{ command, args: text[], json: bool, offline: bool }` | `invalid_jit_args` | `command-catalog.find_route` |
| `check_node` | `{ env }` | `{ status: "supported" \| "missing" \| "too_old", path?, version? }` | — | `process.spawn` |
| `locate_bridge` | `{ env, cwd, package_root?, current_exe? }` | `{ status: "found" \| "override_missing" \| "not_found", path? }` | — | `fs.stat` |
| `run_jit` | `{ request, cwd, env, package_root?, current_exe? }` | `{ exit_code: int }` | `node_required`, `bridge_not_found`, `invalid_origin` | `process.spawn`, `secret-redaction.redactSecrets` |
| `evaluate_compiler_receipt` | `{ provider: text, requested_model?: text, requested_effort?: text, strict?: bool, run_kind: "generated" \| "reused" \| "failed" \| "unsupported", observed_model?: text, observed_effort?: text, provenance?: object }` | `{ accepted: bool, outcome: text, provider: text, requested_model: text \| null, requested_effort: text \| null, observed_model: text, observed_effort: text, verified: bool, mismatch: bool, strict: bool, error_code?: text, provenance?: object }` | — | — |

## External ports

- `process.spawn`
- `fs.stat`

## Dependencies

- [Local command catalog](command-catalog.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [CliInvocation](../../contracts/cli.md#cliinvocation)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One Client JIT run with Ken

Ken runs `pdd test --jit` inside `~/work/shop`. The bridge validates his flags first, checks `PATH` for Node and finds `v22.16.0`, and resolves `<package_root>/runtime-jit/bridge.mjs` without looking inside `~/work/shop`. It computes his `repo-...` workspace ID, passes his validated `PDD_RUNTIME_URL` and token, writes a private temp file for any Short JSON scenarios, and spawns `node` without a shell. It streams redacted output back to Ken's terminal, deletes the temp scenario file, and returns exit `0`.

## Keeping Client JIT opt-in

**Only `pdd jit status|compile|invalidate` and `pdd test --jit` probe Node or start `runtime-jit/bridge.mjs`.** Plain `pdd test`, `pdd test --no-jit`, and every other `pdd` command stay pure Rust and never check whether `node` is installed.

For example: Ken runs `pdd test --no-jit` on a server without Node.js installed; this bridge is skipped completely and `pdd test` runs normally.

## Validating flags, finding Node and the bridge, and spawning

After flag validation, `pdd test --jit` (including `--offline`) refuses a selected indexed `fixture.lookup` case missing `call_index` before starting the host. Exit `4` with `invalid-simulation-binding`, the field path and repair advice in text or JSON. Unselected fixtures do not interfere.

### `jit_request_for_plan`

Validates parsed Client JIT arguments and builds `{ command, args, json, offline }`.

For `pdd jit compile`, it forwards `--operation`, `--force`, `--provider`, `--model`, `--effort`, and `--strict-compiler` verbatim to the Client JIT host. `--model` and `--effort` route to Client JIT when paired with a Client JIT flag (`--provider`, `--operation`, `--force`, or `--strict-compiler`), while bare `pdd jit compile [PROMPT] [--model M] [--effort E]` preserves Code-Space promotion routing.

**Every invalid flag combination exits `2` before any Node lookup happens.**

It says no with `invalid_jit_args` when:

- `pdd jit compile` receives an unsafe `--model` or `--effort` value (empty, >128/64 chars, leading `-`, whitespace/control chars, path-like or secret-like token) before any Node lookup → `invalid_jit_args` (`--model must be a safe compiler model identifier (no leading "-", whitespace, control characters, paths, or secrets).` or `--effort must be a safe compiler effort identifier (no leading "-", whitespace, or control characters).`)
- `pdd jit invalidate` does not name exactly one of `PROMPT` or `--all` → `invalid_jit_args` (`Name one PROMPT or pass --all: pdd jit invalidate [PROMPT] [--all] [--json].`)
- `pdd test --jit` is combined with `--no-jit` → `invalid_jit_args` (`Use either --jit or --no-jit, not both.`)
- `pdd test --jit` carries options besides Story operands, `--offline`, and `--json` → `invalid_jit_args` (`pdd test --jit accepts only STORY operands, --offline and --json.`)
- plain `pdd test` (without `--jit`) passes `--offline` → `invalid_jit_args` (`Use --offline only with pdd test --jit.`)

For example: Ken runs `pdd jit invalidate` with neither a prompt path nor `--all`; it exits `2` with `invalid_jit_args` without probing `node`.

### `check_node`

Walks absolute `PATH` directories without a shell, runs `node --version`, and returns `supported`, `missing`, or `too_old` with the found `path` and `version`.

**Only `vN.N.N` versions with major `22` or higher are accepted, and relative `PATH` entries are ignored.**

For example: `PATH` holds `/usr/bin/node` reporting `v20.18.0`; `check_node` returns `too_old` with `version: "v20.18.0"`.

### `locate_bridge`

Finds `runtime-jit/bridge.mjs` in strict top-to-bottom order without ever searching `cwd`.

**The current working directory is never searched so an untrusted repository can never hijack execution.**

| # | Location | Result when found or missing |
|---|---|---|
| 1 | `PDD_JIT_BRIDGE_PATH` (resolved against `cwd`) | `found` if regular file; else `override_missing` (exit `2`: `PDD_JIT_BRIDGE_PATH does not name a file.`) |
| 2 | `<package_root>/runtime-jit/bridge.mjs` | `found` |
| 3 | Up to 8 ancestor folders of `current_exe` for `runtime-jit/bridge.mjs` | `found` |
| 4 | Atomically materialized embedded bundle under `~/.pdd/runtime-client/runners/<sha256>/` | `found` (for standalone binaries) |
| 5 | None of the above | `not_found` (exit `2`: `Client JIT host not found. Install @promptdriven/pdd from npm or set PDD_JIT_BRIDGE_PATH.`) |

For example: an untrusted repo at `~/work/untrusted` contains its own `runtime-jit/bridge.mjs`, and `PDD_JIT_BRIDGE_PATH` is unset; `locate_bridge` ignores the repo copy and loads `<package_root>/runtime-jit/bridge.mjs`.

### `run_jit`

Runs Node and bridge preflight, prepares the scrubbed child environment, writes and cleans up any temporary compiled-scenarios file, runs `node <bridge.mjs> <command> --root <root> [args...]` with `shell: false` and inherited `stdin`, streams redacted output, and forwards the exit code.

**Hosted tokens and `PDD_RUNTIME_URL` enter the child environment only during online `pdd test --jit`, never on `--offline`, `status`, `compile`, or `invalidate`.**

The child environment receives `PDD_STATE_DIR`, `PDD_JIT_ROOT` (canonical Git root or `cwd`), `PDD_JIT_WORKSPACE` (`repo-<16-hex-sha256>` of root path, stripping Windows `\\?\`), and resolved `@promptdriven/runtime-client` hints. For online `pdd test --jit`, it adds the validated `PDD_RUNTIME_URL` and `PDD_RUNTIME_TOKEN` (`gh auth token`, `GH_TOKEN`, or `GITHUB_TOKEN`). Short JSON scenarios are written to a private temp `PDD_COMPILED_SCENARIOS_FILE` and deleted on return. `stdout` and `stderr` stream through `redactSecrets` (redacting `--json` value by value). A signal exit maps to `1`, and a spawn failure maps to `2`.

For example: Ken runs `pdd test --jit --offline` while `GH_TOKEN` is set; `run_jit` strips both `PDD_RUNTIME_URL` and `PDD_RUNTIME_TOKEN` before spawning `node`.

It says no when:

- `check_node` returns `missing` or `too_old` → `node_required` (stderr: `Client JIT requires Node.js 22+ (regular pdd commands do not need Node).`, exit `2`)
- `locate_bridge` returns `override_missing` or `not_found` → `bridge_not_found` (exit `2`)
- `PDD_RUNTIME_URL` fails origin validation on online `pdd test --jit` → `invalid_origin` (exit `2`)

### `evaluate_compiler_receipt`

Normalizes and verifies compiler model and reasoning-effort provenance for every Client JIT compile attempt while keeping the blind compiler boundary intact.

**Every compile attempt records requested and independently observed model and effort separately, uses `"unknown"` for unobservable values, distinguishes `generated`, `reused`, `failed`, and `unsupported` runs, and never exposes prompt contents, approved vectors, credentials, account or session identifiers, local paths, or raw transcripts.**

- `requested_model` and `requested_effort` are `null` when omitted (preserving inherited provider defaults).
- Blank, missing, or malformed `observed_model` / `observed_effort` normalize to `"unknown"`.
- On `run_kind: "unsupported"`, returns `accepted: false`, `outcome: "unsupported"`, `verified: false`, `mismatch: false`, `error_code: "unsupported_compiler_setting"`.
- On `run_kind: "failed"`, returns `accepted: false`, `outcome: "failed"`, `verified: false`, `mismatch: false`, `error_code: "compiler_failed"`.
- On `run_kind: "generated"` or `"reused"`:
  - Preserves the artifact's `provenance` (`{ provider, requested_model, requested_effort, observed_model, observed_effort }`) separately from the current caller's `requested_model` and `requested_effort`.
  - For `"reused"`, compares the caller's requested `provider` (when explicit and not `"auto"`), `requested_model`, and `requested_effort` against the reused artifact's provenance (`observed_model`, `observed_effort`, `provider`).
  - Sets `mismatch: true` whenever a requested value has a known (`!= "unknown"`) observed counterpart that disagrees (case-insensitive for effort; exact for model and provider).
  - Sets `verified: true` only when `mismatch` is `false` AND every explicitly requested setting has a known (`!= "unknown"`) matching observation (or, when neither `requested_model` nor `requested_effort` was requested, `observed_model` is not `"unknown"`).
  - In ordinary mode (`strict: false`), `accepted` is `true` even when unverified or mismatched (honestly surfacing `verified`, `mismatch`, and `observed_*`).
  - In opt-in strict mode (`strict: true`), `accepted` is `verified`; if `mismatch` is `true`, sets `error_code: "compiler_mismatch"`; otherwise if `verified` is `false`, sets `error_code: "compiler_unverified"`. Exact model IDs (not aliases) are required to satisfy `--strict-compiler`.
