# PDD to Runtime seam

Finds or updates the managed `@promptdriven/runtime-client` package, prepares the local runner bundle, and runs hosted Prompt Interpreter commands (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, `pdd jobs`, and `pdd mcp`) with PDD's local checks attached.

Hosted commands send repository prompts and scenarios over the network with the caller's GitHub token. Without one checked bridge, a bad override, plain HTTP address, or broken sign-in could expose credentials, run a stale client build, or hide why a run stopped.

**In short**
- Starts when a person runs a hosted command (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, `pdd jobs`, or `pdd mcp`), or refreshes `@promptdriven/runtime-client`.
- Limits: HTTPS only outside loopback (`127.0.0.1`, `localhost`, `[::1]`), exit codes `0` to `5`, and read-only home fallback outside the repository.
- When it says no: it stops before starting Node or touching the network, or returns the exact exit code (`2` for bad flags, `5` when `gh` sign-in or the service is unavailable).

![Inputs, outputs and dependencies of cli/runtime-seam](../../.pdd/cards/cli/runtime-seam.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_runtime_client` | `{ env, package_root?, current_exe?, offline: bool }` | [RuntimeBinding](../../contracts/cli.md#runtimebinding) | `runtime_client_missing`, `invalid_override` | `fs.stat`, `npm.install` |
| `plan_background_refresh` | `{ installed: text, now: int, marker?: text, disabled?: bool, header?: text, versions?: text[], writable?: bool }` | `{ probe: bool, marker: text or null, target: text or null, wait: bool, stderr: text }` | — | — |
| `resolve_runtime_runner` | `{ env, package_root?, current_exe? }` | `{ runner_path: text, materialized: bool }` | `runner_missing` | `fs.stat`, `fs.write` |
| `run_runtime_command` | `{ command: "test" \| "run" \| "lint" \| "jobs" \| "mcp", args: text[], cwd, env }` | `{ exit_code: int }` | `invalid_flags`, `auth_missing`, `runtime_unavailable` | `process.spawn`, `command-catalog.command_names`, `secret-redaction.redactSecrets`, `test-selection.selectTests`, `test-ergonomics.preflight_authored_suites`, `story-test-plan.plan`, `story-test-plan.summarize`, `scenario-only-check.validate_scenario_only_invocation`, `scenario-only-check.reconcile_split_story_outcome`, `agent-timing-sync.sync_agent_turns` |
| `plan_headless_call` | `{ target: text, operation: text, input_json?: text, input_file?: text, stdin?: bool, prompt?: text, fresh?: bool, new_session?: bool, max_calls?: int, json?: bool, quiet?: bool }` | `{ ok: bool, input_source?: text, prompt?: text, fresh?: bool, new_session?: bool, json?: bool, quiet?: bool, error_code?: text, exit_code: int }` | — | — |
| `validate_max_calls_budget` | `{ mode: "try" \| "check" \| "lint", max_calls?: int, auto_rollover?: bool, serve?: bool }` | `{ ok: bool, ceiling: int, max_calls?: int, forward_auto_rollover: bool, error_code?: text, exit_code: int }` | — | — |
| `classify_plain_ui_serve` | `{ has_app_map: bool, has_http_routes: bool, has_surfaces: bool, has_ui_render: bool, has_ui_controls: bool, has_host_mode?: bool, has_explicit_surfaces?: bool }` | `{ mode: "plain_ui" \| "delegate" }` | — | — |
| `plan_managed_serve` | `{ serve?: bool, host_mode?: text, surfaces_csv?: text, client_version?: text, supports_mcp_app_preview?: bool, supports_interactive_mcp_app?: bool, supports_embed_host_mode?: bool, trust_proxy?: bool, allow_origins?: bool, serve_token?: bool, incompatible_flag?: text, trusted_host_config?: object }` | `{ ok: bool, delegate_plain_ui: bool, host_mode?: text, surfaces?: text[], mcp_app_pins?: object, surface_profile?: object, admitted_surfaces?: text[], admitted_records?: object[], error_code?: text, exit_code: int }` | — | — |
| `plan_arch_graph_attachment` | `{ command: "check" \| "try" \| "lint" \| "jobs" \| "mcp", flags?: text[], has_git_root?: bool }` | `{ attach: bool, path?: text }` | — | — |
| `parse_product_world_writers` | `{ world_text: text }` | `{ writers: { key: text, writer: text, line: int }[] }` | — | — |
| `resolve_authored_line_count` | `{ path: text, root: text, forwarded_counts?: object, pre_overlay_counts?: object }` | `{ count: int or null }` | — | — |
| `runtime_origin` | `{ env }` | `{ valid: bool, origin: text }` | `invalid_origin` | — |
| `plan_runtime_state_dir` | `{ explicit_state_dir?: text, home?: text, tmpdir?: text, uid?: text, explicit_state?: "writable" \| "unwritable" \| "symlink" \| "not_dir" \| "inside_repo", default_state?: "writable" \| "unwritable" \| "symlink" \| "not_dir", fallback_state?: "writable" \| "unwritable" \| "symlink" \| "not_dir" \| "inside_repo" \| "absent", needs_write: bool, quiet?: bool }` | `{ ok: bool, state_dir?: text, used_fallback: bool, warning?: text, error_code?: text, exit_code: int, hint?: text }` | — | — |

## Shared state

- `runtime_bindings` — `r/w` — [RuntimeBinding](../../contracts/cli.md#runtimebinding)

## External ports

- `fs.stat`
- `fs.write`
- `npm.install`
- `process.spawn`

## Dependencies

- [Verification records](verification-records.prompt.md)
- [Local command catalog](command-catalog.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [Test selection by PDD file names and affected dependency graph](test-selection.prompt.md)
- [Test ergonomics decision core](test-ergonomics.prompt.md)
- [Story test plan](story-test-plan.prompt.md)
- [Scenario-only split Story checks](scenario-only-check.prompt.md)
- [Runtime upload scope](runtime-upload-scope.prompt.md)
- [Local proof decisions](live-local.prompt.md)
- [Agent time upload](agent-timing-sync.prompt.md)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)
- [RealCodeHandoff](../../contracts/cli.md#realcodehandoff)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One hosted check from start to finish

At 09:15 Maya runs `pdd test` in `~/work/ledger`. The bridge checks `PDD_RUNTIME_URL`, sees it is unset, and uses `https://runtime.promptdriven.ai`. It compares the managed client `2.4.0` against the bundled `2.6.0` and picks `2.6.0`. Next it finds the packaged runner beside `PDD_PACKAGE_ROOT` without searching Maya's working folder. It binds secret redaction, Story test selection, and Short JSON compilation, then forwards the run to Node with Maya's `gh` token. Every check passes, and the bridge returns exit code `0`. **No hosted command leaves the machine before its address, flags, and client package pass these checks.**

## Finding the client and runner

### `resolve_runtime_client`

Finds or installs the highest valid `@promptdriven/runtime-client` folder and returns its directory, SemVer version, and source (`override`, `managed`, `bundled`, or `installed`).

**Check these three sources from top to bottom, and stop at the first match.**

| # | Source | Answer |
|---|---|---|
| 1 | `PDD_RUNTIME_CLIENT_PATH` is set and has a valid `package.json` and entry module | `override` (missing or broken package → `invalid_override`) |
| 2 | Managed `~/.pdd/runtime-client/current/node_modules/@promptdriven/runtime-client` and bundled package copy | Pick the higher valid SemVer; prefer `bundled` on a tie |
| 3 | Neither exists, Node and npm are available, and `offline` is `false` | Stage in a lockfile-guarded folder, verify it, swap atomically into `current`, return `installed` |
| 4 | None of the above | `runtime_client_missing` |

The npm package depends on `@promptdriven/runtime-client@^2.6.0`. The repository lockfile resolves that dependency to `2.6.0`.

If Maya's managed and bundled clients are both `2.6.0`, the bridge chooses `bundled`.

Explicit `pdd update` installs the exact managed release selected by the same rules as its dry-run preview. A compatible version hint takes precedence over the highest compatible stable release. A staged package for a different version reports `Downloaded client differs from the requested release.` and leaves the current managed client intact. The refresh stays fail-open when offline.

### `plan_background_refresh`

**A hosted command using a cached client can check npm once every `24` hours without waiting for an update.**

```mermaid
flowchart TD
  A["Cached client"] --> B{"Refresh enabled?"}
  B -- No --> C["Keep client"]
  B -- Yes --> D{"Check due?"}
  D -- Yes --> E["Claim check and probe in background"]
  D -- No --> F["Consider server hint alone"]
  E --> G{"Newer compatible release?"}
  F --> G
  G -- Yes --> H["Stage for later commands"]
  G -- No --> C
```

Offline commands and explicit client paths skip the daily check. Setting `PDD_RUNTIME_CLIENT_NO_BG_REFRESH` or `PDD_RUNTIME_CLIENT_NO_INSTALL` to `1` or `true` in any case (`disabled: true`) stops both background triggers and leaves the marker alone. By default refresh is enabled.

The single `last-npm-check` file under `PDD_RUNTIME_CLIENT_HOME` (default `~/.pdd/runtime-client/`) holds Unix seconds as decimal text. A missing, corrupt or future timestamp is due. At age `86399` seconds skip the probe. At `86400` seconds or later it is due. Only one concurrent caller can atomically record `now` and request the detached npm check (`probe: true`). Count failed attempts too. If the marker cannot be read or saved (`writable: false`), skip the probe. Otherwise assume writable. A skipped probe returns `probe: false` and the original marker or `null` if absent.

A hosted reply can independently request a detached refresh through `x-pdd-latest-runtime-client` or `latest_runtime_client` (`header`), even with a fresh marker. Consider published `versions` only for a requested probe. Missing results mean npm was unavailable. The `target` is the highest eligible version from either trigger, or `null`. Accept only stable SemVer releases in `>=2.2.0 <3.0.0` strictly newer than `installed`. Ignore invalid versions and prereleases. Verify the staged release against the active client under the managed install lock before swapping it into `current`. Never downgrade.

On Linux, macOS and Windows the detached process has no terminal streams and is reaped without leaving a zombie process while long-lived commands stay open. Startup and exit never wait for background work (`wait: false`). Missing npm, offline or timed out requests, launch failures and file errors add no warnings (`stderr` is `""`) and leave the command result unchanged.

### `resolve_runtime_runner`

Finds the runner bundle for hosted commands and returns `{ runner_path, materialized }`.

**The runner never loads files from the caller's working directory.**

It checks three places in order:

1. `PDD_RUNTIME_RUNNER_PATH` when set. If that file is missing, it says no → `runner_missing`.
2. Next to `PDD_PACKAGE_ROOT` and parent folders of the running `pdd` executable.
3. The embedded runner bundle saved atomically under `~/.pdd/runtime-client/runners/<sha256>/`, or under a private temporary folder outside the repository when `HOME` is read-only.

Every file materialized with the embedded runner, including `door-v2-js.mjs`, `door-v2-py.py`, `execute-real.mjs`, `hosted-context.mjs`, `headless-call.mjs`, `plain-ui-serve.mjs`, `managed-serve.mjs`, and `runtime-scope.mjs`, is a managed runner asset recognized by `pdd uninstall`.

For example: Dev sets `PDD_RUNTIME_RUNNER_PATH=/tmp/missing-runner.mjs`. The bridge stops right away with `runner_missing` instead of falling back to the embedded copy.

## Checking the service address

### `runtime_origin`

Reads `PDD_RUNTIME_URL` (defaulting to `https://runtime.promptdriven.ai`) and checks that the address is safe to contact.

**Non-loopback addresses always use `https:` and carry no credentials, query, fragment, or path.**

Only `127.0.0.1`, `localhost`, and `[::1]` may use plain `http:`. Any other plain HTTP address, embedded username or password, query string, fragment, or non-root path says no → `invalid_origin`.

For example: `http://127.0.0.1:8787` returns `valid: true`, while `http://staging.example.com` or `https://user:pass@runtime.promptdriven.ai` says no with `invalid_origin`.

## Running a hosted command

### `run_runtime_command`

Delegates one hosted command (`test`, `run`, `lint`, `jobs`, or `mcp`) through the resolved runner with PDD's local host ports attached.

**Flags are checked before starting Node or touching the network, and an unflagged split-Story run never silently rewrites missing sibling coverage to exit `0`.**

With `pdd test --affected --base REF`, the hosted check uses the same Git merge-base anchor as the offline preview. The runner passes that commit to the runtime client's affected planner. The planner keeps its historical baseline report and conservative full-coverage fallback. For example, a comparison with `origin/release` uses the shared ancestor even if new commits have advanced that branch.

The bridge attaches PDD's shared secret redactor, the shared Story test plan (measuring and forwarding root-relative POSIX authored Story line counts in `authored_line_counts` before installing the compiled scenario overlay so `@promptdriven/runtime-client` evaluates Story size advice via `authoredLineCount(path, root)` and `authoredLineCounts` from both repository root and nested subdirectories instead of counting expanded compiled v1 text, binding `localLintSourcePort` from `runtimeMod.sourceFilePort` when exported so offline local lint runs cleanly through the runner, and keeping unselected sibling tests out of upload archives), `--affected --files`, bounded fail-open stale-reservation auto-reconciliation, `--fresh`, `--reconcile`, `--reconcile-stale`, `--serve [PORT]`, uncited-clause reporting after check batches, and stable launcher paths for `.pdd/try/bin/<program>` shims. For hosted Try launches, the bridge also forwards the Code-Space JIT shell-session observation context (`jit_shell`: enabled status, host `pdd` executable, repository root, interactivity, `--model`/`--effort` pins, pre-session effective revisions, and a private CLI-door session marker) so `runtime-runner.mjs` wires a private `0600` session context file (or `PDD_JIT_SHELL_DISABLED=1` when opted out) into spawned shell environments and marks CLI door/shell launches so parent exit never double-counts, while `try-doors.mjs::runShim` verifies each `exitCode === 0` confirmed non-replayed command receipt and reports its deterministic settled call/action identity synchronously to the host `pdd` executable (failing open without disrupting command execution or mutating live session state). When PDD's unified Code-Space JIT tracker authorizes local units for a mixed Check or Try, the bridge attaches a validated [RealCodeHandoff](../../contracts/cli.md#realcodehandoff) (`real_code`) and `host_executable` to the local runner payload, and `runtime-runner.mjs` forwards `input.realCode` together with PDD's shared Host bound as `ports.executeReal` (supporting Door `setup` frames, `sql.local_query`, and nested prompt calls) to `runCheck` and `runTry` (failing closed by omitting both `realCode` and `executeReal` if absent, empty, malformed, or carrying `unverified` units on Check). It never rewrites MCP JSON-RPC `stdout` or user program `stdout`.

For a selected scenario with a missing indexed `fixture.lookup` call number, preserve the compiler’s `invalid-simulation-binding` refusal, field path and repair advice in ordinary checks, `--step`, `--files`, local-proof runs and `--lf` when the scope contains just one Story. Exit `4` before upload. A malformed unselected fixture must not block a valid selection.

When root `pdd.json` configures `"runtime"` (`runtime.root`, `runtime.upload_allowlist`, and/or `runtime.include`), every hosted command (`pdd test`, `pdd test --files`, `pdd test --affected --files`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`, `pdd mcp`, and the hosted half of `pdd test --target both`) enforces upload scoping fail-closed across bridge preflight, source discovery and capture, and HTTP upload egress, and surfaces `runtime.include` through a read-only virtual `pdd-source.json` overlay without writing to the repository. Legacy root `pdd-source.json` remains readable for backward compatibility with a single soft deprecation warning on `stderr` (ignored with a deprecation warning when `pdd.json` defines `runtime.include`). Any symlinked `pdd.json` or `pdd-source.json`, malformed `"runtime"` or `pdd-source.json` config, symlinked source file or ancestor directory, or path outside the allowlist (intersected with `pdd-workspace.json` when present) stops the hosted command with exit `4` before any bytes leave the machine. Standard repositories without `pdd.json` or `pdd-source.json` run with zero config warnings, and any leftover `pdd-bindings.json` at the repository root is ignored instead of blocking hosted or local commands. Local offline repo-root commands (`pdd lint`, `pdd lint --diff`, `pdd lint --ai`, `pdd prove`, `pdd status`, `pdd owner`, and `pdd test --target code`) remain unscoped at the repository root.

Bare `pdd test` skips fixture subprojects. Explicit paths can still select them. Redact secrets from human output even when collecting a Story summary.

The local controller owns [local proof decisions](live-local.prompt.md) on test and direct-run routes. The hosted interpreter supplies simulation or session work only. Hosted input cannot run a local binary by providing a command or target. Any authorized local step uses the controller's approved selection and disposable sandbox. Keep local manifests, host paths, approval answers, `test-api` secrets, signed keychain helper operations, server-signed passkey verifications, `--real` target approvals, and capability probes strictly local and out of uploads. On Unix, keep check requests separate from standard input so repo approval, `pdd connect`, and the optional manifest write confirmation can use the terminal. Keep the existing Windows hosted transport.

Every `pdd test --json` report omits `requested_model` at the top level and in every entry of `rows`. This covers named and legacy criteria, including `--read`, `--retry` and `--request`. A saved check read with `--request` also omits the field from the row sent to the human renderer. Include the value for internal telemetry only when `PDD_INTERNAL_TELEMETRY` is exactly `1`.

The runtime client's `openUrl` port accepts `{ direct: true }` to open the validated billing URL unchanged. The runtime client sees the invoking CLI’s terminal status on both output streams, even when the bridge pipes or reformats the report. A billing open requires both streams to be terminals and the caller’s environment to be available. Skip it with `--json` or `--no-open`, or when `CI`, `CODEX_THREAD_ID`, `CLAUDECODE`, `ANTIGRAVITY_AGENT`, `GEMINI_CLI_SESSION*`, `PDD_NO_OPEN`, or `PDD_NONINTERACTIVE` is truthy (nonempty after trimming and not `0`, `false`, `no`, or `off`, case-insensitively). The port returns `false` without starting a browser when any of these checks disallows the open. `pdd test` keeps `--no-open` in the local browser port options.

For Try launches in a non-interactive environment (`CI`, `CODEX_THREAD_ID`, `CLAUDECODE`, `ANTIGRAVITY_AGENT`, `GEMINI_CLI_SESSION*`, `PDD_NO_OPEN`, or `PDD_NONINTERACTIVE` truthy) without explicit `--interactive`, `--wait`, or `--shell`: the bridge disables interactive-door stdio inheritance and auto-forwards `--no-wait` on compatible Try invocations (omitting `--no-wait` for `--stop`, `--save-last`, local-proof runs, `--agent`, and direct `.prompt.md` CLI targets), and the runner sets `ports.interactive = false` and disables implicit `ports.agentBridge` (when `--agent` is omitted) while leaving `ports.skipSavedWatch` unset so the single non-blocking saved-case collection pass still runs. Passing `--no-open` alone (such as on Linux hosts without a display) does not trigger non-interactive mode. Explicit `--interactive`, `--wait`, or `--shell` opts back into interactive mode and forwards `--interactive`/`--wait` to `@promptdriven/runtime-client`.

The hosted request includes the selected scenarios as in-memory `prompt-runtime.program-scenario.v1` documents. The bridge uses the planner’s mapping to report criterion names in terminal and JSON results. It retains incomplete Story results when a file is selected on its own.

For `pdd test --target both`, the bridge asks the runner for measured checks (`report_measured_checks`). The `--json` rows do not carry what each check measured, so the runner writes one internal `stderr` line, `pdd: internal measured checks <JSON>`, with one row per scenario: `test` and `all_checks`. Each check keeps `step_id`, `criterion_id` (mapped back to its name, or to the authored ID such as `AC1`), `target`, `path`, `json_path`, `op`, `expected`, `actual` and `passed`, and nothing else. A check the interpreter reported without a measurement has no `actual` key, which is different from `actual: null`. BigInt values are written as exact digits. The bridge takes that line off `stderr` and hands the raw text to the comparator.

When `try_save_case` saves a check for an established Story, it writes grouped Short JSON using the criterion name the author selected. Read the current Story for each save, including promises with no check yet and edits made since MCP started. Ask for a name when it is missing or ambiguous. A draft can propose a new Story criterion with its checks for review. Saving a test does not silently choose a criterion, introduce copied criteria or hashes, or change an approved Story.

- `pdd test --files` scopes `story-test-plan.plan` to the selected tests whenever it runs without client-side narrowing (`--affected`, `--journeys`, or multi-Story `--lf`) or other mode flags (`--lint`, `--local`, `--remote`, `--scenario-only`, `--lf`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--explain-bindings`, `--live-local`), letting the planner include same-Story siblings and all required prompt, contract, and seed dependencies without opening, compiling, or preflighting unrelated scenario JSONs or prompt closures (while project discovery still indexes visible Story files, bare `pdd test --files` and client-narrowed runs keep full-repository planning, and conflicting flag mixes delegate without firing `--files` binding refusals). It also keeps `stderr` free of binding-resolution trace dumps (`Bindings: ...` and `considered: ...` lines) and verbose local-read/coverage trace lines (`Local read (...):`, `Runtime coverage:`, `Interpreter coverage:`, `Module binding coverage unavailable:`) unless `--verbose` is passed. `pdd test --explain-bindings` (without `--json`) collapses `(wrong-name)` candidates from `considered:` lists by default and prints a short omitted count pointing to `--verbose`; passing `--verbose` prints the full uncollapsed candidate list (stripping local-only `--verbose`/`--details` before forwarding `--explain-bindings` or `--files` to the runtime client).
- A check `--fresh` goes to the runtime client as `--cache-clear`, which clears `.pdd/cache/test/` and asks for `fresh: true`.
- Repeatable `--step STEP_ID` requires exactly one scenario or Story target (`words.len() == 1`), compiles only the selected scenario into the in-memory overlay (skipping whole-Story coverage refusals so unselected steps' criteria do not block diagnostic iteration), and forwards every requested non-blank step ID in order to `@promptdriven/runtime-client` as `--step` (array of strings) while preserving call limits (`--max-calls`, `--max-total-calls`) and disabling local pass-cache reads and writes (`cache: false`). It stays strictly diagnostic (never rewriting a subset result into a whole-Story pass, with no pass-cache reads or writes and no `.pdd/records/` writes), while unflagged split-file runs preserve exit `5` rather than overriding partial Stories to exit `0`.
- Boolean `--scenario-only` (taking no value) is validated by `scenario-only-check.validate_scenario_only_invocation` before starting Node or touching the network, and forwarded on `pdd test` and `pdd lint --remote` for explicit scenario or Story target(s) (never directories) with compatible flags (rejecting offline `pdd lint` without `--remote`, value-attached forms, empty targets, directory targets, and incompatible flags including `--read` with exit `2`). `--read` and `--scenario-only` are mutually exclusive on the CLI because `pdd test --read BATCH` reconstructs `scenario_only`, `omitted_criteria`, and saved check counts directly from the saved batch receipt (`readback: true`). On completion and on `--read` saved Check readbacks, `scenario-only-check.reconcile_split_story_outcome` enforces the runtime client's strict unflagged default across both `pdd test` and `pdd lint --remote` (preserving exit `5` with omitted criteria and guidance whenever an unflagged single companion omits criteria or sibling files), exits `0` for passing `--scenario-only` checks while reporting `partial_story: true` when criteria or sibling files are omitted, `scenario_only: true`, and omitted sibling criteria in Story order across human output, JSON, and saved readbacks, still fails on any in-scope check failure or refusal, and excludes `--scenario-only` and `partial_story` runs from `.pdd/cache/test/` and `.pdd/records/`.
- `--single-request` forwards `"--single-request": true` to `@promptdriven/runtime-client` without altering `--no-restart-replacement` or normal proven-zero-work capacity recovery, and refuses non-new-check options (`--lint`, `--local`, `--files`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--explain-bindings`) with exit `2` before starting Node. Before calling `runCheck`, the runner verifies `mod?.runCheck?.supportsSingleRequest === true`; if the loaded `@promptdriven/runtime-client` lacks that capability, it fails closed with exit `5` and a clear diagnostic on `stderr` pointing to `pdd update`, without calling `runCheck` or silently dropping the flag.
- `--lf` with `--fresh` or `--cache-clear` exits `2` before Node starts, because clearing the cache would drop `--lf` without a word.
- `--retry-unresolved` exits `2` before Node starts, because the runtime client would run every Story again.
- Try commands (`pdd <PROMPT.md|STORY|.>`, `--serve`, `--cli`, `--page`, `--call`) accept explicit `--max-calls` from `1` through `10000` (forwarded unchanged to `@promptdriven/runtime-client`, where the server enforces its configured ceiling while keeping the `400` initial allowance and `1000` default owner ceiling unchanged). Check (`pdd test`) and `pdd lint --remote` keep `--max-calls` within `1` through `1000`. `--auto-rollover` is forwarded on `--serve` sessions for owner-only same-session rollover after exhaustion.
- `--serve PORT` accepts `0` to `65535` and forwards the port as text, so `"0"` asks for a free port. A bare `--serve` forwards `true`, and the runtime client then uses `8080`. `--host-mode <mcp-app|web|embed>` and `--surfaces <CSV>` require `--serve` (exiting `2` otherwise before starting Node, rejecting invalid modes or invalid/blank CSV surface identifiers with exit `2`, and rejecting incompatible non-serve flags such as `--call`, `--stop`, `--no-wait`, `--cli`, `--shell`, `--save-last`, `--page`, `--tab`, `--direct`, `--product`, `--sandbox`, `--real`, `--command-manifest`, or `--trust-proxy`/`--allow-origins`/`--serve-token` under `mcp-app` with exit `2`). Before launching Node for `--host-mode` or `--surfaces`, the Rust bridge verifies that the resolved runner bundle supports managed preview (`managed-serve.mjs` and its managed-serve runner marker) and fails closed with exit `5` if a stale on-disk runner lacks it. Whenever `--host-mode` or `--surfaces` is present, the runner immediately bypasses plain-prose UI serving (`mode: "delegate"`), loads any trusted host configuration (`PDD_TRUSTED_HOST_CONFIG` inline JSON or `PDD_TRUSTED_HOST_CONFIG_FILE` absolute non-symlink regular file opened via single-FD `O_NOFOLLOW | O_NONBLOCK` with `fstat`, size cap, and parent symlink checks, rejecting blank env vars, relative paths, or setting both as exit `2`), verifies the loaded `@promptdriven/runtime-client` version (`>= 2.6.0`) and capability markers (`mod.runTry.supportsMcpAppPreview === true` and `mod.runTry.supportsInteractiveMcpApp === true` for `mcp-app`, and `mod.runTry.supportsEmbedHostMode === true` for `embed`, failing closed with exit `5` when absent without stripping `--host-mode`), and fails closed with zero fallback to plain-UI or ordinary web on missing pin, unsupported version, omitted capability, mismatched audience, pin-vs-view conflict, excluded surface, or ambiguous selection. When `--surfaces` is active on `web`/`embed`/surfaces-only runs, the runner enforces full trusted admission records `(endpoint, surface_id, audience, host_mode, enabled)` with a 16 MiB body cap across intercepted upstream responses: non-2xx/empty/partial `/api/surfaces/discovery` omitting any requested surface fails closed; `/v1/try/<id>/model` strips unrelated `http` routes and sets `app_map: false`; `worlds/mutate` and `revoke` allow only admitted endpoints and `partition_key === "widgets:<admitted>"` with matching `widget:<admitted>/` keys (rejecting un-admitted mutations or principal-wide revocation with `403`/`404`); and returned `view_ir` recursively strips excluded surface names from `screens` lists. When managed serve fails with `EADDRINUSE`, the retry hint preserves `--host-mode` and `--surfaces`. When neither `--host-mode` nor `--surfaces` is set and the target is a plain-prose UI Story or `.prompt.md` with no named HTTP routes, no surface registry, and no Screen app map, the runner serves the UI locally on `http://127.0.0.1:<port>` using the open Try session's `render` and `handle_event` operations so Playwright and `pdd test --screen` can drive live DOM transitions without a bespoke HTTP bridge. The local UI server binds only to `127.0.0.1`, enforces `Host` and `Origin` checks (honoring `--allow-origins`, `--trust-proxy`, `--serve-token`, and `--serve-header`), serves the rendered HTML at `GET /`, serves the interactive event bridge at `GET /__pdd/ui/bridge.js`, handles interactive clicks, form submissions, links, and keys via serialized `POST /__pdd/ui/event`, exposes read-only `GET /__pdd/ui/state` and `POST /__pdd/ui/reset`, and keeps private hosted session URLs out of stdout, stderr, and HTTP responses.
- `pdd <STORY|PROMPT.md> --call <operation>` reuses (or opens with `--new`) the target's session without opening a browser or printing private hosted session URLs, resolves the operation (using `--prompt REL_PATH` when multiple prompts in a Story share an operation name), calls `runDoorCall` with the parsed JSON input (default `{}`) and optional `fresh: true` (`--fresh`), and prints the result. In `--json` mode, stdout receives one JSON object (`{"ok": true, "result": ...}` on exit `0` or `{"ok": false, "error": ...}` on non-zero exit), and both stdout and stderr stay free of private session URLs and tokens. Program refusals exit `1`, invalid input/flags exit `2`, unknown outcomes exit `3`, preflight or target refusals exit `4`, and auth or runtime unavailability exits `5`.
- The bridge leaves out `--no-open` only when the runtime client runs the prompt as a direct program: the first word is a `.prompt.md` file, and program arguments, `--show-data`, `-q`, or `--quiet` follow. The runtime client refuses `--no-open` there. A `--data FILE` run with no program arguments keeps the person's `--no-open`, because the runtime client may open it as a browser session. For example: `pdd --data world.json prompts/app.prompt.md --no-open` keeps `--no-open`, while `pdd --no-open prompts/calc.prompt.md add 1 2` leaves it out.

Before spawning the runtime bridge (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd --call`, `pdd lint --remote`, `pdd jobs`, `pdd mcp`, or saved-evidence reads), the bridge resolves the state directory through `plan_runtime_state_dir` and sets `PDD_STATE_DIR` in the child environment so `@promptdriven/runtime-client` never attempts a raw `mkdir` under a read-only `$HOME`. When `PDD_STATE_DIR` is explicitly set and writable, it is used unchanged with no warning. When `~/.pdd/runtime` is read-only in a sandbox (`EACCES`, `EPERM`, `EROFS`, `ENOENT`, or `ENOTDIR`), the bridge falls back to a private `0700` non-symlink `<tmpdir>/pdd-runtime-<uid>` folder outside the repository and prints a one-line `PDD_STATE_DIR` note to `stderr` (when writing and not quiet). When an explicit `PDD_STATE_DIR` is unwritable, or when both `~/.pdd/runtime` and `$TMPDIR` are unwritable during a write operation, it fails closed with exit `2` and actionable `PDD_STATE_DIR` recovery guidance instead of a raw `EACCES` or `ENOENT` error. Embedded runner materialization and local `runtime-jit` helpers (`runtime-runner.mjs`, `cache.mjs`, `headless-call.mjs`) honor the same `TMPDIR` fallback on read-only `HOME`.

When `pdd <PROMPT.md|STORY|.>` opens a hosted session in the browser, it uses `open` on macOS, `cmd /c start` on Windows and `xdg-open` elsewhere. By default it opens the hosted session link itself. It opens the website handoff link instead only when `PDD_WEB_ORIGIN` is set to `https://promptdriven.ai`, one of its sub-domains, or a loopback address; any other value is ignored and the session link opens directly. Only the default HTTPS port counts. The handoff link carries the session token, the GitHub `owner/name` and only the story name, never a local path. When the owner ends the session from the website, it prints `This session was closed from the website.` and exits `0`; otherwise its exit code is unchanged. Each job submit carries the repository and the story title. The story file is `user_stories/<name>.md` for `tests/<name>.json`, `tests/runtime/<name>.json` and their `.recorded.json` forms, or the seed itself when it is already `user_stories/<scope>/<name>.md`. The title is sent only when that file is inside the repository and is one of the files the job uploads.

For hosted `pdd test` and `pdd <PROMPT.md|STORY|.>` (including `--call`), the bridge resolves privacy-respecting repository metadata in Rust and passes it to the runner for `X-PDD-Repo-Slug` and `X-PDD-Project-Id`. It normalizes HTTPS, HTTP, SSH, Git, `git+ssh`, `git+https`, and SCP-style `origin` remote URLs to `owner/repo` (or multi-segment subgroup paths on non-GitHub hosts, while keeping GitHub to two segments), stripping credentials, userinfo, ports, query strings, fragments, and a trailing `.git`. It strictly omits `X-PDD-Repo-Slug` when the remote is absent, local-only, `file://`, a filesystem path, or malformed, and never sends raw local paths or home directories. It computes `X-PDD-Project-Id` as a deterministic opaque `sha256:<hex>` digest of the normalized remote identity (or the canonical Git common directory / working directory when no safe remote exists, so linked worktrees share one opaque ID without transmitting paths). Passing `--no-repo-metadata`, setting `PDD_NO_REPO_METADATA` to `1`, `true`, `yes`, or `on` (any case), or setting `PDD_TELEMETRY` to `0`, `false`, `off`, or `no` (any case) opts out and suppresses both `X-PDD-Repo-Slug` and `X-PDD-Project-Id` (including the JS fallback and browser handoff `repo` fragment).

When a hosted `pdd test` starts, the bridge starts the agent time upload, which reads its logs while the test runs. It gives the runner a marker file name in `PDD_HOSTED_CHECK_MARKER`. The runner creates that file only when the Prompt Interpreter accepts a check submit. After the test, the upload sends only when the marker exists and waits at most `1.5` seconds. It never changes the exit code and never prints anything.

After an ordinary hosted `pdd test` batch passes (including a full passing default local-proof `pdd test`), save eligible verification records with scope `prompt` for prompts with complete passing Story coverage. Reused passing results count when their inputs match. `--scenario-only`, partial split-Story results, `--step`, `--lf`, `--request`, read-only routes, and plans leave records alone.

When `plan_arch_graph_attachment` returns `attach: true` for a hosted `check` or `try` run, the bridge derives a `pdd.arch-graph.v1` snapshot from repository files (respecting any configured `pdd.json` runtime upload policy and `pdd-workspace.json`), prepares it for the runtime client's wire schema (omitting the multi-contract `contracts` array on boundaries, stripping `#` anchors from `contract`, dropping boundaries without a valid `contract`, dropping parts missing `folder` or nonblank `what`, and keeping only safe repo-relative node IDs and edges), checks that strings pass secret redaction and the serialized JSON fits within `2097152` bytes, ensures `.pdd/.gitignore` exists using local-only ignore rules without modifying custom rules or dirtying `git status`, writes `.pdd/arch-graph.json` atomically without following symlinks, and sends `arch_graph_path` in the runner payload. If derivation, safety checks, or writing fail (such as outside a Git repository, in a read-only tree, or on a symlinked `.pdd` path), the bridge omits `arch_graph_path` and continues the run without failing. When `arch_graph_path` is present, the runner passes `archGraphPath` to `runCheck` and `runTry` along with a root-contained `archGraphFiles` host port (including `repositoryRoot` and `workspaceFiles` policy readers, reading directly past any upload-scope overlay only for the validated graph and workspace policy file). The source capture wrapper never uploads `.pdd/arch-graph.json` as user source. The runner also binds `parseProductWorldWriters` instead of returning an empty stub, accepting `{ worldText }` (or raw text) and returning the parsed rows from `parse_product_world_writers`.

Exit codes follow one fixed scale: `0` pass, `1` failed, `2` usage, `3` unresolved or not proved, `4` refusal, and `5` auth or runtime unavailable.

It says no when:

- route flags conflict or an explicit `PDD_STATE_DIR` is unwritable → `invalid_flags` (exit `2`)
- `gh` sign-in is missing or expired → `auth_missing` (prints `Run gh auth login`, exits `5`, and emits a valid `not_run` JSON envelope under `--json`)
- the Prompt Interpreter cannot be reached → `runtime_unavailable` (exit `5`)

For example: Maya runs `pdd test --json` while signed out of `gh`. The bridge prints `Run gh auth login`, returns a valid `not_run` JSON envelope, and exits `5` instead of reporting an interface error.

## Headless calls and plain-prose UI serving

### `plan_headless_call`

Validates the arguments for one headless `pdd <STORY|PROMPT.md> --call` invocation before starting Node or touching the network, and returns `{ ok, input_source?, prompt?, fresh?, new_session?, json?, quiet?, error_code?, exit_code }`.

**Check target, operation, input source exclusivity, prompt path, and call budget before any file or network access.**

It says no with `ok: false` and `exit_code: 2` in the first of these cases that is true:

1. `target` or `operation` is blank after trimming → `error_code: "missing_target_or_operation"`
2. more than one of `input_json`, `input_file`, or `stdin: true` is provided → `error_code: "conflicting_input_sources"`
3. `prompt` is provided and is blank, absolute (starts with `/` or a Windows drive letter), contains `..` path segments, or contains control characters → `error_code: "invalid_prompt_path"`
4. `max_calls` is provided and is outside `1..10000` → `error_code: "invalid_max_calls"`

Otherwise it returns `ok: true`, `exit_code: 0`, `input_source` as `"inline"` (`input_json` set), `"file"` (`input_file` set), `"stdin"` (`stdin: true`), or `"default"` (none set, meaning `{}`), normalized `prompt` (stripping a leading `./` and converting `\` to `/`), and boolean flags `fresh`, `new_session`, `json`, and `quiet` (defaulting to `false`).

For example: Maya passes both `input_json: "{}"` and `stdin: true`; `plan_headless_call` returns `{ ok: false, error_code: "conflicting_input_sources", exit_code: 2 }`.

### `validate_max_calls_budget`

Validates an explicit `--max-calls` budget and `--auto-rollover` flag against the command mode (`"try"`, `"check"`, or `"lint"`) before spawning Node or calling the network.

**Try routes allow explicit `--max-calls` up to `10000` for servers configured above `1000`, while Check and Lint remain capped at `1000`.**

Evaluate these rules in order:

1. Determine `ceiling`: `10000` when `mode == "try"`, and `1000` when `mode` is `"check"` or `"lint"`.
2. If `auto_rollover == true` and (`mode != "try"` or `serve != true`) → return `{ ok: false, ceiling, forward_auto_rollover: false, error_code: "auto_rollover_requires_serve", exit_code: 2 }`.
3. If `max_calls` is provided and (`max_calls < 1` or `max_calls > ceiling`) → return `{ ok: false, ceiling, forward_auto_rollover: false, error_code: "invalid_max_calls", exit_code: 2 }`.
4. Otherwise return `{ ok: true, ceiling, forward_auto_rollover: auto_rollover == true, exit_code: 0 }`, including `max_calls` when provided.

For example: `mode: "try"` with `max_calls: 2000`, `serve: true`, and `auto_rollover: true` returns `{ ok: true, ceiling: 10000, max_calls: 2000, forward_auto_rollover: true, exit_code: 0 }`, while `mode: "check"` with `max_calls: 1001` returns `{ ok: false, ceiling: 1000, forward_auto_rollover: false, error_code: "invalid_max_calls", exit_code: 2 }`.

### `classify_plain_ui_serve`

Decides whether `pdd <STORY|PROMPT.md> --serve` starts the local plain-prose UI virtual-webapp server (`mode: "plain_ui"`) or delegates unchanged to the runtime client (`mode: "delegate"`).

**Plain-prose UI serving activates only when no Screen app map, named HTTP routes, surface registry, explicit `--host-mode`, or explicit `--surfaces` option exists and the target exposes UI rendering or controls.**

- Return `{ mode: "delegate" }` whenever `has_host_mode`, `has_explicit_surfaces`, `has_app_map`, `has_http_routes`, or `has_surfaces` is `true`.
- Otherwise, return `{ mode: "plain_ui" }` when `has_ui_render` or `has_ui_controls` is `true`.
- Otherwise, return `{ mode: "delegate" }` so non-UI targets keep their existing refusal message.

For example: a plain-prose UI Story with `has_ui_render: true` and `has_app_map: false`, `has_http_routes: false`, `has_surfaces: false` returns `{ mode: "plain_ui" }`, while setting `has_host_mode: true` or `has_explicit_surfaces: true` returns `{ mode: "delegate" }`.

### `plan_managed_serve`

Validates `--host-mode <mcp-app|web|embed>` and `--surfaces <CSV>` along with runtime-client version, capability markers, and trusted host configuration before starting a managed `--serve` session, failing closed with zero fallback to plain-prose UI or ordinary web.

**Managed `--serve` options always bypass plain-UI and refuse startup before invoking the runtime client whenever pins, client version, capability markers, audience, or surface selection are invalid or ambiguous.**

```mermaid
flowchart TD
  A["Receive serve options"] --> B{"Managed flag set?"}
  B -- No --> C["Allow ordinary serve"]
  B -- Yes --> D{"Serve and inputs valid?"}
  D -- No --> E["Refuse with exit 2"]
  D -- Yes --> F{"Client version and capability?"}
  F -- No --> G["Refuse with exit 5"]
  F -- Yes --> H{"Trusted host and surfaces valid?"}
  H -- No --> E
  H -- Yes --> I["Return pinned managed plan"]
```

Evaluate these rules from top to bottom and stop at the first match:

1. If `host_mode` is provided (not omitted and not `null`) and is not one of `"mcp-app"`, `"web"`, or `"embed"` → `{ ok: false, delegate_plain_ui: true, error_code: "invalid_host_mode", exit_code: 2 }`.
2. If `surfaces_csv` is provided (not omitted and not `null`): split on `,` and trim each segment; if the string is empty or any segment is empty or fails the surface identifier grammar `^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$` → `{ ok: false, delegate_plain_ui: true, error_code: "invalid_surfaces", exit_code: 2 }`. Keep unique trimmed surface IDs in order as `surfaces`.
3. If neither `host_mode` nor `surfaces_csv` is provided → `{ ok: true, delegate_plain_ui: false, exit_code: 0 }`.
4. If `serve != true` → `{ ok: false, delegate_plain_ui: true, error_code: "serve_required", exit_code: 2 }`.
5. If `incompatible_flag` is a non-empty string → `{ ok: false, delegate_plain_ui: true, error_code: "incompatible_flags", exit_code: 2 }`.
6. Check `client_version`: must be a stable SemVer string `MAJOR.MINOR.PATCH` (no prerelease suffix) with `MAJOR == 2` and `MINOR >= 6` (i.e. `>= 2.6.0` and `< 3.0.0`); if missing, invalid, or `< 2.6.0` → `{ ok: false, delegate_plain_ui: true, error_code: "unsupported_runtime_client_version", exit_code: 5 }`.
7. When `host_mode == "mcp-app"`:
   - Require `supports_mcp_app_preview == true` and `supports_interactive_mcp_app == true` (strict boolean `true`) → else `{ ok: false, delegate_plain_ui: true, error_code: "missing_mcp_app_capability", exit_code: 5 }`.
   - Require an isolated listener (`trust_proxy != true`, `allow_origins != true`, `serve_token != true`, and `trusted_host_config.surfaceProfile` omitted/absent) → else `{ ok: false, delegate_plain_ui: true, error_code: "isolated_listener_required", exit_code: 2 }`.
   - If `surfaces` is provided and has more than `1` surface → `{ ok: false, delegate_plain_ui: true, error_code: "ambiguous_selection", exit_code: 2 }`.
   - Require `trusted_host_config` to be a non-null JSON object → else `{ ok: false, delegate_plain_ui: true, error_code: "missing_pin", exit_code: 2 }`.
   - Reject any non-string `audience` on `trusted_host_config`, `trusted_host_config.mcpApp`, or a matched view, and reject conflicting camelCase/snake_case alias fields (`surfaceId`/`surface_id`, `hostModes`/`host_modes`, `frameAncestors`/`frame_ancestors`) → `missing_pin` (`exit_code: 2`).
   - Resolve the single admitted pin:
     - Trusted config MUST explicitly pin `surfaceId` (on `mcpApp` or top-level) OR declare at least one admitted `views[]` entry; CLI `surfaces` may ONLY narrow an already-trusted surface set and MUST NEVER supply an unpinned `surfaceId` when both trusted `surfaceId` and `views` are absent → `missing_pin` (`exit_code: 2`).
     - If both `surfaces[0]` and a trusted pin `surfaceId` are specified and differ → `ambiguous_selection` (`exit_code: 2`).
     - When `views` is present: filter views by the requested `surfaceId` (from `surfaces[0]` or pin `surfaceId`) if specified, otherwise consider all views. A view is admitted only when `admitted` (if present) is strictly `true` AND `enabled` (if present) is strictly `true`. A view matches `mcp-app` when its `hostModes` (or `host_modes`, if declared) contains `"mcp-app"` or `"mcp_app"`. Reject explicitly requested views that are not admitted → `surface_not_admitted` (`exit_code: 2`). Reject a matched view whose `audience` differs from `trusted_host_config.audience` (when host `audience` is set) → `mismatched_audience` (`exit_code: 2`). Reject a matched view whose declared `hostModes` excludes `mcp-app` → `unsupported_host_mode` (`exit_code: 2`). Among admitted `mcp-app` candidate views: `0` matches → `surface_not_admitted` (`exit_code: 2`), `> 1` matches → `ambiguous_selection` (`exit_code: 2`). If the matched view declares `frameAncestors` (or `frame_ancestors`) as empty or invalid → `missing_pin` (`exit_code: 2`), or omitting `hostOrigin` → `frame_origin_not_allowed` (`exit_code: 2`).
     - If BOTH a trusted `mcpApp` pin object and a matched `views[]` entry specify any of `audience`, `endpoint`, `hostOrigin`/`origin`, `principal_session_id`, or `actions` and their values disagree → `mismatched_audience` (for `audience` mismatch) or `ambiguous_selection` (for other field conflicts) with `exit_code: 2`.
     - If top-level `trusted_host_config.audience` is set and differs from the resolved pin `audience` → `mismatched_audience` (`exit_code: 2`).
     - Verify `hostOrigin` is a canonical `https:` origin without credentials, path, query, fragment, or port `0`, and `endpoint`, `surfaceId`, `audience`, and `principal_session_id` are non-empty identifiers matching `^[A-Za-z0-9_][A-Za-z0-9_.:-]{0,127}$` → any missing or invalid field returns `missing_pin` (`exit_code: 2`).
     - Return `{ ok: true, delegate_plain_ui: true, host_mode: "mcp-app", surfaces: [pin.surfaceId], mcp_app_pins: pin, admitted_surfaces: [pin.surfaceId], admitted_records: [{ endpoint: pin.endpoint, surface_id: pin.surfaceId, audience: pin.audience, host_mode: "mcp-app", enabled: true }], exit_code: 0 }`.
8. When `host_mode == "embed"`:
   - Require `supports_embed_host_mode == true` (strict boolean `true` on `mod.runTry`) → else `{ ok: false, delegate_plain_ui: true, error_code: "missing_embed_capability", exit_code: 5 }` (never strip `--host-mode` or silently fall back to `surfaceProfile`-only mode).
   - Require `trusted_host_config` to be a non-null JSON object with a non-empty `frameAncestors` array of exact `https:` or HTTP loopback (`localhost`, `127.x.x.x`, `[::1]`) origins (taken from `trusted_host_config.frameAncestors` or intersected across matched admitted views; an explicitly supplied empty `frameAncestors: []` fails closed with `missing_pin`) → missing or invalid returns `{ ok: false, delegate_plain_ui: true, error_code: "missing_pin", exit_code: 2 }`.
   - When `surfaces` is provided, require `trusted_host_config.views` to be a non-empty array → missing or non-array returns `{ ok: false, delegate_plain_ui: true, error_code: "missing_pin", exit_code: 2 }`.
   - Validate `surfaces` against `trusted_host_config.views` when `views` is present: every requested surface must match exactly `1` admitted view (`admitted === true` when present and `enabled === true` when present), match host `audience` when declared (`mismatched_audience`, `exit_code: 2`), include `"embed"` in `hostModes`/`host_modes` when declared (`unsupported_host_mode`, `exit_code: 2`), and allow every `frameAncestors` origin when the view declares `frameAncestors` (`frame_origin_not_allowed`, `exit_code: 2`). Excluded or unknown surfaces return `surface_not_admitted` (`exit_code: 2`); duplicate view entries for the same surface return `ambiguous_selection` (`exit_code: 2`). When `surfaces` is omitted and `views` is present, include only admitted views supporting `"embed"` and matching host `audience` (refusing `0` admitted views with `surface_not_admitted`, `exit_code: 2`).
   - Build `surface_profile` with `{ mode: "embed", frameAncestors }` (plus optional validated `allowedOrigins`, `allowNavigationPaths`, and `requestTimeoutMs` from `trusted_host_config`) and omit `mcp_app_pins`. Preserve full `admitted_records` (`{ endpoint, surface_id, audience, host_mode: "embed", enabled: true }`) for upstream fetch enforcement.
   - Return `{ ok: true, delegate_plain_ui: true, host_mode: "embed", surfaces: admitted_surfaces, surface_profile, admitted_surfaces, admitted_records, exit_code: 0 }`.
9. When `host_mode == "web"` or `host_mode` is omitted (with `surfaces_csv` present):
   - Never include `mcp_app_pins`. Effective host mode for view admission is `"web"` (even when `--host-mode` is omitted alongside `--surfaces`).
   - When `surfaces` is provided, require `trusted_host_config` to be a non-null JSON object with a `views` array so requested surface names are never silently forwarded without admission → missing `trusted_host_config` or missing/non-array `views` returns `{ ok: false, delegate_plain_ui: true, error_code: "missing_pin", exit_code: 2 }`.
   - If `trusted_host_config.views` is present, validate `surfaces` with the same fail-closed view rules (`admitted === true` when present and `enabled === true` when present, host `audience` match → `mismatched_audience`, `"web"` in `hostModes`/`host_modes` when declared → `unsupported_host_mode`, duplicate definitions → `ambiguous_selection`, missing/excluded → `surface_not_admitted`, all with `exit_code: 2`). Preserve full `admitted_records` (`{ endpoint, surface_id, audience, host_mode: "web", enabled: true }`). When `surfaces` is omitted and `views` is present, keep only admitted `"web"` views matching host `audience`.
   - Include `surface_profile` (`{ mode: "web_standalone", ... }`) only when `trusted_host_config` specifies `allowedOrigins`, `allowNavigationPaths`, or `requestTimeoutMs`.
   - Return `{ ok: true, delegate_plain_ui: true, ...(host_mode ? { host_mode } : {}), surfaces: admitted_surfaces, ...(surface_profile ? { surface_profile } : {}), admitted_surfaces, admitted_records, exit_code: 0 }`.

For example: `serve: true`, `host_mode: "mcp-app"`, `surfaces_csv: "player"`, `client_version: "2.6.2"`, `supports_mcp_app_preview: true`, `supports_interactive_mcp_app: true`, and a `trusted_host_config` with one admitted `player` view and one excluded `admin` view returns `{ ok: true, delegate_plain_ui: true, host_mode: "mcp-app", surfaces: ["player"], mcp_app_pins: { hostOrigin: "https://host.example.com", endpoint: "player-mcp", surfaceId: "player", audience: "player", principal_session_id: "sess_player_1" }, admitted_surfaces: ["player"], exit_code: 0 }`; omitting `supports_interactive_mcp_app` returns `{ ok: false, delegate_plain_ui: true, error_code: "missing_mcp_app_capability", exit_code: 5 }`.

When serving a plain-prose UI locally, the HTTP server creates its completion promise (`closed`) and idempotent `close()` before binding, tracks pending bind state so an abort before bind, immediately after start, or during readiness never leaks a listener or hangs startup (skipping `ports.serve` for aborted handles), protects post-bind setup (including `stdout.write` and `onReady`) with cleanup, keeps an `error` listener attached for the entire server lifetime (closing the listener and returning exit `5` on runtime errors), and closes the listener in `finally` even when a host `serve` callback throws.

## Architecture graph attachment and world writers

### `plan_arch_graph_attachment`

Decides whether a hosted bridge invocation should derive and write `.pdd/arch-graph.json` and pass `arch_graph_path` to the runtime runner.

**Only hosted `check` and `try` runs inside a Git repository without dry-run or non-session flags attach `.pdd/arch-graph.json`.**

- Return `{ attach: false }` (omitting `path`) when `has_git_root` is not `true` or `command` is neither `"check"` nor `"try"`.
- For `"check"`, return `{ attach: false }` when `flags` includes any of `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--files`, `--explain-bindings`, `--local`, or `--lint`.
- For `"try"`, return `{ attach: false }` when `flags` includes `--stop` or `--save-last`.
- Otherwise return `{ attach: true, path: ".pdd/arch-graph.json" }`.

For example: `command: "check"` with `has_git_root: true` and `flags: ["--files"]` returns `{ attach: false }`, while `flags: []` returns `{ attach: true, path: ".pdd/arch-graph.json" }`.

### `parse_product_world_writers`

Parses the `Key` and `Writer` Markdown table from `contracts/world.md` text and returns `{ writers }` for product composition and hygiene checks.

**Return rows only when exactly one non-fenced Markdown table declares both `Key` and `Writer` columns.**

- Ignore lines inside fenced code blocks opened by three or more backticks (`` ` ``) or tildes (`~`) indented at most `3` spaces, until closed by a matching fence character of at least the opening length (also indented at most `3` spaces).
- Group contiguous non-fenced lines whose trimmed text starts with `|` into one table, splitting cells on unescaped `|` (treating an odd number of immediately preceding backslashes as an escaped literal `|`), removing one leading and one trailing empty outer cell, trimming each cell, stripping one balanced pair of surrounding backticks when the inner text contains no backticks, and dropping separator rows where every cell matches `^:?-+:?$`.
- Select tables whose first row contains both `Key` and `Writer` (ASCII case-insensitive). When zero or more than one table matches, return `{ writers: [] }`.
- For each remaining row in that table, append `{ key, writer, line }` using the `1`-based line number from `world_text` whenever both cells are non-empty and not equal to `"-"`.

For example: a single table with header `| Key | Writer |` on line `1`, separator on line `2`, and `` | `orders` | `prompts/orders.prompt.md` | `` on line `3` returns `{ writers: [{ key: "orders", writer: "prompts/orders.prompt.md", line: 3 }] }`.

### `resolve_authored_line_count`

Resolves the authored line count for a scenario path from forwarded root-relative counts or pre-overlay disk counts, returning `{ count }` for `@promptdriven/runtime-client` Story size advice.

**Forwarded root-relative authored counts override expanded compiled scenario text from both repository root and nested subdirectories.**

- Normalize `path` by replacing `\` with `/` and stripping a single leading `./`. If `path` is empty, starts with `/`, begins with a Windows drive prefix (`<letter>:`), or contains a `..` segment, return `{ count: null }`.
- Check `forwarded_counts` first using own properties only: try `normalized`, then `./<normalized>`. If that value is a non-negative integer (`int >= 0`), return `{ count: value }`.
- Otherwise, when `root` is a non-empty string, trim trailing `/` or `\` from `root` (keeping a bare `/` root intact), form `<root>/<normalized>` using `/` separators, and look it up in `pre_overlay_counts` using own properties only. If that value is a non-negative integer (`int >= 0`), return `{ count: value }`.
- If neither lookup yields a non-negative integer, return `{ count: null }` so `@promptdriven/runtime-client` falls back to counting the scenario text itself.

For example: `path: "./tests/app.json"`, `root: "/repo"`, and `forwarded_counts: { "tests/app.json": 103 }` returns `{ count: 103 }`; omitting `forwarded_counts` with `pre_overlay_counts: { "/repo/tests/app.json": 1004 }` returns `{ count: 1004 }`; and `path: "../outside.json"` returns `{ count: null }`.

## Runtime state directory fallback

### `plan_runtime_state_dir`

Chooses the runtime state directory for a bridge command before Node starts, preserving an explicit `PDD_STATE_DIR` override and falling back to a private temporary directory outside the repository when `$HOME` is read-only.

**An explicit `PDD_STATE_DIR` never falls back silently, and a read-only `$HOME` falls back only to a writable user-owned directory outside the repository.**

```mermaid
flowchart TD
    start["Check explicit PDD_STATE_DIR"] --> has_explicit{"Override set?"}
    has_explicit -->|Yes| check_exp["Verify override directory"]
    has_explicit -->|No| check_home["Verify default home runtime dir"]
    check_exp -->|Writable| ok_exp["Use explicit directory"]
    check_exp -->|Invalid or unwritable| fail_exp["Fail closed with guidance"]
    check_home -->|Writable| ok_home["Use default directory"]
    check_home -->|Unwritable| try_tmp["Check private tmpdir fallback"]
    try_tmp -->|Writable outside repo| ok_tmp["Use fallback and warn"]
    try_tmp -->|Unavailable| fail_or_read["Fail on write or keep default on read"]
```

Evaluate these rules in order (trimming `explicit_state_dir`, `home`, `tmpdir`, and `uid`; treat blank strings as omitted, and default `quiet` to `false` and `uid` to `"user"`):

1. When `explicit_state_dir` is set:
   - `explicit_state == "symlink"` → `{ ok: false, used_fallback: false, error_code: "symlink_refused", exit_code: 5, hint: "Set PDD_STATE_DIR to a real directory (not a symlink) outside the repository." }`
   - `explicit_state == "not_dir"` → `{ ok: false, used_fallback: false, error_code: "not_a_directory", exit_code: 5, hint: "Set PDD_STATE_DIR to a directory outside the repository." }`
   - `explicit_state == "inside_repo"` → `{ ok: false, used_fallback: false, error_code: "state_dir_inside_repo", exit_code: 2, hint: "Set PDD_STATE_DIR to a writable folder outside this repository and rerun." }`
   - `needs_write == true` and `explicit_state == "unwritable"` → `{ ok: false, used_fallback: false, error_code: "explicit_state_dir_unwritable", exit_code: 2, hint: "Point PDD_STATE_DIR to a writable folder outside this repository and rerun." }`
   - Otherwise → `{ ok: true, state_dir: explicit_state_dir, used_fallback: false, exit_code: 0 }` (omitting `warning`, `error_code`, and `hint`).
2. When `explicit_state_dir` is omitted:
   - If `home` is omitted → `{ ok: false, used_fallback: false, error_code: "home_missing", exit_code: 5, hint: "Set HOME or PDD_STATE_DIR to a writable folder outside this repository." }`.
   - Compute `default_dir` as `<home>/.pdd/runtime` (without duplicate slashes).
   - `default_state == "symlink"` → `{ ok: false, used_fallback: false, error_code: "symlink_refused", exit_code: 5, hint: "Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository." }`
   - `default_state == "not_dir"` → `{ ok: false, used_fallback: false, error_code: "not_a_directory", exit_code: 5, hint: "Set PDD_STATE_DIR to a directory outside the repository." }`
   - `default_state == "writable"` (or omitted) → `{ ok: true, state_dir: default_dir, used_fallback: false, exit_code: 0 }`.
   - When `default_state == "unwritable"`:
     - Candidate fallback path is `<tmpdir>/pdd-runtime-<uid>` when `tmpdir` is provided.
     - If `tmpdir` is provided and `fallback_state == "writable"` (an existing writable private directory on read-only calls, or creatable/writable on write calls):
       - Return `{ ok: true, state_dir: "<tmpdir>/pdd-runtime-<uid>", used_fallback: true, exit_code: 0 }`, including `warning: "Note: <default_dir> is not writable; using <fallback_dir> for PDD runtime state (override with PDD_STATE_DIR)."` only when `needs_write == true` and `quiet == false` (omit `warning` when `needs_write == false` or `quiet == true`).
     - Otherwise, if `needs_write == false` → return `{ ok: true, state_dir: default_dir, used_fallback: false, exit_code: 0 }` (read-only commands like `pdd jobs` or `pdd test --read` exit cleanly without creating directories).
     - Otherwise (`needs_write == true` and fallback is missing, unwritable, symlinked, not a directory, or inside the repository) → `{ ok: false, used_fallback: false, error_code: "state_dir_unwritable", exit_code: 2, hint: "Set PDD_STATE_DIR to a writable folder outside this repository and rerun." }`.

For example: inside a sandbox where `home: "/sandbox/home"` has `default_state: "unwritable"`, `tmpdir: "/tmp/rw"`, `uid: "1000"`, `fallback_state: "writable"`, and `needs_write: true`, `plan_runtime_state_dir` returns `{ ok: true, state_dir: "/tmp/rw/pdd-runtime-1000", used_fallback: true, warning: "Note: /sandbox/home/.pdd/runtime is not writable; using /tmp/rw/pdd-runtime-1000 for PDD runtime state (override with PDD_STATE_DIR).", exit_code: 0 }`.
