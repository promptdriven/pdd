# Own-agent adapters

Discovers installed local coding agents, interprets their sign-in status, and runs bounded agent subprocesses with tiered model flags and optional PDD Cloud seat leases.

Launching a local agent through a shell, leaking host tokens, or letting a hung run linger can corrupt a repository or stall automation. Read-only discovery, strict time and output caps, and isolated child environments keep every agent step safe and predictable.

**In short**
- Starts when PDD checks which local agents are ready, or launches one agent step.
- Limits: discovery stops at 10 seconds, 128 KiB of help output, and 16 KiB of auth output; process runs default to 120 seconds and 128 KiB with a 500 ms kill grace window.
- When it fails: it returns `timeout`, `output_limit`, `executable_missing`, or `quota_exhausted`, cleans up any temporary seat overlay, and keeps partial output.

![Inputs, outputs and dependencies of cli/agent-adapters](agent-adapters.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `discover_agents` | `{ cwd, env, definitions?, workspace? }` | `{ agents: [{ id, name, state, detail? }] }` | — | `agent-config.load_agent_definitions`, `workspace.policy`, `process.spawn` |
| `parse_agent_auth_status` | `{ agent: text, result: { code: int, stdout: text, stderr: text } }` | `{ status: "ready" \| "signed_out" \| "unavailable" }` | — | — |
| `run_agent_process` | `{ command: text, args: text[], cwd, env, input?, timeout_ms?, max_bytes? }` | `{ code: int, stdout: text, stderr: text }` | `timeout`, `output_limit`, `executable_missing` | `process.spawn`, `secret-redaction.redactSecrets` |
| `resolve_agent_step_launch` | `{ agent, definition?, step?, model?, reasoning_effort?, tiering?, env }` | `{ agent, command, tier, model?, reasoning_effort, args: text[], tiering_enabled: bool }` | — | — |
| `run_step_agent_process` | `{ agent, definition?, step?, args?, model?, reasoning_effort?, tiering?, cwd, env, lease_env?, allow_credits? }` | `{ code: int, stdout, stderr, launch, telemetry }` | `quota_exhausted`, `timeout`, `output_limit` | `process.spawn`, `login-pool.lease_cloud_account`, `login-pool.prepare_cloud_step_execution` |

## External ports

- `workspace.policy`
- `process.spawn`

## Dependencies

- [Named local agents](agent-config.prompt.md)
- [Cloud accounts and login pool](login-pool.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One agent step with Dev

Dev opens a review step in `~/work/shop`. PDD probes the local agents without spending a model call and finds `codex` in state `ready`. Next it resolves the reviewer launch with reasoning effort `high` and places Codex flags after the leading `exec` subcommand. It leases a disposable PDD Cloud seat using `lease_env`, scrubs tokens out of `child_env`, and runs the agent with a 120-second limit. When the process finishes, PDD cleans up the disposable seat overlay and returns the redacted output along with step timing and token telemetry.

## Finding agents and checking sign-in status

### `discover_agents`

Checks which local agents are installed and signed in, returning `{ id, name, state, detail? }` entries in definition order (`codex`, `claude`, `gemini`, `agy`, then custom entries).

**Discovery never spends a model call, never changes host environment variables, and never returns commands, env maps, or raw auth output.**

When `workspace.policy` reports `configured: true`, every agent returns `state: "error"` with `Bounded agent connection is unavailable: packet-only context cannot be established.` and zero subprocesses run. Otherwise it loads definitions and probes the installed agents.

For read-only lint, Antigravity reads one `stream-json` user event from stdin in `--print` mode and exits on end of input. For a stream, only the successful final result supplies the review. A custom launcher may return the review directly as one JSON object. Use plan mode, the sandbox and disabled slash commands. Deny all MCP tool calls for this session without changing saved settings.

PDD probes read-only `--help` flags (`--sandbox` for Codex; `--safe-mode`, `--tools`, `--permission-prompts` for Claude; `--approval-mode`, `--admin-policy`, `--extensions`, `--allowed-mcp-server-names`, `--output-format` for Gemini), and runs cheap auth checks (`codex login status`, `claude auth status --json`, `agy models`; Gemini stays `available` without claiming `ready`). Each probe is capped at 10 seconds, 128 KiB for help, and 16 KiB for auth.

For example: `cwd` does not exist when probing `codex`, so spawn fails with `ENOENT`; because `cwd` is missing rather than the binary, the adapter reports an error instead of mislabeling `codex` as `not_installed`.

### `parse_agent_auth_status`

Turns raw exit code, `stdout`, and `stderr` from a cheap auth probe into `ready`, `signed_out`, or `unavailable`.

**Every part of PDD uses this one parser so sign-in answers never disagree across commands.**

- Codex: strips ANSI escape codes; exit `0` with `Logged in` or `API key configured` maps to `ready`; exit `0` or `1` with `Not logged in` or `Not signed in` maps to `signed_out`; contradictory pairs map to `unavailable`.
- Claude: requires strict JSON on `stdout` with a boolean `loggedIn` field (`true` → `ready`, `false` → `signed_out`).
- Any unknown agent, non-JSON Claude reply, or unrecognized output maps to `unavailable`.

For example: `codex login status` exits `0` with both `Logged in` and `Not logged in` in its output; because the lines contradict each other, the parser returns `unavailable`.

## Running bounded agent subprocesses

### `run_agent_process`

Starts one local executable directly without a shell, enforces time and byte limits, and returns redacted output.

**A timed-out or canceled run terminates its entire process group so stray child processes never linger.**

Defaults are 120 seconds for `timeout_ms` and 128 KiB for `max_bytes`. On timeout or cancellation, PDD sends `SIGTERM` to the process group and follows with `SIGKILL` after 500 ms, keeping any partial `stdout` and `stderr` captured before the stop. A spawn `ENOENT` maps to `executable_missing` only when `cwd` is an existing directory and no candidate executable exists on `PATH` (never for a missing `cwd`, broken symlink, or bad shebang).

For example: a process prints 5 KiB and then hangs past `timeout_ms: 5000`; PDD kills the process group, waits at most 500 ms before `SIGKILL`, returns `timeout`, and keeps the redacted 5 KiB.

It says no when:

- wall-clock runtime exceeds `timeout_ms` → `timeout`
- captured output exceeds `max_bytes` → `output_limit`
- `cwd` exists and the executable is absent from `PATH` → `executable_missing`

### `resolve_agent_step_launch`

Resolves the agent command, tier, optional model, reasoning effort, and launch arguments for one step.

**No model ID is ever hardcoded in the adapter.**

Model and effort come from explicit arguments first, then tiering config, then `PDD_<PROVIDER>_<TIER>_MODEL` and `PDD_<PROVIDER>_<TIER>_EFFORT`. When no effort is supplied, worker steps default to `medium` and reviewer steps default to `high`.

For example: Dev starts a `reviewer` step on `codex` with no model override and `PDD_CODEX_REVIEWER_MODEL` unset; `model` stays empty and `reasoning_effort` becomes `high`.

### `run_step_agent_process`

Runs one tiered agent step with optional PDD Cloud seat leasing, strict child environment scrubbing, guaranteed overlay cleanup, and structured telemetry.

**Even when the subprocess fails or times out, the disposable Cloud overlay is removed and both `launch` and `telemetry` are returned.**

Existing `--model` or `-m` flags in `args` stay intact. For Codex, resolved flags are inserted after any leading `exec`, `resume`, `review`, or `fork` subcommand. `lease_env` stays separate for PDD Cloud requests while `child_env` is scrubbed before spawning the agent. When Cloud Accounts are active for the resolved agent, PDD acquires a disposable step overlay, skipping `reauth_required` and credit- or reset-guarded seats unless `allow_credits` is true. On a brief burst `429`, it retries once; on 100% exhaustion, it reports the cooldown before rotating. Telemetry records `{ phase, step, started_at, ended_at, duration_ms, tokens }`.

For example: a Codex step gets a single `429` burst error, retries once on the same seat, and succeeds; if all Cloud seats report 100% exhausted instead, it says no with `quota_exhausted`.

It says no when:

- every eligible Cloud seat is exhausted and rotation cannot grant a lease → `quota_exhausted`
- the agent process runs past `timeout_ms` → `timeout`
- the agent output exceeds `max_bytes` → `output_limit`
