# Own-agent adapters

Provides local coding-agent CLI discovery, shared credential-status interpretation, direct shell-free subprocess execution, configurable step tiering, and Cloud-leased step execution. Keeps Prompt Interpreter chat turns (`askAgent`, response parsing, fill validation, and temporary read-only overlays) in `@promptdriven/runtime-client` behind [Runtime seam](runtime-seam.prompt.md).

## Dependencies

- [Runtime seam](runtime-seam.prompt.md#public-contract): required generation/runtime context for bounded-workspace discovery refusal (`workspace.policy`).
- [Local agent configuration](agent-config.prompt.md): required generation context for `loadAgentDefinitions`.

## Domain decisions

### Direct subprocess execution and ENOENT classification

- `run(command, args, {cwd, env, input, signal, timeoutMs, maxBytes})` is a direct shell-free subprocess port returning `{code, stdout, stderr}`, defaulting to `runAgentProcess` (`input: ""`, `timeoutMs: 120000`, `maxBytes: 131072`).
- Cancellation sends `SIGTERM` to the process group (falling back to the child), then `SIGKILL` after 500 ms. Enforce `timeoutMs` (`timeout`) and `maxBytes` (`output limit`); on rejection (`timeout`, `cancelled`, or `output limit`), preserve partial `error.stdout` alongside `error.stderr`.
- **Conservative `ENOENT` classification:** The native process port sets Boolean `error.executableMissing` to `true` ONLY when `cwd` is an existing directory and `command` has no installed candidate on the exact effective search path.
- A missing `cwd`, a present executable with a missing shebang interpreter, a broken symlink, or an unreadable/uncertain lookup makes `error.executableMissing` `false`.
- Inspect only `cwd` and candidate installation metadata—never agent credential files—without invoking help, login, or a model, changing `PATH`, or exposing paths. Discovery and workflow readiness report `not_installed` / missing ONLY when `error.code` is `"ENOENT"` and `error.executableMissing` is `true`.

### Local agent discovery and bounded workspaces

- Use supplied private `definitions`, or load them through `loadAgentDefinitions` (defaults: Codex, Claude, and Gemini in that order). For custom definitions, `kind` selects the adapter (`codex`, `claude`, `gemini`) and `command` runs with a fresh child-only merge of `env` and `overrides` without modifying `process.env`.
- **Bounded workspace refusal:** When `workspace` or `workspace.policy({root: cwd})` has `configured: true`, return `{id, name, state: "error", detail: "Bounded agent connection is unavailable: packet-only context cannot be established."}` for each supplied or default agent without starting any subprocess.
- Return only `{id, name, state, detail?}`—never `kind`, `command`, `env`, or raw auth output. Allowed states: `ready`, `available`, `signed_out`, `quota`, `not_installed`, `error`.
- Check `--help` capability flags and cheap auth status commands with a 10 s timeout, 128 KiB help cap, and 16 KiB auth cap; never spend a model call.

| Adapter (`kind`) | Required `--help` flags | Help failure / missing-flag detail | Auth check & state mapping |
|---|---|---|---|
| `codex` | `--sandbox` | Nonzero: `The agent help command failed.`; missing: `Update this agent to a version with the required read-only controls.` | `codex login status` via `parseAgentAuthStatus` (`ready`/`signed_out` unchanged, `unavailable` -> `error`) |
| `claude` | `--safe-mode`, `--tools`, `--permission-prompts` | Nonzero: `The agent help command failed.`; missing: `Update this agent to a version with the required read-only controls.` | `claude auth status --json` via `parseAgentAuthStatus` (`ready`/`signed_out` unchanged, `unavailable` -> `error`) |
| `gemini` | `--approval-mode`, `--admin-policy`, `--extensions`, `--allowed-mcp-server-names`, `--output-format` | Nonzero: `Gemini Try read-only capability discovery failed (--help).`; missing: `Gemini Try read-only mode requires <flag>; update Gemini CLI.` | Returns `state: "available"`, `detail: "Installed; sign-in is checked when you send a message."` (never falsely `ready`) |

### Shared credential-status interpretation (`parseAgentAuthStatus`)

Single pure owner shared by discovery and workflow readiness (neither keeps its own auth parser). `ready` means credentials are configured, not that a token is unexpired or a request will succeed; never run a model request. Require an integer exit code and string `stdout`/`stderr`; unknown kinds or malformed results return `unavailable`.

| Agent | `ready` | `signed_out` | `unavailable` |
|---|---|---|---|
| `codex` (both streams, ANSI controls stripped) | Exit `0` with `Logged in` or `API key configured` (may be followed by masked key text and `Authentication is checked when you send a request.`, never exposed) | `Not logged in`, `Not signed in`, or login/sign-in-required marker on exit `0` or `1` (negative marker alone is not contradictory) | Both an independent affirmative and negative marker together, negative marker on exit `2`+, nonzero success text, or unrelated output |
| `claude` | Strict JSON `stdout` with boolean `loggedIn: true` on exit `0` | Strict JSON `stdout` with boolean `loggedIn: false` on exit `0` or `1` | Strings, missing fields, banner-prefixed JSON, malformed data, or nonzero success payloads |

### Step launch tiering (`resolveAgentStepLaunch`)

Resolves `kind` (`definition.kind`, else `agent`), `command` (`definition.command`, else `kind`), and opt-in worker vs reviewer defaults synchronously without mutating `process.env`, exposing private credentials, or hardcoding model IDs.

- **Model precedence:** explicit `model` -> `tiering.models[agent][tier]` -> `tiering[tier].model` -> `PDD_<PROVIDER>_<TIER>_MODEL` -> `PDD_<TIER>_MODEL` -> `null` (CLI's configured model).
- **Reasoning effort precedence:** explicit `reasoningEffort` -> `tiering.efforts[agent][tier]` -> `tiering[tier].reasoningEffort` -> `PDD_<PROVIDER>_<TIER>_EFFORT` -> `PDD_<TIER>_EFFORT` -> `"medium"` (worker) or `"high"` (reviewer).
- When `tiering` is absent or disabled, preserve existing CLI flags (`args` carries only `["--model", model]` when `model` is explicitly passed).

### Step execution, telemetry, and Cloud Accounts leasing (`runStepAgentProcess`)

```mermaid
flowchart TD
    A["Resolve launch config and child env"] --> B{"Cloud accounts active and unleased?"}
    B -->|No| R["Run agent subprocess and record telemetry"]
    B -->|Yes| L["Lease active Cloud account"]
    L -->|All cooling with zero enrolled| H["Heal local state and fall back locally"]
    H --> R
    L -->|All cooling with enrolled accounts| E["Throw waiting or paused quota error"]
    L -->|Lease acquired| O["Create disposable step overlay"]
    O --> X["Execute subprocess and wipe overlay on exit"]
    X -->|Burst rate limit under cap| X
    X -->|Auth or revoked grant failure| L
    X -->|Quota exhausted| U["Report usage exhaustion"]
    U --> L
    X -->|Completed| T["Return result with launch and telemetry"]
```

- **Environment, flags, and telemetry:** Merge `env` and `definition.env` for the child only. Normalize `phase` from `step` (trimmed lowercase string or `"other"`). Respect explicit `--model` or `-m` in caller `args` unless `tiering.overrideExplicitModel` is `true`.
- Place Codex `--model` and `-c model_reasoning_effort=...` immediately after leading Codex subcommands (`exec`, `exec resume`, `resume`, `review`, `fork`) so positional session IDs and prompt markers stay intact.
- Measure wall-clock `startedAt`, `endedAt`, and `durationMs`; return `{...result, launch, telemetry: {phase, step, startedAt, endedAt, durationMs, tokens: null}}`. On `run` rejection, attach `error.launch` and `error.telemetry` (`endedAt`, `durationMs`, `tokens: null`) before rethrowing.
- **Cloud leasing:** When [Cloud accounts](login-pool.prompt.md) is active (`isCloudAccountsActive({env, provider: launch.agent})`) and caller has not applied a lease, lazily import `login-pool.mjs` to lease per step (`0` switches while `< 100%`, default `15_000` ms timeout).
- Skip `reauth_required` accounts and accounts flagged `credits: true`, `allowReset: true`, or `allow_reset: true` unless `allowCredits` is `true`.
- **All-cooling healing:** If an initial `all_cooling` reply with `wake_at` null comes from zero enrolled accounts for `launch.agent`, heal `accounts-state.json` and fall back to local `run`.
- Healing calls `restoreLocalCodexGatewayConfig` (with `removeAuthFile` true when `nextActive.codex` is absent for an active `managed_codex_gateway` account) and `restoreLocalClaudeGatewayConfig` when pruning active Claude.
- Otherwise on `all_cooling`, throw `Waiting on AI quota until <wake_at>` when `wake_at` is set, or `All <provider> Cloud accounts are paused or cooling.` when `wake_at` is null.
- **Codex step overlay:** Run in a disposable `0700` `<codex-runtime>/pdd-cx-<random>` overlay wiped in `finally` and on exit/signal: owner stripped passes write `0600` `auth.json`; `pddg_lse_*` grants write `0600` native `auth.json` without `PDD_CODEX_GATEWAY_GRANT` in env.
- Legacy non-`pddg_lse_*` grants omit `auth.json` and pass `PDD_CODEX_GATEWAY_GRANT` in child env.
- **Claude step overlay:** Run with a disposable `0600` `<tmpdir>/pdd-cl-<random>/settings.json` overlay (merging any caller `--settings` file or JSON object) wiped in `finally` and on exit/signal.
- Inject the overlay via `stepExec.extraArgs` (`--settings <path>`, placed before `--` when present) alongside `CLAUDE_CODE_OAUTH_TOKEN` (plus `ANTHROPIC_BASE_URL` for `gateway_grant`).
- **Burst retry and auth rotation:** Retry once on the same account for brief burst `429` (`< 100%`, resetting burst state and recording the prior account if `/lease` switched). Rotate past `gateway_grant_revoked`, `401`, `token_revoked`, `invalid_grant`, `reauth_required`, or `oauth_not_allowed_for_organization` onto the next healthy account.
- Never mark local `reauth_required` on borrower gateway-grant revocations or borrowed-account generic `401` responses lacking an explicit upstream reauth code.
- **Quota rotation:** Report `100%` quota exhaustion to `/v1/accounts/{id}/usage-report` (skipping local `readCodexUsageWindows` probes when `lease.delivery_mode` is `"gateway_grant"`) before leasing the next ready account (`soonest weekly_reset_at`).

## Operations

Owned modules: `src/shared/agent-process.mjs`, `src/accounts/step-runner.mjs`. Also exposes direct subprocess ports (`agents.list`, `agents.run`) and headless helpers (`agentCommand`, `resolveCodexMultiAgent`, `jobEnvironment`).

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `discoverAgents` | `{cwd, env, run?, definitions?, workspace?}` (async) | Array of `{id, name, state, detail?}` | `loadAgentDefinitions`, `workspace.policy`, `parseAgentAuthStatus`, `runAgentProcess` | None |
| `parseAgentAuthStatus` | `{agent, result}` (pure) | `"ready"`, `"signed_out"`, or `"unavailable"` | None | None |
| `runAgentProcess` | `command`, `args`, `{cwd, env, input="", signal?, timeoutMs=120000, maxBytes=131072}` (async) | `{code, stdout, stderr}` | None | `ENOENT`, `timeout`, `cancelled`, `output limit` |
| `resolveAgentStepLaunch` | `{agent, definition?, step?, model?, reasoningEffort?, tiering?, env?}` (pure) | `{agent, command, tier, model, reasoningEffort, args, tieringEnabled}` | None | None |
| `runStepAgentProcess` | `{agent, definition?, step?, args=[], model?, reasoningEffort?, tiering?, cwd, env, input="", signal?, timeoutMs=120000, maxBytes=131072, run=runAgentProcess, now=Date.now, allowCredits=false, accountsPorts?}` (async) | `{...result, launch, telemetry}` | `resolveAgentStepLaunch`, `runAgentProcess`, `isCloudAccountsActive`, `leaseCloudAccount`, `prepareCloudStepExecution`, `restoreLocalCodexGatewayConfig`, `restoreLocalClaudeGatewayConfig`, `reportCloudAccountUsage` | `ENOENT`, `timeout`, `cancelled`, `output limit`, `all_cooling` |
| `agentCommand`, `resolveCodexMultiAgent`, `jobEnvironment` | Headless command & environment inputs | Command, multi-agent, and child env helpers | None | None |

## Caller navigation

[PDD to Runtime seam](runtime-seam.prompt.md) binds `discoverAgents` and `runAgentProcess` as the host agent ports for `@promptdriven/runtime-client` (`askAgent` and agent chat).
