# Autopilot workspace runner and child execution boundary

Builds strictly allowlisted child environments, creates and removes isolated per-issue git worktrees with bounded hooks, classifies runner failures mechanically without prose regexes, and supervises bounded stage execution with PID-reuse-safe process-group cleanup, activity watchdogs, resource caps, and outbound secret redaction.

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:path`.
- Layer-0 state directory helper: `src/shared/state-dir.mjs` (`autopilotStateRoot`, `shortHash`).
- [Autopilot pluggable providers](./providers.prompt.md) — supplies `buildProviderInvocation` and `parseProviderOutput`.
- [Autopilot account pool adapter](./account-pool-adapter.prompt.md) — supplies `acquireProviderAccount` and `releaseProviderAccount`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `registerEnvSecrets`, `redactOutbound`, and `redactJsonLine`.

## Domain decisions

The rules below reference options passed to `buildChildEnv`, `createIssueWorktree`, `removeIssueWorktree`, `classifyRunnerFailure`, and `runStageInWorktree`.

```mermaid
flowchart TD
    Start["Acquire provider account"] --> Cool{"Account status is all_cooling"}
    Cool -->|"Yes"| Outage["Return retryable outage without spawning"]
    Cool -->|"No"| Env["Build dual-allowlisted child env and shell-free argv"]
    Env --> Spawn["Spawn detached process group with watchdogs and caps"]
    Spawn --> Parse["Parse output fail-closed and redact text and JSON"]
    Parse --> Classify["Classify failure mechanically into cap, outage, or code"]
    Spawn -.->|"Finally"| Clean["Kill live group, unlink prompt file, release account lease"]
```

### Dual-allowlisted child environment (`buildChildEnv`)

- Enforce a strict allowlist on both `baseEnv` and `providerEnv` (via own-property lookups) plus an unconditional forbidden guard across both.
- **Allowed from `baseEnv`:** `HOME`, `PATH`, `USER`, `LOGNAME`, `SHELL`, `TMPDIR`, `LANG`, `LC_*`, `TERM`, `COLORTERM`, `TZ`, `XDG_*`, upper/lower `HTTP_PROXY`/`HTTPS_PROXY`/`NO_PROXY`/`ALL_PROXY`, `SSL_CERT_FILE`, `SSL_CERT_DIR`, and `NODE_EXTRA_CA_CERTS`.
- **Scoped `providerEnv`:** Built-in `providerName` gets only its own subset (`PDD_CODEX_GATEWAY_GRANT` strictly `codex` only); custom/unknown `providerName` gets an empty allow-set; omitted `providerName` allows built-in config/endpoint vars excluding `PDD_CODEX_GATEWAY_GRANT`.
- **Unconditionally stripped (auth & injection):** `GH_TOKEN`, `GITHUB_TOKEN`, `GITHUB_PAT`, `GH_*`, `GITHUB_*`, `PDD_*TOKEN*`, `NPM_TOKEN`, `NODE_AUTH_TOKEN`, `AWS_*`, `SLACK_*`, `DISCORD_*`, `SSH_AUTH_SOCK`, `SSH_AGENT_PID`, `BASH_ENV`, `LD_PRELOAD`, `DYLD_*`, `NODE_OPTIONS`, `GIT_ASKPASS`, `SSH_ASKPASS`, `PDD_TEST_ENV_*`.
- **Unconditionally stripped (harness & hygiene):** `CLAUDECODE`, `CLAUDE_CODE_*`, `CLAUDE_PID`, `CODEX_THREAD_ID`, `CODEX_SANDBOX*`, `GEMINI_CLI_SESSION*`, `AGY_SESSION*`, cross-provider API keys, generic secret-suffix keys, non-allowlisted ambient vars, prototype keys, non-strings, and NUL values.

### Isolated worktree lifecycle (`createIssueWorktree`, `removeIssueWorktree`)

- **`createIssueWorktree`:** Validate `repoRoot`, positive integer `issueNumber`, strict git `baseRef` (`invalid_base_ref`), and NUL-free `hooks.after_create` (`invalid_hook`) before adding any worktree so invalid hooks leave zero orphans.
  - Resolve exact `baseSha` via `git rev-parse --verify origin/<branch>^{commit}` (never falling back to local `HEAD`).
  - Place worktrees under `worktreeRoot` or `<autopilotStateRoot>/worktrees/<shortHash(realRepoRoot)>` (refusing symlinks, `/`, and `repoRoot`). Never reuse a closed/merged PR branch (`priorPrClosedOrMerged`) or collide with an existing branch or directory; cut a unique nonce branch `pdd/issue-<N>-<nonce>` and matching directory.
  - Run optional `hooks.after_create` with allowlisted env, bounded timeout, and process-group cleanup; on failure (non-zero exit, signal, timeout, stall, cap, or error) roll back worktree and branch and throw `hook_after_create_failed` with redacted text.
- **`removeIssueWorktree`:** Throw `unsafe_worktree_path` for `/`, `repoRoot`, ancestors of `repoRoot`, symlinks/non-directories (`lstatSync`), or paths outside `worktreeRoot` (`realpathSync`, canonicalizing `dirname` when absent on disk so symlinked roots like macOS `/var` prune cleanly).
  - Also refuse paths not registered in `git worktree list --porcelain` (unless already absent inside an explicit verified `worktreeRoot`).
  - Run optional bounded `hooks.before_remove` without aborting cleanup on failure, run `git worktree remove --force`, and unconditionally run `git worktree prune`.

### Mechanical failure classification (`classifyRunnerFailure`)

Uses zero English-judgment prose regexes and applies exact top-to-bottom precedence:

| Priority | Trigger signals | `bucket` | `retryable` | Notes |
|---:|---|---|---|---|
| 1 | `capExceeded`, `outputLimitExceeded` (`output_limit_exceeded`), `aborted`, `stalled`, or `timedOut` | `"cap"` | `false` | Resource/time cap exhaustion |
| 2 | Network/DNS/socket errnos, `ENOENT`/`EACCES`, account pool codes (`all_cooling`, `account_unavailable`, `rate_limited`, `auth_failed`), HTTP `401`/`403`/`429`/`5xx`, POSIX exit `126`/`127`, or mechanical stderr errno/HTTP/RFC status tokens (`401 Unauthorized`, `403 Forbidden`, `429 Too Many Requests`, `500 Internal Server Error`, `502 Bad Gateway`, `503 Service Unavailable`, `504 Gateway Timeout`, `authentication failed`/`authentication required` normalized to snake_case) | `"outage"` | `true` | Parks run without burning repair rounds |
| 3 | Signal kill (`exitSignal`) | `"code"` | `false` | Sets `reason: "signal_<SIG>"` |
| 4 | Any other non-zero or parse failure | `"code"` | `false` | Actionable code or verification failure |

### Bounded stage supervision (`runStageInWorktree`)

- Register host secrets in memory, acquire a provider account (returning `outage` without spawning on `all_cooling`), and pass `providerEnv` into `buildChildEnv` only when `account.status` is `"ok"` (never a host-env clone on `"none"`).
- Build a shell-free invocation forwarding `extraArgs`, spawn detached on POSIX, and supervise with `process.kill(-pid, 0)` liveness checks keeping `SIGKILL` armed while stubborn grandchildren survive past child exit, and clearing `killTimer` immediately on clean group exit for PID-reuse safety.
  - Destroy stuck stdio pipes on stop, and never signal real OS groups for mocked `spawnFn` without `killFn`.
- Enforce total wall-clock timeout, activity/stall watchdog (default `min(timeoutMs, 10m)`, overridable via `limits.stallTimeoutMs` or `stall_timeout_ms`), `signal` abort, `maxOutputBytes` (default `8 MiB`), and streaming + post-run `max_turns` and `max_cost_usd` caps.
- Forward `providerArgv: [inv.bin, ...inv.args]` into `parseProviderOutput` so custom-named `agy` aliases preserve `agy` fail-closed locks; fail closed on `exitCode: null`, signal, abort, or output overflow.
- Redact `parsed.text`, `text`, `stdout`, `stderr`, and `error` via `redactOutbound` and `parsed.json`/`json` via `redactJsonLine` (preserving numeric `*_tokens` fields; `deniedActions` redacted by `parseProviderOutput`).
- Unconditionally unlink `promptFileToCleanup` and call `releaseProviderAccount` in `finally` (forwarding redacted `reason` when `rateLimited`).

## Operations

Export `buildChildEnv`, `createIssueWorktree`, `removeIssueWorktree`, `classifyRunnerFailure`, and `runStageInWorktree` from `src/autopilot/workspace-runner.mjs`.

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `buildChildEnv` | `{baseEnv?, providerEnv?, readOnly?, providerName?}` | Map of env text pairs | None | None |
| `createIssueWorktree` | `{repoRoot, baseRef?, issueNumber, worktreeRoot?, hooks?, priorPrClosedOrMerged?, env?, gitExec?, spawnFn?, killFn?, hookTimeoutMs?, now?, nonceFn?}` | Promise of `{worktreePath, branchName, baseSha, hookResult}` | `autopilotStateRoot`, `shortHash`, `redactOutbound` | `invalid_base_ref`, `invalid_hook`, `hook_after_create_failed` |
| `removeIssueWorktree` | `{repoRoot, worktreePath, worktreeRoot?, hooks?, env?, gitExec?, spawnFn?, killFn?, hookTimeoutMs?}` | Promise of `{removed, pruned, worktreePath, hookResult}` | None | `unsafe_worktree_path` |
| `classifyRunnerFailure` | `{exitCode?, exitSignal?, stderr?, error?, timedOut?, stalled?, aborted?, outputLimitExceeded?, capExceeded?}` | `{bucket, retryable, reason}` | None | None |
| `runStageInWorktree` | `{stage, worktreePath, providerName, providerConfig, readOnly?, prompt, limits?, stateRoot?, env?, hooks?, modelOverride?, logFilePath?, signal?, spawnFn?, killFn?, accountAdapter?, now?}` | Promise of `{ok, stage, provider, readOnly, exitCode, exitSignal, timedOut, stalled, aborted, outputLimitExceeded, capExceeded, durationMs, parsed, text, json, stdout, stderr, error, failure, skippedCreditCount}` | `registerEnvSecrets`, `acquireProviderAccount`, `releaseProviderAccount`, `buildProviderInvocation`, `parseProviderOutput`, `redactOutbound`, `redactJsonLine` | None |
