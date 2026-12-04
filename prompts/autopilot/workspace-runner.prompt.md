# Autopilot workspace runner and child execution boundary

Own `src/autopilot/workspace-runner.mjs`. It builds strictly allowlisted
child environments, manages isolated per-issue git worktrees and bounded hooks,
classifies runner failures mechanically without prose regexes, and supervises
bounded stage execution with PID-reuse-safe process-group termination,
activity watchdogs, resource caps, and outbound secret redaction.

## Domain decisions

- **Dual-allowlisted child environment (`buildChildEnv`).** Enforces a strict
  allowlist on both `baseEnv` and `providerEnv` plus an unconditional forbidden
  guard on both. Preserves safe runtime variables from `baseEnv` (`HOME`,
  `PATH`, `USER`, `LOGNAME`, `SHELL`, `TMPDIR`, `LANG`, `LC_*`, `TERM`,
  `COLORTERM`, `TZ`, `XDG_*`, upper/lower `HTTP_PROXY`/`HTTPS_PROXY`/
  `NO_PROXY`/`ALL_PROXY`, `SSL_CERT_FILE`, `SSL_CERT_DIR`,
  `NODE_EXTRA_CA_CERTS`) and scoped provider variables from `providerEnv` via
  own-property lookup (`Object.hasOwn`): built-in `providerName` receives only
  its own subset (with `PDD_CODEX_GATEWAY_GRANT` strictly restricted to
  `codex`), non-empty unknown/custom `providerName` receives an empty allow-set
  (zero built-in config dirs or gateway grants), and omitted `providerName`
  allows built-in config/endpoint vars excluding `PDD_CODEX_GATEWAY_GRANT`.
  Unconditionally strips `GH_TOKEN`, `GITHUB_TOKEN`, `GITHUB_PAT`, `GH_*`,
  `GITHUB_*`, `PDD_*TOKEN*`, `NPM_TOKEN`, `NODE_AUTH_TOKEN`, `AWS_*`,
  `SLACK_*`, `DISCORD_*`, `SSH_AUTH_SOCK`, `SSH_AGENT_PID`, `BASH_ENV`,
  `LD_PRELOAD`, `DYLD_*`, `NODE_OPTIONS`, `GIT_ASKPASS`, `SSH_ASKPASS`,
  `PDD_TEST_ENV_*`, parent harness markers (`CLAUDECODE`, `CLAUDE_CODE_*`,
  `CLAUDE_PID`, `CODEX_THREAD_ID`, `CODEX_SANDBOX*`, `GEMINI_CLI_SESSION*`,
  `AGY_SESSION*`), cross-provider API keys, generic secret-suffix keys (the
  strict allowlist also excludes all non-allowlisted ambient variables),
  prototype keys, non-strings, and NUL values.
- **Isolated per-issue worktree creation (`createIssueWorktree`).** Validates
  `repoRoot`, positive integer `issueNumber`, strict git `baseRef` (rejecting
  shell metacharacters and invalid ref syntax with `invalid_base_ref`), and
  NUL-free `hooks.after_create` before running `git worktree add` (zero orphan
  worktrees on `invalid_hook`), then resolves the exact commit SHA from
  `origin/<base>` via `git rev-parse --verify origin/<branch>^{commit}` (never
  falling back to local `HEAD`). Places worktrees under `worktreeRoot` or
  `join(autopilotStateRoot({ env }), 'worktrees', shortHash(realRepoRoot))`
  (refusing symlinks, `/`, and `repoRoot`). Never reuses a closed/merged PR
  branch (`priorPrClosedOrMerged`) or an existing local/remote branch or
  directory collision; generates a fresh unique nonce topic branch
  `pdd/issue-<N>-<nonce>` and matching directory. Runs optional
  `hooks.after_create` with allowlisted env, bounded timeout, and
  process-group termination, rolling back the worktree and branch on failure
  (non-zero exit, signal, timeout, stall, cap, or error) and throwing
  `hook_after_create_failed` with redacted error text.
- **Safe worktree removal (`removeIssueWorktree`).** Refuses unsafe targets
  with `unsafe_worktree_path`: `/`, `repoRoot`, ancestors of `repoRoot`,
  symlinks or non-directories (`lstatSync`), paths outside `worktreeRoot`
  (`realpathSync`, canonicalizing `dirname(resolvedTarget)` when target is
  already absent on disk so symlinked parent roots like macOS `/var` prune
  cleanly), and any path not registered as a linked worktree in
  `git worktree list --porcelain` (unless already absent on disk inside an
  explicit verified `worktreeRoot`). Runs optional `hooks.before_remove` with
  bounded timeout without aborting cleanup on hook failure, removes the
  worktree (`git worktree remove --force`), and unconditionally runs
  `git worktree prune`.
- **Mechanical failure classification (`classifyRunnerFailure`).** Uses zero
  English-judgment prose regexes. Applies deterministic precedence: explicit
  `capExceeded`, `outputLimitExceeded` (`output_limit_exceeded`), `aborted`,
  `stalled`, or `timedOut` map to `bucket: 'cap'` (`retryable: false`);
  network/DNS/socket errnos, `ENOENT`/`EACCES`, account pool codes
  (`all_cooling`, `account_unavailable`, `rate_limited`, `auth_failed`), HTTP
  `401`/`403`/`429`/`5xx`, POSIX exit `126`/`127`, and mechanical stderr
  errno/HTTP/RFC status-reason (`401 Unauthorized`, `403 Forbidden`,
  `429 Too Many Requests`, `500 Internal Server Error`, `502 Bad Gateway`,
  `503 Service Unavailable`, `504 Gateway Timeout`)/machine-code tokens
  (including `authentication failed` / `authentication required`, normalized to
  snake_case) map to `bucket: 'outage'` (`retryable: true`, parking without
  burning repair rounds); signal kills (`exitSignal`) map to `bucket: 'code'`
  with `reason: 'signal_<SIG>'`, and all other failures map to `bucket: 'code'`
  (`retryable: false`).
- **Bounded stage supervision (`runStageInWorktree`).** Registers host secrets
  in memory, acquires a provider account (returning `outage` without spawning
  on `all_cooling`), builds allowlisted child env (passing `providerEnv` only
  when `account.status === 'ok'`, never a host-env clone on `'none'`) and
  shell-free provider invocation (forwarding `extraArgs`), runs a POSIX
  process-group-liveness supervisor (`detached` on POSIX, `process.kill(-pid, 0)`
  check keeping `SIGKILL` armed while stubborn grandchildren survive past child
  exit, clearing `killTimer` immediately on clean group exit for PID-reuse
  safety, destroying stuck stdio pipes on stop, and never signaling real OS
  groups for mocked `spawnFn` without `killFn`), enforces total wall-clock
  timeout, activity/stall watchdog (default `min(timeoutMs, 10m)`, overridable
  via `limits.stallTimeoutMs`/`stall_timeout_ms`), `signal` abort,
  `maxOutputBytes` (default `8 MiB`), and streaming + post-run `max_turns` and
  `max_cost_usd` caps, forwards `providerArgv: [inv.bin, ...inv.args]` into
  `parseProviderOutput` so custom-named `agy` aliases keep `agy` fail-closed
  locks, fails closed on `exitCode: null`/signal/abort/overflow, redacts
  `parsed.text`, `text`, `stdout`, `stderr`, and `error` via `redactOutbound`
  and `parsed.json`/`json` via `redactJsonLine` (preserving numeric `*_tokens`
  and valid JSON fields; `deniedActions` redacted by `parseProviderOutput`), and
  unconditionally unlinks `promptFileToCleanup` and releases the account lease
  in `finally` (forwarding redacted `reason` when `rateLimited`).

| Operation | Guard / invariant | Failure or refusal outcome |
|---|---|---|
| `buildChildEnv` | Dual allowlist + own-property scoping + forbidden guard | Strips ambient tokens, harness markers, gateway grants, cross-provider keys |
| `createIssueWorktree` | Exact `origin/<base>` SHA + pre-add hook validation + no reuse | Cuts fresh nonce branch; rolls back on `after_create` failure |
| `removeIssueWorktree` | `lstatSync` + `realpathSync` (incl. missing parent) + worktree list | Throws `unsafe_worktree_path`; always prunes valid targets |
| `classifyRunnerFailure` | Mechanical caps, abort/overflow, errnos, HTTP, signals | Deterministic `cap`, `outage` (`retryable`), or `code` |
| `runStageInWorktree` | Account lease + group-liveness kill + no `null->0` + full redaction | Enforces caps/signals; cleans prompt file + lease with reason in `finally` |

## Public contract

- `buildChildEnv({ baseEnv?, providerEnv?, readOnly?, providerName? }) -> Record<string, string>`
- `createIssueWorktree({ repoRoot, baseRef?, issueNumber, worktreeRoot?, hooks?, priorPrClosedOrMerged?, env?, gitExec?, spawnFn?, killFn?, hookTimeoutMs?, now?, nonceFn? }) -> Promise<{ worktreePath: string, branchName: string, baseSha: string, hookResult: { exitCode: number|null, exitSignal: string|null, timedOut: boolean, stalled: boolean, stderr: string }|null }>`
- `removeIssueWorktree({ repoRoot, worktreePath, worktreeRoot?, hooks?, env?, gitExec?, spawnFn?, killFn?, hookTimeoutMs? }) -> Promise<{ removed: boolean, pruned: boolean, worktreePath: string, hookResult: { exitCode: number|null, exitSignal: string|null, timedOut: boolean, stalled: boolean, stderr: string }|null }>`
- `classifyRunnerFailure({ exitCode?, exitSignal?, stderr?, error?, timedOut?, stalled?, aborted?, outputLimitExceeded?, capExceeded? }) -> { bucket: 'code'|'outage'|'cap', retryable: boolean, reason: string }`
- `runStageInWorktree({ stage, worktreePath, providerName, providerConfig, readOnly?, prompt, limits?, stateRoot?, env?, hooks?, modelOverride?, logFilePath?, signal?, spawnFn?, killFn?, accountAdapter?, now? }) -> Promise<{ ok: boolean, stage: string, provider: string, readOnly: boolean, exitCode: number|null, exitSignal: string|null, timedOut: boolean, stalled: boolean, aborted: boolean, outputLimitExceeded: boolean, capExceeded: string|null, durationMs: number, parsed: open object|null, text: string, json: open object|null, stdout: string, stderr: string, error: string|null, failure: { bucket: 'code'|'outage'|'cap', retryable: boolean, reason: string }|null, skippedCreditCount: number }>`

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:path`.
- Layer-0 state directory helper: `src/shared/state-dir.mjs` (`autopilotStateRoot`, `shortHash`).
- [Autopilot pluggable providers](./providers.prompt.md)
- [Autopilot account pool adapter](./account-pool-adapter.prompt.md)
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)

## Native runner safety

Use isolated linked Git worktrees rooted outside the operator checkout. Start from the trusted remote-tracking base commit. Keep an agent's environment free of inherited GitHub credentials and API keys and set `GH_CONFIG_DIR=/nonexistent`. Preserve provider-specific login directories. The runner disables Git transports for agent commands through their child environment. Hooks allow the local `file` transport for test repositories and block network transports through the same environment control. This is a best-effort guard for inherited subprocesses. The operator-side runner owns publication. For Codex only, forward a gateway grant supplied by the acquired account overlay. Exclude ambient grants and strip the grant from outbound diagnostics and output. Under `--no-pr`, suppress operator publication and GitHub writes while allowing the local stages.

Start children in their own process group on Linux and macOS. On exceeding a limit send TERM, then KILL to surviving members; finish process-group signaling and disarm the watchdog before reaping the group leader. Drain output pipes before returning. At the next run remove abandoned worktrees owned by the runner while preserving live workers and the user checkout. Do not require a non-POSIX shell.

## Native stage execution

- Reuse the bounded Rust process runner and optional account adapter. The normal login requires no pool. An explicitly configured pool cannot enable reset credits.
- If an injected effort option is rejected as unsupported by the CLI before it performs the stage, retry once without the injected option using the same stage time budget and account lease. Do not retry a cap, unrelated failure, or successful process.
- Accept a bounded regular JSON object written to an explicitly supplied stage output path in preference to stdout scraping. Use the redactor for structured output, diagnostics and persisted command/output records. Count stdout and stderr against a shared capture limit, and classify output overflow as a cap on either stream.
- When file handoff is enabled, give each attempt a fresh worktree-relative destination in `PDD_STAGE_OUT`. Clear that destination before launch, read only that attempt's bounded regular JSON object and remove the raw file after the process ends. Persist only redacted output in the bundle.
- Register scoped account secrets, including Codex gateway grants, before writing commands or collecting agent output. Log a warning when the runner retries after a provider rejects an injected reasoning effort setting.
- An explicit role command or shipped wrapper manages authentication itself. It uses no outer Autopilot account lease.

A local stacked Code Space worktree can specify the verified Prompt Space commit as its start point. Allocate its `pdd/code-N` branch with the same collision and cleanup behavior as issue branches. The original worktree operation still resolves its base from the trusted remote-tracking ref. Both use separate working directories and retain committed local topic refs after cleanup.

A suspended single-branch build may reopen its existing local issue branch in a new worktree, provided the branch still points to the verified Prompt Space commit. Compare the attached head again before executing Code Space. The numbered worktree path remains under the existing private worktree root and participates in ordinary cleanup.
