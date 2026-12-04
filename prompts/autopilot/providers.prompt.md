# Autopilot pluggable CLI providers

Own `src/autopilot/providers.mjs`. It validates declarative provider CLI
commands, enforces cross-family reviewer selection, builds shell-free
invocations for stdin and file-based prompts, parses verified NDJSON and JSON
outputs across `agy`, `codex`, `claude`, `gemini`, and custom providers, and
executes providers with process-group cleanup and outbound secret redaction.

## Domain decisions

- **Command validation and `agy` flag lock (`assertValidProviderCommand`).**
  Rejects non-arrays, empty arrays, non-string entries, control characters
  (`0x00..0x1f`, `0x7f`), empty or whitespace-containing `argv[0]`, and
  `{prompt_file}` in `argv[0]`, while permitting `""` in `argv[1..]` (required
  for `gemini -p ""`). Unwraps leading `env` wrappers via shared `unwrapEnvArgv`
  from `workflow-loader.mjs` (chained `env`, long/short flags, `-S`/
  `--split-string` `<= 16` splits, `KEY=VALUE`, Windows/Unix basename stripping;
  mapping split-limit failures to `invalid_provider_command`). Whenever
  `providerName` or the unwrapped executable is `agy`, rejects `--mode plan`
  (`--mode` + `plan` or `--mode=plan`) combined with `--disable-slash-commands`
  (exact or `=...`) with coded error `forbidden_agy_flags`.
- **Kernel-enforced cross-family reviewer selection (`selectReviewerProvider`).**
  Accepts `providersConfig` as either `config.providers` or a full workflow
  config carrying own `providers` and optional top-level `mode` and
  `allow_same_family_in_observe`. Validates `mode` (`'observe'` or `'auto'`,
  default `'observe'`) and compares provider `family` case-insensitively. In
  `'auto'` mode, strictly refuses any same-family pairing with
  `cross_family_reviewer_required`, even when `allow_same_family_in_observe`
  is `true`. In `'observe'` mode, prefers an available cross-family provider
  when `providers.reviewer` is unset; permits a clean-context same-family
  session (`crossFamily: false`) only when `allow_same_family_in_observe` is
  `true` or when `providers.reviewer` is unset and only the builder provider is
  available. Explicit unavailable or unknown `providers.reviewer` throws
  `reviewer_unavailable`.
- **Shell-free invocation builder (`buildProviderInvocation`).** Selects
  `read_only_cmd` when `readOnly` is `true` and `cmd` otherwise, validates via
  `assertValidProviderCommand`, rejects non-string or empty/whitespace `prompt`
  (`empty_prompt`) so `agy` never enters interactive TUI, and validates
  `prompt_via` (`'stdin'` or `'file'`, default `'stdin'`). Splices validated
  `--model <model>` (rejecting control bytes, whitespace-only strings, or
  leading `-`, while permitting non-control runtime `modelOverride` whitespace
  safely under `shell: false`, unless `--model`/`-m` is already present) and
  validated `extraArgs` after the unwrapped executable (skipping any `env`
  wrapper `--`) and before any provider-owned `--` or trailing `"-"`
  (preserving `codex exec ... -`), and injects `--log-file <path>` only for
  `agy` unless already present. For `prompt_via: 'file'`, requires
  `{prompt_file}` in `argv[1..]`, writes the prompt with mode `0600`
  (`O_NOFOLLOW`, plus `O_EXCL` for generated temp paths), replaces
  `{prompt_file}` in `argv[1..]` without shell interpolation, and re-validates
  final `argv`, removing the temp file if post-validation throws.
- **Verified output parsing (`parseProviderOutput`).** Defaults `exitCode` to
  `0` only when `opts.exitCode === undefined`; explicit `null` or non-integer
  `exitCode` fails closed (`ok: false`, `status: 'error'`, redacted error).
  Parses NDJSON frames, single JSON objects, or plain text across `agy`
  (`init`, `step_update`, wrapped or direct `result`, snake_case `usage`,
  `num_turns`, non-empty `denied_actions` redacted via `redactJsonLine` and
  failing closed even on exit `0` + `SUCCESS`), `codex` (`thread.started`,
  `item.completed`, `turn.completed`, `turn.failed`/`error`), `claude`
  (`system/init`, `assistant`, `result`, `structured_output`, `total_cost_usd`),
  `gemini` (`init`, contiguous `delta: true` assistant reassembly,
  `result`/`stats`), and custom CLIs. Recognizes `agy` semantics by
  `providerName`, optional `providerExe`/`providerArgv` (forwarded by
  `runProvider` and `runStageInWorktree` via `env` unwrapping), or observed
  `agy` `event: 'init'`/`'step_update'` frames, so custom-named `agy` aliases
  enforce identical missing-`result` and `--mode plan has no effect` fail-closed
  locks. Fails closed (`ok: false`, `status: 'error'`, `json: null`, error
  `'malformed or truncated NDJSON stream'`) on truncated or malformed NDJSON/JSON
  streams: any recognized NDJSON stream with unparseable `{`/`[` lines, `agy`
  missing a `result` frame, unrecognized malformed/truncated JSON frames for
  `agy`, or single-line truncated `{...` JSON for any provider, never falling
  back `text` to raw `stdout.trim()` once NDJSON frames are recognized while
  preserving non-JSON diagnostic lines alongside complete streams and multi-line
  fenced/pretty-printed JSON in plain-text outputs. Scans `stderr` for
  `--mode plan has no effect`, appending a redacted warning and failing closed
  for `agy`. Extracts `json` from `structured_output`, direct custom JSON, or an
  O(N) string-aware balanced-brace scan of `text` (largest valid plain-object
  end offset; handles nested braces and inner fences; fails closed with `null`
  on any line-leading `"key":` JSON object starting after `lastClose`, on
  nested children inside unclosed JSON-looking outers checked across `firstLine`
  and `tail`, or when fallback hits truncation past `best.end`, while gating
  `firstLine` on `JSON_KEY_RE` so earlier `{}` cannot hide a later outer and
  preserving normal trailing prose/braces). Normalizes `usage` and redacts all
  `error`, `warnings`, and `deniedActions` via `redactOutbound`/`redactJsonLine`.
- **Bounded provider execution (`runProvider`).** Registers caller `opts.env`
  secrets via `registerEnvSecrets`, invokes with `shell: false`, never places
  secrets in `argv`, writes non-empty `stdinText` and closes stdin cleanly,
  tracks `exitCode`, `exitSignal`, `timedOut`, `aborted`, and
  `outputLimitExceeded` (never coercing `exitCode: null` to `0`), enforces
  `timeoutMs`, `signal`, and `maxBytes` with POSIX process-group liveness
  (`process.kill(-pid, 0)`) `SIGTERM` -> `graceMs` -> `SIGKILL` so stubborn
  grandchildren are killed and stuck stdio pipes cannot deadlock while prompt
  group exits never receive delayed `SIGKILL` (and mocked `spawnFn` without
  `killFn` never signals real OS groups), unlinks `promptFileToCleanup` in
  `finally`, and redacts `stderr`, `error`, and `warnings` via `redactOutbound`.

| Operation | Guard / invariant | Failure or refusal outcome |
|---|---|---|
| `assertValidProviderCommand` | Non-empty string argv + `env` unwrap + `agy` plan lock | Throws `invalid_provider_command` or `forbidden_agy_flags` |
| `selectReviewerProvider` | `auto` cross-family lock; `observe` clean-context fallback | Throws `cross_family_reviewer_required`, `reviewer_unavailable`, or `invalid_mode` |
| `buildProviderInvocation` | Non-empty prompt + post-executable splice + `0600` `{prompt_file}` | Throws `empty_prompt` or `invalid_provider_command`; cleans up temp file |
| `parseProviderOutput` | Strict `exitCode`, `denied_actions`, `--mode plan`, last-offset JSON | Returns `ok: false` with redacted `error` and `warnings` |
| `runProvider` | `shell: false` + group-liveness kill + no `null->0` + `finally` | Fails closed on signal/abort/overflow; removes `promptFileToCleanup` |

## Public contract

- `assertValidProviderCommand(providerName, argv) -> string[]`
- `selectReviewerProvider({ providersConfig, builderName?, mode?, availableProviders?, allowSameFamilyInObserve?, allow_same_family_in_observe? }) -> { reviewerName: string, provider: open object, crossFamily: boolean, reason: string }`
- `buildProviderInvocation({ providerName, providerConfig, readOnly?, prompt, promptFilePath?, modelOverride?, logFilePath?, extraArgs?, tempDir? }) -> { bin: string, args: string[], stdinText: string, promptFileToCleanup: string|null }`
- `parseProviderOutput({ providerName?, providerExe?, providerArgv?, stdout?, stderr?, exitCode? }) -> { ok: boolean, text: string, json: open object|null, status: string, conversationId: string|null, numTurns: number|null, usage: { input_tokens: number|null, output_tokens: number|null, thinking_tokens: number|null, cache_read_tokens: number|null, total_tokens: number|null, cost_usd: number|null }|null, deniedActions: array, warnings: string[], error: string|null }`
- `runProvider({ providerName, providerConfig, readOnly?, prompt, promptFilePath?, cwd?, env?, timeoutMs?, graceMs?, maxBytes?, logFilePath?, modelOverride?, extraArgs?, signal?, spawnFn?, killFn? }) -> Promise<{ ok: boolean, provider: string, family: string|null, exitCode: number|null, exitSignal: string|null, timedOut: boolean, aborted: boolean, outputLimitExceeded: boolean, durationMs: number, text: string, json: open object|null, status: string, conversationId: string|null, numTurns: number|null, usage: open object|null, deniedActions: array, warnings: string[], error: string|null, stdout: string, stderr: string }>`

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:os`, `node:path`.
- [Autopilot workflow and playbook loader](./workflow-loader.prompt.md)
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)

## Native next-generation invocation

- The Rust invocation accepts a role effort alongside its existing model override. Add Codex reasoning effort through `-c`, Claude and Antigravity through `--effort` (Claude maps `xhigh` to `high`). Preserve command-supplied values. Insert flags before a terminating stdin operand or argument separator.
- Read-only Claude and Codex calls add their blank-session option. Antigravity and Gemini start a fresh headless invocation without any resume selector. Refuse a read-only command that requests a previous session, including through arguments supplied by an account lease. The trusted custom CLI supplies its own read-only and fresh invocation.
- A configured reviewer wins in both modes, including when a different family is installed. If that reviewer is unavailable, refuse review. Without a reviewer choice, reuse the builder kind when available, or take the first available provider. Keep family information for display.
- Apply known flags by AI kind. Generic kinds supply their own flags. Keep the run bundle outside provider workspace access. A successful Antigravity result with structured JSON can recover from a soft tool denial. Keep the redacted denial and a warning for audit, and fail if the refusal invalidated plan mode or the provider reports a terminal error.

An AI kind owns its CLI argument conventions, fresh-session safeguards, and review family. A matching machine role may supply an executable command name or an absolute path, including a shipped wrapper. Replace the executable and preserve the kind's arguments. Codex belongs to OpenAI, Claude to Anthropic, and Antigravity and Gemini to Google. Generic providers keep their configured command and family. A wrapper is an explicit command choice and manages its own login.
