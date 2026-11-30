# Autopilot pluggable CLI providers

Validates declarative provider CLI commands, enforces cross-family reviewer selection, builds shell-free invocations for stdin and file-based prompts, parses verified NDJSON and JSON outputs across `agy`, `codex`, `claude`, `gemini`, and custom CLIs, and supervises bounded execution with process-group cleanup and outbound secret redaction.

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:os`, `node:path`.
- [Autopilot workflow and playbook loader](./workflow-loader.prompt.md) — supplies `unwrapEnvArgv`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `registerEnvSecrets`, `redactOutbound`, and `redactJsonLine`.

## Domain decisions

The rules below reference inputs passed to `assertValidProviderCommand`, `selectReviewerProvider`, `buildProviderInvocation`, `parseProviderOutput`, and `runProvider`.

```mermaid
flowchart TD
    Cmd["Validate provider argv and unwrap env"] --> Mode{"Select reviewer or build invocation"}
    Mode -->|"Reviewer"| Cross{"Auto mode or cross-family available"}
    Cross -->|"Auto same-family"| FailCross["Throw cross_family_reviewer_required"]
    Cross -->|"Valid"| Pick["Return reviewer provider and crossFamily flag"]
    Mode -->|"Run"| Inv["Splice model, extraArgs, log file, or 0600 prompt file"]
    Inv --> Exec["Spawn shell-free with timeout, signal, and maxBytes"]
    Exec --> Parse["Parse NDJSON, JSON, or text fail-closed and redact"]
    Exec -.->|"Finally"| Clean["Kill process group if live and unlink temp prompt file"]
```

### Command validation and `agy` flag lock (`assertValidProviderCommand`)

- Reject non-arrays, empty arrays, non-string entries, control bytes (`0x00`–`0x1f`, `0x7f`), empty or whitespace-containing `argv[0]`, and `{prompt_file}` in `argv[0]`, while permitting `""` in `argv[1..]` (needed for `gemini -p ""`).
- Unwrap leading `env` wrappers via `unwrapEnvArgv` (chained `env`, long/short flags, `-S`/`--split-string` up to `16` splits, `KEY=VALUE`, Windows/Unix basename stripping; map split-limit errors to `invalid_provider_command`).
- Whenever `providerName` or the unwrapped executable is `agy`, reject `--mode plan` (`--mode` + `plan` or `--mode=plan`) combined with `--disable-slash-commands` (exact or `=...`) with coded error `forbidden_agy_flags`.

### Cross-family reviewer selection (`selectReviewerProvider`)

- Accept `providersConfig` as either `config.providers` or a full workflow config carrying own `providers`, optional `mode` (`"observe"` or `"auto"`, default `"observe"`, else `invalid_mode`), and `allow_same_family_in_observe`. Compare provider `family` case-insensitively.
- **In `auto` mode:** Strictly refuse any same-family pairing with `cross_family_reviewer_required`, even if `allow_same_family_in_observe` is `true`.
- **In `observe` mode:** Prefer an available cross-family provider when `providers.reviewer` is unset; allow a clean-context same-family session (`crossFamily: false`) only when `allow_same_family_in_observe` is `true` or when `providers.reviewer` is unset and only the builder provider is available.
- Throw `reviewer_unavailable` if an explicit `providers.reviewer` is unknown or unavailable.

### Shell-free invocation builder (`buildProviderInvocation`)

- Pick `read_only_cmd` when `readOnly` is `true` and `cmd` otherwise, validate via `assertValidProviderCommand`, reject non-string or blank `prompt` (`empty_prompt`) so `agy` never enters interactive TUI, and validate `prompt_via` (`"stdin"` or `"file"`, default `"stdin"`).
- Splice validated `--model <model>` (unless `--model`/`-m` is already present) and validated `extraArgs` after the unwrapped executable (past any `env` `--`) and before any provider `--` or trailing `"-"` (preserving `codex exec ... -`).
  - Reject control bytes, blank strings, or leading `-` in `--model`, while safely allowing non-control runtime `modelOverride` whitespace under `shell: false`.
- Inject `--log-file <path>` only for `agy` unless already present.
- For `prompt_via: "file"`, require `{prompt_file}` in `argv[1..]`, write the prompt with mode `0600` (`O_NOFOLLOW`, plus `O_EXCL` for generated temp paths), substitute `{prompt_file}` without shell interpolation, re-validate final `argv`, and unlink the temp file if post-validation throws.

### Verified output parsing (`parseProviderOutput`)

- Default `exitCode` to `0` only when omitted; explicit `null` or non-integer `exitCode` fails closed (`ok: false`, `status: "error"`, redacted error).
- Recognize `agy` semantics via `providerName`, optional `providerExe`/`providerArgv` (forwarded via `env` unwrapping), or observed `agy` `event: "init"`/`"step_update"` frames so custom-named `agy` aliases keep identical fail-closed locks.
- Parse NDJSON frames, single JSON objects, or plain text across providers:
  - `agy`: `init`, `step_update`, wrapped or direct `result`, snake_case `usage`, `num_turns`; non-empty `denied_actions` redact via `redactJsonLine` and fail closed even on exit `0` + `SUCCESS`.
  - `codex`: `thread.started`, `item.completed`, `turn.completed`, `turn.failed`/`error`.
  - `claude`: `system/init`, `assistant`, `result`, `structured_output`, `total_cost_usd`.
  - `gemini`: `init`, contiguous `delta: true` assistant reassembly, `result`/`stats`.
- Fail closed (`ok: false`, `status: "error"`, `json: null`, error `"malformed or truncated NDJSON stream"`) on unparseable `{`/`[` lines in recognized NDJSON streams, missing `agy` `result` frames, malformed `agy` JSON frames, or single-line truncated `{...` JSON for any provider.
  - Never fall back `text` to raw trimmed `stdout` once NDJSON frames are recognized, while preserving non-JSON diagnostic lines and multi-line fenced/pretty JSON in plain-text outputs.
- Scan `stderr` for `--mode plan has no effect`, appending a redacted warning and failing closed for `agy`.
- Extract `json` from `structured_output`, direct custom JSON, or an O(N) string-aware balanced-brace scan of `text` (largest valid plain-object end offset; handles nested braces and inner fences while preserving trailing prose).
  - Fail closed with `json: null` on line-leading `"key":` JSON after `lastClose`, nested children inside unclosed JSON-looking outers across `firstLine` and `tail` (with `firstLine` gated on `JSON_KEY_RE`), or fallback truncation past `best.end`.
- Normalize `usage` and redact all `error`, `warnings`, and `deniedActions` via `redactOutbound` and `redactJsonLine`.

### Bounded provider execution (`runProvider`)

- Register `opts.env` secrets via `registerEnvSecrets`, spawn with `shell: false` (never placing secrets in `argv`), write non-empty `stdinText` and close stdin cleanly, and track `exitCode`, `exitSignal`, `timedOut`, `aborted`, and `outputLimitExceeded` without coercing `exitCode: null` to `0`.
- Enforce `timeoutMs`, `signal`, and `maxBytes` via POSIX process-group liveness (`process.kill(-pid, 0)`) `SIGTERM` -> `graceMs` -> `SIGKILL` so stubborn grandchildren die and stuck pipes cannot deadlock while exited groups never receive delayed `SIGKILL` (and mocked `spawnFn` without `killFn` never signals real OS groups).
- Unlink `promptFileToCleanup` in `finally` and redact `stderr`, `error`, and `warnings` via `redactOutbound`.

## Operations

Export `assertValidProviderCommand`, `selectReviewerProvider`, `buildProviderInvocation`, `parseProviderOutput`, and `runProvider` from `src/autopilot/providers.mjs`.

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `assertValidProviderCommand` | `providerName` (text), `argv` (list of text) | Validated `argv` | `unwrapEnvArgv` | `invalid_provider_command`, `forbidden_agy_flags` |
| `selectReviewerProvider` | `{providersConfig, builderName?, mode?, availableProviders?, allowSameFamilyInObserve?, allow_same_family_in_observe?}` | `{reviewerName, provider, crossFamily, reason}` | None | `cross_family_reviewer_required`, `reviewer_unavailable`, `invalid_mode` |
| `buildProviderInvocation` | `{providerName, providerConfig, readOnly?, prompt, promptFilePath?, modelOverride?, logFilePath?, extraArgs?, tempDir?}` | `{bin, args, stdinText, promptFileToCleanup}` | `unwrapEnvArgv` | `empty_prompt`, `invalid_provider_command`, `forbidden_agy_flags` |
| `parseProviderOutput` | `{providerName?, providerExe?, providerArgv?, stdout?, stderr?, exitCode?}` | `{ok, text, json, status, conversationId, numTurns, usage, deniedActions, warnings, error}` | `redactOutbound`, `redactJsonLine` | None |
| `runProvider` | `{providerName, providerConfig, readOnly?, prompt, promptFilePath?, cwd?, env?, timeoutMs?, graceMs?, maxBytes?, logFilePath?, modelOverride?, extraArgs?, signal?, spawnFn?, killFn?}` | Promise of `{ok, provider, family, exitCode, exitSignal, timedOut, aborted, outputLimitExceeded, durationMs, text, json, status, conversationId, numTurns, usage, deniedActions, warnings, error, stdout, stderr}` | `registerEnvSecrets`, `redactOutbound`, `redactJsonLine` | None |
