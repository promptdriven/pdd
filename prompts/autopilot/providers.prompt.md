# Autopilot provider routing, ephemeral invocation, and file-based JSON handoff

Own `src/autopilot/providers.mjs`. It validates provider commands, selects role/reviewer providers (supporting cross-family review and single-CLI fresh-context `observe` review), builds headless ephemeral one-shot invocations (`claude -p --no-session-persistence`, `codex exec --ephemeral`, `agy`, `gemini -p`), and reads structured JSON results cleanly from stage `out.json` files (replacing brittle multi-CLI NDJSON stdout scrapers).

## Domain decisions

- **Role and reviewer selection (`selectReviewerProvider`, `resolveRoleProvider`).**
  - `resolveRoleProvider({ role, machineConfig, workflowConfig, availableProviders })` selects the configured CLI/model/effort for `intake`, `builder`, `reviewer`, or `fast` from `machine.json` when installed, falling back cleanly to `workflowConfig.providers`.
  - `selectReviewerProvider` prefers a different provider family than the builder whenever 2+ families are available. When only one family is available (or same-family is selected): allowed in `observe` mode with fresh blank context (`--ephemeral` / `--no-session-persistence`, `crossFamily: false`); in `auto` mode, cross-family is required by default (`require_cross_family_in_auto !== false`) and user-overridable.
- **Command validation (`assertValidProviderCommand`).** Rejects empty argv, control characters, invalid executables, and forbids `agy` from combining `--mode plan` with `--disable-slash-commands`.
- **Headless ephemeral invocation (`buildProviderInvocation`).** Injects `--model` (when configured and not already present), role `effort` flags (`-c model_reasoning_effort=<effort>` for `codex`, `--effort <effort>` for `claude`), `--add-dir <runDir>` for writable `codex` runs so artifacts in `<runDir>` are writable inside the sandbox, `--log-file` for `agy`, and ephemeral flags (`--no-session-persistence` for `claude`, `--ephemeral` for `codex`) on blind review / fresh-context runs when not already present. Supports `prompt_via: "stdin"` and `prompt_via: "file"` (`0o600` temp file with cleanup).
- **Clean file-based `out.json` handoff (`parseProviderOutput`).** Reads `outJsonPath` first if the agent wrote a valid JSON object there (Anthropic harness pattern). Otherwise falls back cleanly to parsing single/streamed JSON envelopes, the last fenced ```json``` block, or the last balanced `{...}` object in stdout (handling trailing prose cleanly). Detects `agy --mode plan has no effect` fail-closed. Fails closed on `denied_actions` whenever the process exits non-zero, reports an error frame, or fails to produce a non-empty structured JSON object; when a read-only sandbox soft-denies a tool call and the agent recovers cleanly (`exitCode === 0`, no error frame, non-empty structured JSON), records a warning and preserves `deniedActions` for audit while returning `ok: true`.

## Public contract

- Exports `assertValidProviderCommand`, `resolveRoleProvider`, `selectReviewerProvider`, `buildProviderInvocation`, `parseProviderOutput`, and `runProvider`.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md) and [Workflow loader](workflow-loader.prompt.md).
