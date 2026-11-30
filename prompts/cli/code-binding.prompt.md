# Code target binding resolver

Own `src/core/code-binding.mjs`. Resolve language-agnostic target bindings for `pdd test --target code`, `pdd test --target both`, and `pdd test --blind-build` from root `pdd.json` and prompt Runtime interfaces through one unified schema.

## Domain decisions

- **One unified schema.** Root `pdd.json` binds entry prompts under `code.targets` (canonical) or `code.entries` (alias) using typed binding objects with `kind: "cli" | "http" | "mcp" | "door"`. Existing `code.commands` remains a backwards-compatible CLI shorthand alias (`string` or `string[]` mapped to `kind: "cli"`).
- **Precedence.**
  1. For a prompt with an embedded Runtime interface: an explicit `entry.implementation` on the matched entry decides its binding first. When `entry.implementation` is absent, `code.targets` then `code.entries` may supply an explicit typed binding; `code.commands` does not override an embedded Runtime interface.
  2. For a plain-Markdown prompt (no embedded Runtime interface): `code.targets`, then `code.entries`, then `code.commands`.
  3. Within a `pdd.json` map (`targets`, `entries`, or `commands`), exact `entry_path` keys win first; otherwise glob patterns (`*` within a path segment, `**` across segments, or `"*"` catch-all) match deterministically by longest literal prefix, then lexicographical pattern order.
- **No-shell security invariant.** Every command execution runs with `shell: false`. Reject command strings containing NUL (`\0`), newlines (`\r`, `\n`), quotes, escapes, globs, or shell metacharacters (`;`, `|`, `&`, `<`, `>`, `` ` ``, `$`, `\`, `'`, `"`, `(`, `)`, `{`, `}`, `*`, `?`, `[`, `]`), except literal `{port}` / `{PORT}` placeholders when `allowPortPlaceholder` is true (managed HTTP servers). Reject argv arrays that are empty or contain non-string, empty, NUL, newline, shell-metacharacter (`;`, `|`, `&`, `<`, `>`, `` ` ``, `$`), or non-placeholder brace tokens.
- **HTTP binding exclusivity.** An `http` binding must provide either `command` (managed server) or `url` (pre-running server), never both and never neither. `url` must parse as an `http:` or `https:` URL with no embedded credentials or control characters. Optional `ready` must start with `/` and contain no whitespace or control characters.
- **Future door recognition.** `kind: "door"` bindings validate cleanly with the same no-shell command rules so repositories can declare them ahead of door execution wiring.

## Public contract

- `SUPPORTED_TARGET_KINDS`: frozen array `['cli', 'http', 'mcp', 'door']`.
- `SUPPORTED_PORT_MODES`: frozen array `['sim', 'real']`.
- `validateCommandSpec(command, { allowPortPlaceholder = false } = {})` returns `{ ok: true, words: string[] }` or `{ ok: false, reason: string }`.
- `validateTargetUrl(rawUrl)` returns `{ ok: true, url: string }` or `{ ok: false, reason: string }`.
- `normalizeBindingSpec(raw, { defaultKind = null } = {})` returns `{ ok: true, binding }` or `{ ok: false, reason: string }`. Each normalized `binding` has `{ kind, command, url, ready, ready_timeout_ms, headers, tool, env, ports, timeout_ms }` with absent optional fields normalized to `null` (or `{}` for `env`/`headers`).
- `loadCodeConfig(source, visible)` reads `pdd.json` once through Git-visible `source` when present in `visible` and returns `{ present, valid, targets, entries, commands, error }`.
- `resolveCodeBinding({ entryPath, operation, prompt, entry, codeConfig })` returns `{ binding, source, error }`, where `source` is `'interface' | 'targets' | 'entries' | 'commands' | null`.

## Dependencies

- Read the [Prompting guide](../../skills/pdd/references/prompting.md) before changing this contract.
