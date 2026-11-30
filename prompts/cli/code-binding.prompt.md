# Code target binding resolver

Resolves language-agnostic target bindings for `pdd test --target code`, `pdd test --target both`, and `pdd test --blind-build` from root `pdd.json` and prompt Runtime interfaces through one unified schema. Enforces no-shell safety, deterministic glob matching, and target-kind validation across `cli`, `http`, `mcp`, and `door` bindings.

## Dependencies

- Read the [Prompting guide](../../skills/pdd/references/prompting.md) before changing this contract.

## Domain decisions

### Schema and precedence

```mermaid
flowchart TD
  S["Resolve entry"] --> I{"Embedded interface?"}
  I -- "Yes" --> E{"Explicit implementation?"}
  E -- "Yes" --> U["Use interface binding"]
  E -- "No" --> T["targets then entries"]
  I -- "No" --> P["targets, entries, then commands"]
  T --> M["Exact key, else best glob"]
  P --> M
```

- Root `pdd.json` binds prompts under `code.targets` (canonical) or `code.entries` (alias) using typed objects (`kind` in `SUPPORTED_TARGET_KINDS`), while `code.commands` remains a CLI shorthand alias (`string` or `string[]` mapped to `kind: "cli"`).
- Embedded Runtime interface: explicit `entry.implementation` wins first, then `code.targets`, then `code.entries`; `code.commands` never overrides an embedded interface. Plain-Markdown prompts check `code.targets`, `code.entries`, then `code.commands`.
- Within any map (`targets`, `entries`, `commands`), exact `entry_path` keys win first; otherwise globs (`*` within a segment, `**` across segments, or `"*"` catch-all) match by longest literal prefix, then lexicographical pattern order.

### No-shell safety and target validation

- Every command runs with `shell: false`.
- Reject command strings with NUL (`\0`), newlines (`\r`, `\n`), quotes, escapes, globs, or shell metacharacters (`;`, `|`, `&`, `<`, `>`, `` ` ``, `$`, `\`, `'`, `"`, `(`, `)`, `{`, `}`, `*`, `?`, `[`, `]`), except `{port}`/`{PORT}` when `allowPortPlaceholder` is `true` (managed HTTP servers).
- Reject argv arrays that are empty or contain non-string, empty, NUL, newline, shell-metacharacter (`;`, `|`, `&`, `<`, `>`, `` ` ``, `$`), or non-placeholder brace tokens.
- **HTTP exclusivity:** `http` bindings require either `command` (managed server) or `url` (pre-running server), never both or neither. `url` must parse as `http:` or `https:` without embedded credentials or control characters; optional `ready` starts with `/` with no whitespace or control characters.
- `kind: "door"` bindings validate under the same no-shell rules so repositories can declare them ahead of door execution wiring.
- Normalized `binding` fields: `kind` (required); `command`, `url`, `ready`, `ready_timeout_ms`, `tool`, `ports`, `timeout_ms` (`null` when absent); `headers`, `env` (`{}` when absent).

## Operations

Owned module: `src/core/code-binding.mjs`. Exports frozen `SUPPORTED_TARGET_KINDS` (`['cli', 'http', 'mcp', 'door']`) and `SUPPORTED_PORT_MODES` (`['sim', 'real']`).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `validateCommandSpec` | `command`, `{ allowPortPlaceholder=false }={}` | `{ ok: true, words }` or `{ ok: false, reason }` | None | None |
| `validateTargetUrl` | `rawUrl` | `{ ok: true, url }` or `{ ok: false, reason }` | None | None |
| `normalizeBindingSpec` | `raw`, `{ defaultKind=null }={}` | `{ ok: true, binding }` or `{ ok: false, reason }` | None | None |
| `loadCodeConfig` | `source`, `visible` | `{ present, valid, targets, entries, commands, error }` | None | None |
| `resolveCodeBinding` | `{ entryPath, operation, prompt, entry, codeConfig }` | `{ binding, source, error }` | None | None |

- `loadCodeConfig` reads `pdd.json` once via Git-visible `source` when present in `visible`. `resolveCodeBinding` sets `source` to `'interface'`, `'targets'`, `'entries'`, `'commands'`, or `null`.
