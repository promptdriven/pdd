# Code target binding resolver

Resolves language-agnostic `cli`, `http`, `mcp`, and `door` target bindings from root `pdd.json` (`code.targets`, `code.entries`, `code.commands`) and prompt metadata while enforcing a strict no-shell command rule.

Running target commands through a shell lets shell characters inject unintended commands, and ambiguous lookup order makes tests hit the wrong target. Strict command checks, HTTP exclusivity, and deterministic precedence keep local code testing safe and predictable.

**In short**
- Starts when `pdd test --target code` or blind build resolves how to invoke a module's real code.
- Limits: supports 4 target kinds (`cli`, `http`, `mcp`, `door`), 2 port modes (`sim`, `real`), and zero shell execution (`shell: false`).
- When it says no: shell metacharacters, URL credentials, ambiguous HTTP targets, or malformed `pdd.json` bindings fail closed with a descriptive `reason` or `error`.

![Inputs, outputs and dependencies of cli/code-binding](../../.pdd/cards/cli/code-binding.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_command_spec` | `{ command, allow_port_placeholder: bool }` | `{ ok: bool, words?: text[], reason? }` | — | — |
| `validate_target_url` | `{ raw_url: text }` | `{ ok: bool, url?: text, reason? }` | — | — |
| `normalize_binding_spec` | `{ raw, default_kind? }` | `{ ok: bool, binding?, reason? }` | — | — |
| `load_code_config` | `{ visible: text[] }` | `{ present: bool, valid: bool, targets, entries, commands, error? }` | — | `fs.read` |
| `resolve_code_binding` | `{ entry_path: text, operation: text, prompt, entry?, code_config }` | `{ binding?, source?, error? }` | — | — |

## External ports

- `fs.read`

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [CliConfig](../../contracts/cli.md#cliconfig)

</details>

## One target lookup with Luca

Luca adds a managed HTTP target for `prompts/orders.prompt.md` under `code.targets` in `pdd.json` with `command: ["node", "server.mjs", "--port", "{port}"]` and `ready: "/health"`. When `pdd test --target code` starts, PDD loads `pdd.json` and resolves the entry path against `code.targets`. It checks that the command words contain no shell characters and allows `{port}` because it is a managed HTTP binding. It normalizes absent optional fields to `null` and `env`/`headers` to `{}`, then returns the clean binding with `source: "targets"`.

## Checking commands, URLs, and bindings

### `validate_command_spec`

Validates a raw command array or string and splits it into safe argument `words` for `shell: false` execution.

**Every command runs with `shell: false`, so NUL bytes, newlines, quotes, escapes, globs, and shell metacharacters are always rejected.**

Forbidden metacharacters are `;`, `|`, `&`, `<`, `>`, `` ` ``, `$`, `\`, `'`, `"`, `(`, `)`, `{`, `}`, `*`, `?`, `[`, and `]`. Literal `{port}` and `{PORT}` placeholders are permitted only when `allow_port_placeholder` is `true` on managed HTTP bindings.

For example: `["node", "server.mjs", "--port", "{port}"]` returns `ok: true` when `allow_port_placeholder` is `true`, and `ok: false` with a `reason` when `allow_port_placeholder` is `false` or when a word contains `;`.

### `validate_target_url`

Validates a pre-running HTTP target URL and returns `{ ok, url?, reason? }`.

**Only `http:` or `https:` URLs without embedded credentials or control characters are accepted.**

For example: `http://user:pass@127.0.0.1:8080` returns `ok: false` because embedded URL credentials are forbidden, while `http://127.0.0.1:8080` returns `ok: true`.

### `normalize_binding_spec`

Validates and normalizes one raw binding into the unified schema supporting `kind` in `cli`, `http`, `mcp`, or `door` and port modes in `sim` or `real`.

**Every `http` binding must specify either `command` (managed loopback server) or `url` (pre-running server), never both and never neither.**

Absent optional fields (`command`, `url`, `ready`, `ready_timeout_ms`, `tool`, `ports`, `timeout_ms`) normalize to `null`, while `env` and `headers` normalize to `{}`. Any optional `ready` path must begin with `/` and contain no whitespace or control characters.

For example: an `http` binding that provides both `command` and `url`, or sets `ready: "health"` without a leading `/`, returns `ok: false` with a `reason`.

## Loading config and resolving precedence

### `load_code_config`

Reads root `pdd.json` from `visible` repository files and extracts `code.targets` (canonical), `code.entries` (alias), and `code.commands` (CLI string or argv shorthand).

**A malformed root `pdd.json` fails closed with `valid: false` and a descriptive `error` instead of falling back to an empty config.**

For example: a repo without `pdd.json` returns `present: false` and `valid: true`, while a repo with invalid JSON in `pdd.json` returns `present: true`, `valid: false`, and an `error`.

### `resolve_code_binding`

Selects and normalizes the target binding and its provenance (`interface`, `targets`, `entries`, `commands`, or `null`) for one scenario step.

**Declared prompt implementations win first, followed by `code.targets`, `code.entries`, and `code.commands`, and exact paths always beat globs.**

Read lookup precedence from top to bottom:

| # | Prompt shape | Lookup order |
|---|---|---|
| 1 | Prompt declares an explicit `entry.implementation` | Prompt implementation (`source: "interface"`), else explicit typed binding from `code.targets`, then `code.entries` (`code.commands` never overrides a declared prompt implementation) |
| 2 | Plain-Markdown prompt without an explicit implementation block | `code.targets`, then `code.entries`, then `code.commands` |

Within any map, an exact `entry_path` key wins first; otherwise globs (`*`, `**`) match by longest literal prefix, breaking ties by lexicographic pattern order. Any malformed binding fails closed with a descriptive `error`.

For example: `code.targets` has both `prompts/**/*.prompt.md` and `prompts/orders/*.prompt.md` for `prompts/orders/place.prompt.md`; the longer literal prefix `prompts/orders/` wins.
