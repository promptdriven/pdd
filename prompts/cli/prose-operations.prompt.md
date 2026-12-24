# Prose operation discovery

Discovers every public operation name declared by a peer prompt so offline lint and preflight validate cross-prompt `Calls` references identically to the Prompt Interpreter.

If offline lint misses a peer prompt's operations or treats casual prose mentions as callable operations, broken cross-prompt calls slip through or healthy prompts fail locally. Matching the Prompt Interpreter's exact discovery rules keeps offline checks trustworthy with zero disk or network access.

**In short**
- Starts when offline lint or preflight resolves the operation names offered by a peer `.prompt.md` file.
- Limits: runs purely in memory with zero disk or network access, scanning only eligible level-two operation sections when no structured interface table is supplied.
- When it says no: when a peer declares no operations, it returns an empty list so downstream `Calls` validation refuses any call to a missing operation.

![Inputs, outputs and dependencies of cli/prose-operations](../../.pdd/cards/cli/prose-operations.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_plain_markdown_operations` | `{ prompt_text: text, parsed_interface? }` | `{ operations: text[] }` | — | — |
| `extract_interface_operations` | `{ prompt_text: text }` | `{ operations: text[] }` | — | — |
| `unfenced_prose` | `{ source: text }` | `{ prose: text }` | — | — |

## Dependencies

- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)

</details>

## Resolving a peer prompt with Tessa

Tessa writes a checkout prompt whose table calls `orders.place_order`. Offline preflight reads `orders.prompt.md` and passes its text and parsed interface table to `parse_plain_markdown_operations`. Because the parsed interface supplies non-empty entries `place_order` and `mark_ready`, the parser skips prose scanning altogether. It deduplicates the names while keeping their exact letter case and returns `["mark_ready", "place_order"]` sorted lexicographically. Preflight sees `place_order` in that set and accepts the call.

## Precedence and eligible prose forms

**When `parsed_interface` supplies a non-empty `entries` list, only its non-empty string `operation` values are returned and Markdown prose is never scanned.**

When no non-empty structured `entries` list is present, the parser strips leading frontmatter, embedded interface blocks, and fenced code blocks, then scans only level-two headings titled `Operations`, `Interface`, `API`, `Commands`, `Functions`, `Methods`, or `Handlers` (allowing an optional `Public` prefix and standard heading suffixes). Any H1 or H2 heading ends the active section, and metadata subtrees such as `Shared state`, `External ports`, and `Dependencies` are skipped through their heading depth.

Inside an active section, the parser collects five declaration forms:

- operation subheadings such as `` ### `op_name` ``
- operation bullet items
- first-column operation tables whose header names an operation, command, or endpoint column
- `Operations`, `Commands`, or `Exports` field lists including indented continuation bullets
- explicit inline signatures

It ignores ordinary links, casual prose mentions, `Calls` or port lines, reserved words, file suffixes, and dotted handle methods.

For example: if a prompt with no structured interface lists `` ### `create_ticket` `` under `## Public Operations` and mentions `notes.save()` in a paragraph under `## Notes`, the parser returns `["create_ticket"]` and ignores `notes.save()`.

### `parse_plain_markdown_operations`

**Returns the distinct, case-preserved, lexicographically sorted list of public operation names declared by one prompt, or an empty list when none exist.**

Downstream `Calls` validation treats an empty list as fail-closed, refusing any cross-prompt call whose target operation is missing from that set. Its scanning behavior remains unchanged; strict BOM/fence and interface-only rules apply only when invoked via `extract_interface_operations` or `unfenced_prose`.

### `extract_interface_operations`

**Scans only ATX level-two `## Interface` or `## Public Interface` headings (after stripping leading UTF-8 BOM, frontmatter, embedded interface blocks, and CommonMark fenced code blocks) and returns declared entries for referenced-contract-cap classification.**

- Closes any active `## Interface` section on the next H1 or H2 heading or `</details>` and skips ignored metadata subheadings, while descending into container subheadings (`### Operations`, `### Commands`, `### Controls`, `### Routes`, `### Triggers`) without counting an empty container subheading itself as an operation.
- Requires a Markdown table separator row (`| --- |`) immediately below the header row; skips metadata tables (`Field`, `Parameter`, `Argument`, `Input`, `Output`, `Error`, `Code`, `Exit code`, `Port`, `Resource`, `Call`, `Status`, `Flag`, `Option`, `Key`, `Property`, `Environment`, `Variable`, `Type`, `Return`, `Result`, `State`, `Header`, `Column`, `Example`, `Case`, `Scenario`, `Rule`, `Check`, `Constraint`, `Target`).
- Collects valid single-token operation cells from `Operation` (and other operation) tables; valid operation, non-placeholder backticked (including single-character root route `` `/` `` on `Route` tables, while rejecting punctuation placeholders like `-` or `?`), or short (1–4 word) alphanumeric non-header entries from `Command`, `Control`, `Route`, and `Trigger` tables; operation bullets (`` - `render` ``, `` - `render()` ``, or `- render()` with zero whitespace before `(` and a matching closing `)` followed by a declaration boundary); and operation subheadings (`` ### `render` `` or `### render()`). Ignores incidental prose mentions and prose parenthetical bullets such as `- retention (30 days) applies` or unclosed `- render(` inside `## Interface`.

### `unfenced_prose`

**Strips a leading UTF-8 BOM, leading YAML frontmatter, and CommonMark backtick or tilde fenced code blocks (ignoring backtick lines whose info string contains another backtick), returning the remaining prose lines joined by `\n`.**
