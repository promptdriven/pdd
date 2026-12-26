# Referenced contract cap

Enforces the 65,536-byte per-prompt referenced contract budget offline during lint and test preflight so oversized contract closures fail before any model call.

Unbounded contract links bloat every Prompt Interpreter turn, slow down tests, and hide which records a module actually relies on. Measuring referenced bytes offline stops oversized contracts locally before any network request or model call begins.

**In short**
- Starts when offline lint or test preflight checks the referenced contract closure of a checkable prompt. Offline lint includes standalone prompts.
- Limits: at most `65,536` UTF-8 bytes (`64 KiB`, inclusive) per checkable prompt; `kind: native-only` prompts bypass this check.
- When it says no: it returns a `referenced-contract-cap-exceeded` finding reporting total bytes, omitted paths, and guidance to link `#section` anchors or split oversized contracts.

![Inputs, outputs and dependencies of cli/referenced-contract-cap](../../.pdd/cards/cli/referenced-contract-cap.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `check_contract_cap` | `{ root: text, visible: text[], workspace, prompt, cap_bytes?: int }` | `{ ok: bool, total_bytes: int, loaded: text[], omitted: text[], finding?: LintFinding }` | `referenced-contract-cap-exceeded` | `contract-markdown-sections.accounted_excerpt`, `fs.read` |
| `is_inline_policy_prompt` | `{ text: text }` | `{ inline_policy: bool }` | — | — |

## External ports

- `fs.read` — takes `{ path }` (repo-relative file path) and returns `{ content }` (or `{ text }`, or `null` when absent)

## Dependencies

- [Markdown contract sections](contract-markdown-sections.prompt.md)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## Checking a prompt's contract footprint with Elena

Elena adds `#order` and `#orderrequest` links to `prompts/server/orders.prompt.md` and runs `pdd lint`. The cap checker reads only Git-visible, workspace-allowed regular files referenced from that prompt. Because both links target specific sections, it asks `contract-markdown-sections.accounted_excerpt` for the accounted excerpt of `contracts/orders.md` instead of charging the entire file. The total comes to `4,120` UTF-8 bytes, well within `65,536`, so the check passes cleanly.

## Discovery order and transitive byte accounting

**Each checkable prompt may pull in at most `65,536` UTF-8 bytes of referenced contract content (or `cap_bytes` when explicitly supplied), counted once per file across breadth-first transitive links.**

- Scope and safe reads: bypass `kind: native-only` caller prompts. Read only Git-visible, workspace-allowed, safe regular files; missing or unreadable targets add `0` bytes.
- Deterministic discovery order: discover direct references in fixed order — Markdown links, `$contract` pointers, explicit `contracts/...md#anchor` aliases, bare contract paths, and finally filename, stem, and PascalCase heading mentions matched against the sorted root `contracts/` index. Resolve relative links from the current file first, then from the repository root. Restrict JSON targets to `contracts/`; only explicit Markdown links pull in inline policy prompts.
- Section accounting and breadth-first closure: count cleaned Markdown and trimmed JSON bytes. A whole-file link always overrides section anchors for that same file; otherwise charge `accounted_excerpt` (including its unloaded-heading table of contents), falling back to the whole file whenever any selector misses (including when zero selectors match or when another link to the same file resolves). Narrow a PascalCase heading mention to that section only when the full file would exceed the remaining budget. Count each referenced file once, keep checking after one file overflows so all omitted paths are reported, and follow transitive links in breadth-first order only from accepted content (adding delta bytes when a nested anchored link brings in a new section of an already section-scoped file).
- Lightweight UI navigation edges: links to UI screen prompts (`.prompt.md` files referencing a `.ui.svg` under `## Appearance` or declaring `kind: screen` in frontmatter, when not `kind: native-only`) are lightweight navigation edges, not inlined referenced contracts; they contribute `0` bytes to the caller's `65,536`-byte budget and are not transitively expanded into the caller's contract budget.
- Inline policy vs executable linked prompts: an explicitly linked `.prompt.md` that is not a navigation screen contributes `0` bytes (and is not transitively expanded) only when it is classified as executable (`inline_policy: false`). Any linked `.prompt.md` classified as an inline policy prompt (`inline_policy: true`) is counted toward the byte budget and its transitive links are followed in breadth-first order.

For example: if a checkable prompt links a `40,000`-byte contract whole-file plus a `30,000`-byte contract whole-file, total bytes reach `70,000` (over `65,536`), so the checker records the second file as omitted and returns `referenced-contract-cap-exceeded`.

## Classifying linked prompts as inline policy or executable

**A plain prose Markdown table starting with `| Operation |`, `| Command |`, `| Control |`, `| Route |`, or `| Trigger |` outside a level-two `## Interface` or `## Public Interface` heading never exempts a linked `.prompt.md` from the contract cap.**

A linked `.prompt.md` is executable (`inline_policy: false`) only when at least one of these rules matches:

1. Its structured `<pdd-interface>` tag or fenced `Runtime interface` JSON block parses with a non-empty `entries` array.
2. Outside leading YAML frontmatter, stripped interface blocks, and CommonMark fenced code blocks (backtick or tilde fences of 3+ characters), it contains:
   - a complete ATX level-two executable heading whose exact title (after optional `Public ` prefix and optional closing `#` marks) is `Operations`, `Operations and ports`, `Operations & ports`, `Commands`, `Controls`, `Routes`, `Triggers`, `Port bindings`, `External ports`, `Screen state`, or `Shared state` (never policy headings with extra suffix words such as `## Operation ordering` or `## Command history`),
   - an operation subheading `` ### `op_name` `` (lowercase identifier with letters, digits, underscores, or hyphens),
   - an input bullet `- **Input...**` or `- **Required input...**`,
   - a leading `Own <path>` ownership line, or
   - a `<summary>Inputs, outputs &amp; dependencies</summary>` summary tag.
3. Outside leading YAML frontmatter, stripped interface blocks, and CommonMark fenced code blocks, it contains an ATX level-two heading (never a setext heading) whose exact title (after removing optional closing `#` marks) is `Interface` or `Public Interface` (case-insensitive; never `Interfaces` or a compound title), and inside that section—before the next H1 or H2 heading or `</details>` and outside ignored metadata subheadings (while still descending into container subheadings `### Operations`, `### Commands`, `### Controls`, `### Routes`, or `### Triggers` without treating those empty container headings as operations)—it declares at least one valid entry via:
   - a Markdown table with a non-metadata header row (excluding metadata headers such as `Field`, `Parameter`, `Argument`, `Input`, `Output`, `Error`, `Code`, `Exit code`, `Port`, `Resource`, `Call`, `Status`, `Flag`, `Option`, `Key`, `Property`, `Environment`, `Variable`, `Type`, `Return`, `Result`, `State`, `Header`, `Column`, `Example`, `Case`, `Scenario`, `Rule`, `Check`, `Constraint`, or `Target`), immediately followed by a Markdown separator row (`| --- |`), and at least one valid data row: for `Operation` (and other operation tables), a single valid operation identifier (plain or backticked, never multi-word prose or a reserved header word); for `Command`, `Control`, `Route`, or `Trigger` tables under `## Interface`, a valid operation identifier, a non-placeholder backticked command/route entry (including single-character root route `` `/` `` on `Route` tables, or multi-word entries such as `` `pdd lint` `` or `` `GET /items` ``, while rejecting punctuation placeholders like `-`, `—`, or `?`), or a short 1–4 word non-header label containing at least one alphanumeric character (or `/` on `Route` tables) using letters, digits, `_`, `-`, `/`, or `:`,
   - an operation bullet such as `` - `render` ``, `` - `render()` ``, or `- render()` (where an unbackticked call bullet requires `(` immediately after the name with zero whitespace before `(`, a matching closing `)` on the line, and a declaration boundary after `)`), or
   - an operation subheading such as `` ### `render` `` or `### render()`.

When none of those rules match, the linked `.prompt.md` is an inline policy prompt (`inline_policy: true`). In particular, all of these stay `inline_policy: true`:

- a `| Operation |` (or `| Command |`, `| Control |`, `| Route |`, `| Trigger |`) table placed under a prose heading such as `### Track 5c immutable profile binding` or `## Policy`,
- policy headings with extra suffix words such as `## Operation ordering` or `## Command history`,
- an empty `## Interface` heading, an empty `### Controls` / `### Routes` subheading inside `## Interface`, or a `## Interface` section followed by `## Policy` where the table lives under `## Policy`,
- a `## Interface` table missing its separator row, having zero valid operation rows, using a metadata header like `| Field |`, containing a multi-word first cell in an `Operation` table, or containing only punctuation placeholders like `-` or `?`,
- prose or malformed bullets inside `## Interface` (for example `` Operation `render` must retain the policy. ``, `- retention (30 days) applies`, or unclosed `- render(`), and
- any heading, table, bullet, or summary tag that appears only inside a fenced code block.

For example: if a `kind: native-only` prompt `prompts/store.prompt.md` has no `## Interface` or `## Operations` heading, places a `| Operation | Durable commit order |` table under `### Profile binding`, and links to `prompts/lease.prompt.md#lease-rules`, `is_inline_policy_prompt` returns `inline_policy: true`, so `check_contract_cap` counts `prompts/store.prompt.md` and follows its transitive link to `prompts/lease.prompt.md`.

### `check_contract_cap`

**Computes one prompt's referenced contract byte footprint using cached safe reads and returns `ok: true` with `finding: null` within budget (`cap_bytes`, default `65,536`) or `ok: false` with a `referenced-contract-cap-exceeded` finding when over budget.**

It says no when:

- total accounted UTF-8 bytes of referenced contract content exceed the budget (`65,536` by default, or `cap_bytes` when provided) → `referenced-contract-cap-exceeded` (reporting total bytes, omitted paths, and advice to link `#section` anchors or split oversized contracts)

### `is_inline_policy_prompt`

**Evaluates one linked `.prompt.md` document's text and returns `{ inline_policy: true }` when it must be counted as an inline policy contract or `{ inline_policy: false }` when it is an executable prompt.**
