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
| `check_contract_cap` | `{ root: text, visible: text[], workspace, prompt }` | [LintFinding](../../contracts/lint-and-prove.md#lintfinding) | `referenced-contract-cap-exceeded` | `contract-markdown-sections.accounted_excerpt`, `fs.read` |

## External ports

- `fs.read`

## Dependencies

- [Markdown contract sections](contract-markdown-sections.prompt.md)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## Checking a prompt's contract footprint with Elena

Elena adds `#order` and `#orderrequest` links to `prompts/server/orders.prompt.md` and runs `pdd lint`. The cap checker reads only Git-visible, workspace-allowed regular files referenced from that prompt. Because both links target specific sections, it asks `contract-markdown-sections.accounted_excerpt` for the accounted excerpt of `contracts/orders.md` instead of charging the entire file. The total comes to `4,120` UTF-8 bytes, well within `65,536`, so the check passes cleanly.

## Discovery order and transitive byte accounting

**Each checkable prompt may pull in at most `65,536` UTF-8 bytes of referenced contract content, counted once per file across breadth-first transitive links.**

- Scope and safe reads: bypass `kind: native-only` prompts. Read only Git-visible, workspace-allowed, safe regular files; missing or unreadable targets add `0` bytes.
- Deterministic discovery order: discover direct references in fixed order — Markdown links, `$contract` pointers, explicit `contracts/...md#anchor` aliases, bare contract paths, and finally filename, stem, and PascalCase heading mentions matched against the sorted root `contracts/` index. Resolve relative links from the current file first, then from the repository root. Restrict JSON targets to `contracts/`; only explicit Markdown links pull in inline policy prompts.
- Section accounting and breadth-first closure: count cleaned Markdown and trimmed JSON bytes. A whole-file link always overrides section anchors for that same file; otherwise charge `accounted_excerpt` (including its unloaded-heading table of contents), falling back to the whole file whenever any selector misses (including when zero selectors match or when another link to the same file resolves). Narrow a PascalCase heading mention to that section only when the full file would exceed the remaining budget. Count each referenced file once, keep checking after one file overflows so all omitted paths are reported, and follow transitive links in breadth-first order only from accepted content (adding delta bytes when a nested anchored link brings in a new section of an already section-scoped file).
- Lightweight UI navigation edges: links to UI screen prompts (`.prompt.md` files referencing a `.ui.svg` under `## Appearance` or declaring `kind: screen` in frontmatter) are lightweight navigation edges, not inlined referenced contracts; they contribute `0` bytes to the caller's `65,536`-byte budget and are not transitively expanded into the caller's contract budget.

For example: if a checkable prompt links a `40,000`-byte contract whole-file plus a `30,000`-byte contract whole-file, total bytes reach `70,000` (over `65,536`), so the checker records the second file as omitted and returns `referenced-contract-cap-exceeded`.

### `check_contract_cap`

**Computes one prompt's referenced contract byte footprint using cached safe reads and returns `None` within `65,536` bytes or a `referenced-contract-cap-exceeded` finding when over budget.**

It says no when:

- total accounted UTF-8 bytes of referenced contract content exceed `65,536` → `referenced-contract-cap-exceeded` (reporting total bytes, omitted paths, and advice to link `#section` anchors or split oversized contracts)
