# Markdown contract sections

Indexes Markdown headings, matches GitHub-style `#section` anchors, builds smaller upload projections, and accounts for unloaded section bytes against the 64 KiB contract cap.

Loading full contract files for every prompt wastes the 64 KiB budget, while slicing sections carelessly can mis-nest a subsection under the wrong heading. Shared anchor and accounting rules keep local lint and hosted Prompt Interpreter uploads in exact agreement.

**In short**
- Starts when lint or upload preparation extracts linked `#section` ranges, calculates accounted contract bytes, builds an upload projection, or checks whether a prompt calls contract-section tools.
- Limits: ATX headings levels 1 to 6 with 0 to 3 leading spaces; up to 40 unloaded headings listed in the size-accounting table of contents; projections kept only when strictly smaller than the full file.
- When it fails: `extract` lists missed selectors in `unmatched`, and both `accounted_excerpt` and `project_contract` return empty whenever any selector misses so the caller keeps the full file.

![Inputs, outputs and dependencies of cli/contract-markdown-sections](../../.pdd/cards/cli/contract-markdown-sections.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `extract` | `{ text: text, selectors: text[], include_h1: bool }` | `{ text?: text, titles: text[], unmatched: text[] }` | — | — |
| `accounted_excerpt` | `{ text: text, path: text, selectors: text[] }` | `{ excerpt?: text }` | — | — |
| `project_contract` | `{ text: text, selectors: text[] }` | `{ projected?: text }` | — | — |
| `uses_section_tools` | `{ text: text }` | `{ uses_tools: bool }` | — | — |

## Dependencies

- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)

</details>

## One contract slice from start to end

Lena links `[SeatLease](../../contracts/accounts.md#seatlease)` from a prompt. The parser reads `accounts.md`, skips the `#` markers inside its Mermaid fence, and finds `### SeatLease` by its GitHub-style slug `seatlease`. `project_contract` keeps the document title `# Cloud accounts, seat leases, and agent wrappers` plus only the `SeatLease` section, shrinking a 9,989-byte file down to 1,140 bytes. Because every selector matched and the slice is smaller, upload uses the projection instead of the full file.

## How headings and anchors match

The parser reads ATX headings at levels 1 through 6 with 0 to 3 leading spaces, a space or tab after the opening `#` marks, and optional closing `#` marks. HTML-only anchors (such as `<a id="...">`) and setext (underlined) headings are not matched as heading selectors. **Headings inside backtick or tilde code fences are always ignored, and each section ends right before the next heading at the same or higher level.**

Files may start with a UTF-8 BOM and use LF, CRLF, or CR line endings. GitHub-style slugs keep Unicode letters, Unicode numbers, underscores, and hyphens, turn each space or tab into `-`, strip inline formatting, link labels, and HTML entities, and append incrementing numeric suffixes (`-1`, `-2`) for duplicate headings. Selectors are percent-decoded when valid and may start with `#`.

When matching a selector, check these four levels from top to bottom and take the first match:

1. Exact GitHub-style slug
2. Normalized heading title
3. Collapsed-hyphen form
4. Leading identifier token

`$contract` H3 JSON-record expansion stays a separate boundary, and repository path safety checks stay untouched.

For example: a contract contains two headings named `## Limits`. The first gets slug `limits` and the second gets slug `limits-1`, so `#limits-1` matches only the second section.

## Extracting, accounting, and projecting sections

### `extract`

Indexes one Markdown contract and returns `{ text?, titles, unmatched }` for the requested `selectors`. **When `selectors` is empty, `extract` returns empty text with no titles and no unmatched selectors.**

Matched sections come back in document order without duplicating nested subsections when both a parent and child are selected. When `include_h1` is `true`, the first H1 heading line is included before the first selected section that follows it (never placed above an earlier section).

For example: calling `extract` with `selectors: ["seatlease", "missing-anchor"]` returns the `SeatLease` body in `text`, `["SeatLease"]` in `titles`, and `["missing-anchor"]` in `unmatched`.

### `accounted_excerpt`

Builds the size-accounted excerpt for a contract path by combining extracted sections with the unloaded-section table of contents. **The unloaded table of contents counts against the 64 KiB cap, so local byte accounting includes it whenever any heading is left out.**

Whenever any selector misses (including when another selector in the same file matches), `accounted_excerpt` returns empty so callers fall back to the full file instead of silently counting a partial excerpt.

The table of contents lists up to `40` unloaded H2 headings (or H2 through H6 headings when the file has no H2 headings), showing each title, its UTF-8 byte length, and the remaining unloaded count if more than `40` exist. When every heading in the contract is loaded, the table of contents note is omitted.

For example: a contract has 45 H2 headings and a prompt links only 2 of them. `accounted_excerpt` lists the first 40 unloaded H2 headings with their byte lengths plus a remaining count of `3`. If a third selector is `#no-such-heading` or an HTML-only `<a id="alias"></a>`, `accounted_excerpt` returns empty.

### `project_contract`

Produces an outline-preserving upload slice for `selectors` so uploads send only needed sections. **It returns empty so the caller falls back to the full file whenever any selector misses or the projected UTF-8 byte length is not strictly smaller than the full file.**

- Emits matched sections in document order without repeating nested text and preserves a trailing LF when the source has one.
- When joining disjoint sections, inserts only the nearest omitted ancestor heading line needed to close any deeper open heading so a later section never nests under an unrelated earlier heading.
- Includes the first H1 heading line at most once before the first selected range that follows it.
- Callers keep the whole file without projecting when the file is pinned, when any unanchored link points to the file, or when any included prompt calls `contract.read_section` or `contract.list_sections`.

For example: a prompt links `### SeatLease` (under `## Records`) and `### LeaseRequest` (under `## Messages`) in a 9,989-byte contract. `project_contract` inserts `## Messages` before `### LeaseRequest` so it does not nest under `## Records`, and returns the smaller slice.

### `uses_section_tools`

Checks prompt text and returns `{ uses_tools: bool }` indicating whether the prompt invokes `contract.read_section` or `contract.list_sections`. **When `uses_tools` is `true`, upload keeps the entire referenced contract file so runtime section reads can see every heading.**

For example: a prompt whose text references `contract.read_section` returns `{ uses_tools: true }`, keeping the full contract available during hosted execution.
