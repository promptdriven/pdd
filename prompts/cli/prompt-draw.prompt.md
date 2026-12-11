# Deterministic prompt card renderer

Reads each prompt's collapsed inputs, outputs, and dependencies block offline and renders a byte-for-byte deterministic `<stem>.prompt.svg` card with zero AI calls and zero external binaries.

Reviewers inspect module boundaries far faster as a visual card than as a wall of Markdown, and Git diffs stay quiet only when identical prompts render identical bytes on every operating system. Self-validating geometry and fail-closed checks guarantee no overflowing card overwrites disk and no stale or orphan card passes `--check`.

**In short**
- Starts when a person or check runs `pdd draw` or `pdd draw --check` on prompt files or folders.
- Limits: cards are `920` px wide, WCAG text contrast is at least `4.5` in both light and dark themes, and zero AI, network, or browser calls occur.
- When it says no: missing paths, output collisions, malformed `<details>` blocks, or layout problems fail closed without overwriting disk; `--check` exits `1` on stale, missing, orphan, or failed cards.

![Inputs, outputs and dependencies of cli/prompt-draw](prompt-draw.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `load_prompt` | `{ path: text }` | `{ outcome: "loaded" \| "skip", model?, reason? }` | `not_prompt_file`, `unclosed_details`, `duplicate_details`, `io_error` | `fs.read` |
| `render_model` | `{ model, theme: "auto" \| "light" \| "dark" }` | [PromptCardSvg](../../contracts/lint-and-prove.md#promptcardsvg) | `layout_problem` | — |
| `draw_paths_in` | `{ cwd, paths: text[], check: bool, theme, out_dir? }` | `{ ok, cards, skipped, written, unchanged, fresh, stale, missing, orphan, failed }` | `path_not_found`, `output_collision`, `io_error` | `fs.walk`, `fs.read`, `fs.write` |
| `collect_prompts_in` | `{ cwd, paths: text[] }` | `{ prompts: text[], skipped }` | `path_not_found` | `fs.walk` |

## External ports

- `fs.walk`
- `fs.read`
- `fs.write`

## Dependencies

- [PromptCardSvg](../../contracts/lint-and-prove.md#promptcardsvg)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)

</details>

## Drawing a prompt card with Ben

Ben updates the interface table in `prompts/cli/orders.prompt.md` and runs `pdd draw prompts/cli/orders.prompt.md`. The renderer loads the single collapsed `Inputs, outputs & dependencies` block and reads the nearest `contracts/world.md` writer table. It lays out the 920px three-column flow diagram in `auto` theme, checks every box bound and WCAG contrast ratio, and writes `prompts/cli/orders.prompt.svg`. Next Ben runs `pdd draw --check prompts/cli/orders.prompt.md`, which compares the rendered bytes with disk without writing anything, reports `fresh`, and exits `0`.

## Discovery, loading, and layout rules

### `collect_prompts_in`

Finds every `.prompt.md` file across explicit operands and walked directories while skipping hidden, fixture, and build trees.

Directory walks skip symlinks, dot-prefixed directories (such as `.git` and `.pdd`), `fixtures`, `node_modules`, and `target`. Explicit file operands that do not end in `.prompt.md` or live inside skipped directories go into `skipped` instead of failing the batch. **An explicit operand that does not exist on disk stops the batch immediately.** For example: passing `prompts/` skips `prompts/fixtures/demo.prompt.md` cleanly, while passing `prompts/missing.prompt.md` says no with `path_not_found`.

It says no when:

- an explicit path does not exist → `path_not_found`

### `load_prompt`

Reads one `.prompt.md` file and its nearest `contracts/world.md` writer table into a structured diagram model, or skips prompts that have no drawable block.

It reads strictly the single collapsed `<details>` block whose normalized `<summary>` equals `inputs, outputs & dependencies`, ignoring fenced code blocks and unrelated `<details>` blocks. Prompts without that block, prompts without an interface table carrying a `Takes`/`Inputs` or `Returns`/`Outputs` column, and prompts setting `prompt_svg: false` in leading frontmatter return `outcome: "skip"` cleanly.

- Parses the first interface table inside the authoritative `<details>` block, merging adjacent identical non-empty input or output cells into shared flow groups and emitting no node or arrow for empty cells (`—`, `-`, `none`, `n/a`).
- Extracts `## External ports`, `## Port bindings`, `## Shared state`, peer prompt links, and contract anchor links strictly from inside the authoritative `<details>` block.
- Tags each `## Shared state` key against `contracts/world.md` as `r/w`, `reads`, `stores`, or `not in world.md`.

**Unclosed or duplicated authoritative `<details>` blocks fail closed so broken prompts never generate silent partial diagrams.** For example: a prompt with two `<summary>Inputs, outputs &amp; dependencies</summary>` blocks says no with `duplicate_details`.

It says no when:

- the path does not end with `.prompt.md` → `not_prompt_file`
- the authoritative `<details>` block has no matching `</details>` → `unclosed_details`
- more than one authoritative `<details>` block appears outside fences → `duplicate_details`
- the file cannot be read → `io_error`

### `render_model`

Lays out the 920px three-column flow diagram and dependency bands into byte-for-byte deterministic SVG and validates its visual geometry before returning.

Identical model and theme inputs always produce identical SVG bytes across operating systems using conservative cross-OS text metrics. It supports `auto` (light CSS with `@media (prefers-color-scheme:dark)` overrides), `light`, and `dark` themes. Inputs sit left, operations sit center, outputs sit right, and dependency or port bands sit below with zero text truncation; overlong identifiers wrap cleanly at soft delimiters (`/ _ - . , ? &`).

- Contract links (`contracts/<topic>.md#<anchor>`) rendered as teal input or output flow nodes are deduplicated from the bottom `CONTRACTS` box.
- Peer prompts called inline in a row's `Calls` column render as row badges instead of repeating in the bottom `PROMPTS` box.
- Self-validation checks WCAG contrast (`>= 4.5`) in both light and dark themes, verifies every rectangle stays inside the canvas, verifies no text overflows its box, verifies every prompt identifier and row label appears in full, and rejects forbidden summary placeholders (`+N more`, `CALLERS`, `CALLED BY`, `ERRORS`, `N internal`).
- Returns card metrics (`entries`, `inputs`, `outputs`, `merged`, `inline`, `crossings`, `deps`, `height`, `bytes`) alongside any `problems` list.

**A card with any layout or contrast problem fails with `layout_problem` so broken diagrams never reach disk.** For example: if a label overflows its rectangle width, `render_model` returns `layout_problem` with the offending item in `problems`.

It says no when:

- self-validation reports any geometry, overflow, contrast, missing-label, or forbidden-placeholder problem → `layout_problem`

### `draw_paths_in`

Batch-renders or verifies `<stem>.prompt.svg` cards across explicit files and walked directories, failing closed on collisions or orphan SVGs.

When `out_dir` is set, it maps every prompt preserving relative subdirectories and checks for collisions before writing a single file. In walked directories (or `out_dir`), any `<stem>.prompt.svg` whose prompt was deleted or skipped is counted under `orphan`, setting `ok` to `false`.

- In write mode (`check: false`), it writes only cards whose rendered SVG differs from disk (`written` vs `unchanged`) and never overwrites disk when `render_model` reports a problem.
- In check mode (`check: true`), it writes zero files and classifies each card as `fresh`, `stale`, `missing`, `orphan`, or `failed`.
- CLI `pdd draw [PATH...] [--check] [--theme auto|light|dark] [--out-dir PATH] [--json]` defaults targets to `prompts/` (from `cwd` or Git root, else `cwd`), emits `pdd.draw.v1` JSON with `--json`, and exits `0` when `ok`, `1` when any card is stale, missing, orphan, or failed, or `2` on invalid flags or missing paths.

**Check mode never writes to disk, and doing write mode twice writes zero files the second time.** For example: running `pdd draw --check prompts/` when `prompts/cli/old.prompt.svg` has no matching `old.prompt.md` reports `orphan: 1`, `ok: false`, and exit `1`.

It says no when:

- an explicit path does not exist → `path_not_found`
- two prompts map to the same output SVG path under `--out-dir` → `output_collision`
- reading a prompt or writing an SVG fails → `io_error`
