# Deterministic prompt card renderer

Reads each prompt's collapsed inputs, outputs, and dependencies block offline and draws a matching SVG card with zero AI calls and only local Git for worktree operations.

Reviewers grasp module boundaries much faster from a diagram than from raw Markdown. Identical bytes on every machine keep Git diffs quiet, and strict layout checks stop broken cards from reaching disk.

**In short**
- Starts when a person or check runs `pdd draw` or `pdd draw --check` on prompt files or folders.
- Limits: plain cards are `920` px wide and cards with structured object tables expand up to `1120` px, every field renders in full with zero `+N more` truncation, text contrast is at least `4.5` in both light and dark themes, and zero AI, network, or browser calls occur.
- When it says no: missing paths, output collisions, broken `<details>` blocks, or layout problems fail closed without writing to disk; `--check` exits `1` on stale, missing, orphan, failed, or incorrectly linked cards.

![Inputs, outputs and dependencies of cli/prompt-draw](../../.pdd/cards/cli/prompt-draw.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `load_prompt` | `{ path: text }` | `{ outcome: "loaded" \| "skip", model?, reason? }` | `not_prompt_file`, `unclosed_details`, `duplicate_details`, `io_error` | `fs.read` |
| `render_model` | `{ model, theme: "auto" \| "light" \| "dark" }` | [PromptCardSvg](../../contracts/lint-and-prove.md#promptcardsvg) | `layout_problem` | — |
| `draw_paths_in` | `{ cwd, paths: text[], check: bool, theme, out_dir? }` | `{ ok, cards, skipped, written, unchanged, fresh, stale, missing, orphan, failed, warnings, sparse_excluded_paths? }` | `path_not_found`, `output_collision`, `io_error` | `directories.walk`, `fs.read`, `fs.write`, `local_files.move`, `git.move`, `git_index.tracked`, `git_ignore.check` |
| `collect_prompts_in` | `{ cwd, paths: text[] }` | `{ prompts: text[], skipped }` | `path_not_found` | `directories.walk` |

## External ports

- `directories.walk({ path })` returns `{ paths, sparse_exclusions? }` of absolute paths under the absolute input path. A file argument returns itself when it exists. In a Git worktree the listing follows the worktree's index and supplies absent skip-worktree paths as sparse exclusions.
- `fs.read({ path })` returns `{ value }`. A regular file has `value: { kind: "file", content: text }`. An absent path has a null value or `{ kind: "missing" }`.
- `fs.write({ path, file })` saves `file: { kind: "file", content: text }`.
- `local_files.move({ from, to, file })` moves an untracked or non-Git sibling card and leaves `file: { kind: "missing" }` at its original path in a simulated file inventory. It moves only the original card; the normal card write supplies the final rendered bytes at `to`.
- `git.move({ from, to, file })` moves a tracked sibling card and leaves `file: { kind: "missing" }` at its original path in a simulated file inventory. It moves only the original card; the normal card write supplies the final rendered bytes at `to`.
- `git_index.tracked({ path })` returns `{ tracked }` for an absolute sibling card path. Only a tracked sibling uses `git.move`.
- `git_ignore.check({ path })` returns `{ ignored }` for the absolute card directory path with a trailing slash. The file ports take absolute paths.

## Dependencies

- [PromptCardSvg](../../contracts/lint-and-prove.md#promptcardsvg)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)

</details>

## Drawing a prompt card with Ben

Ben adds an interface table to `prompts/cli/orders.prompt.md`. He runs `pdd draw prompts/cli/orders.prompt.md`. The SVG appears at `.pdd/cards/cli/orders.prompt.svg`, and the prompt links to `../../.pdd/cards/cli/orders.prompt.svg`. He runs `pdd draw --check prompts/cli/orders.prompt.md` and sees `fresh` with exit `0`.

## Structured object tables

When a `Takes` or `Returns` cell describes an object with 1 or more fields, typed or not, the renderer draws a static two-column table inside that I/O box instead of a comma-wrapped paragraph. This gives every well-formed object on a card one look. **Every object cell with 1 or more fields draws as a table that groups required fields above optional fields, and non-object, empty, or malformed cells fall back cleanly to a plain text box.**

| Cell shape | How it parses and draws |
|---|---|
| Typed object (`{ item_id: string, max_uses?: integer or null }`) | Two-column table with a header bar (`N req · M opt`, `N req`, or `M opt`), required fields on top in bold ink, an `OPTIONAL (M)` divider band when optional fields exist, and muted optional fields below, preserving Markdown order within each group. Rows under the band show no `?` in the name or the type pill because the band already says the value may be missing: `max_uses?: integer or null` shows as `max_uses` with an `int` pill. |
| Untyped or mixed fields (`{ lease, env }`, `{ ok, item?, error? }`, `{ cwd, paths: text[], out_dir? }`) | Two-column table like any other object. A field with no `: type` gets an empty type cell, so `{ lease, env }` draws a `2 req` table with rows `lease` and `env` and no type pills. |
| Nested object or array of objects (`{ summary: { agree: int, disagree: int } }`, `{ members: array<{ id: string, role: string }> }`, `{ entries: [{ prompt: text, line: int }] }`) | Parent row shows a compact structural type pill (`object` or `array<object>`, and `object or null` / `object[] or null` when a required parent can be null) with indented `↳` sub-rows directly underneath, up to 2 nesting levels; deeper shapes wrap cleanly inside the type pill. An optional sub-row drops its `?` and is drawn in the same muted style as rows under the band, so `note?: text` shows as a muted `↳ note`. |
| Trailing parenthetical qualifier (`{ ... } (from item_record)`) | Rendered as a teal `from item_record` pill in the table header bar opposite the field count badge. |
| Trailing union suffix (`{ ... } \| null`) | Moved into a compact bottom band inside the I/O box separated by a horizontal divider. |
| Typed object with inline contract links (`{ exit_code: int, receipt?: [ProveReceipt](...) }`) | Renders as a two-column table with the contract type kept untruncated in a teal pill while recording the contract key as drawn so it does not repeat in `CONTRACTS`. |
| Empty `{}`, unbalanced braces, non-object prose, single tokens, or top-level arrays (`[{ a: 1 }]`) | Falls back cleanly to the existing plain text box without failing the card, keeping the cell text as written, `?` included. |
| Pure contract link (`[PromptCardSvg](...)`) | Keeps the existing contract pill and suppresses repeating that contract in `CONTRACTS`. |

Compact type pills map common primitives to short scannable tokens with color-coded tones: `string` / `text` → `str` (blue), `integer` / `int` → `int` (purple), `number` / `float` → `num` / `float` (purple), `boolean` / `bool` → `bool` (teal), `array<object>` / `array<open object>` / `object[]` → `array<object>` or `object[]` (amber), and `object` / `open object` → `object` (amber); a nullable array of objects uses the shorter `object[]`. A nullable `T or null`, `T | null`, or `T?` type reads in words on a required field (`str or null`, `int or null`, `object[] or null`, `ProveReceipt or null`) and wraps inside its pill like any long type. On an optional field the null part is dropped, because the band or the muted sub-row already says the value may be missing: `note?: text | null` shows as `note` under the `OPTIONAL (1)` band with a `str` pill. No field name or type pill in a structured table ever ends in `?`. Contract-linked types keep their exact label in teal pills, and unrecognized, custom, or literal-union types stay readable and untruncated in neutral pills. Every pill text and background pair maintains WCAG contrast of at least `4.5` in both light and dark themes.

Depth-aware parsing walks the cell's plain text after stripping Markdown links and backticks and unescaping `\|` to `|`. It matches outer `{ ... }` while tracking nested `{}`, `[]`, `()`, `<>`, and quoted strings (`"..."` and `'...'` with backslash escapes). Commas, colons, and brackets inside nested types or string literals never split an outer entry. Only parenthetical notes like `(from <record>)` and union suffixes like `| null` that contain no second `{ ... }` object count as trailing qualifiers. A top-level union of two objects such as `{ a: int } | { b: text }` falls back to a plain text box. Each top-level entry splits on the first depth-0 `:`, and an entry with no `:` is an untyped field. Field names must be non-empty valid tokens (identifiers of letters, digits, `_`, `-`, `.`, and `$` with at least one letter or digit, an optional trailing `?`, or quoted keys), and a trailing comma is ignored. A placeholder such as `{ ... }` has no valid field name, so it stays a plain text box. For example: `{ filter: "a, b: c", pairs: Map<string, int>, limit?: int }` parses into required rows `filter` and `pairs` above an `OPTIONAL (1)` band containing `limit`, keeping `"a, b: c"` and `Map<string, int>` intact.

Structured tables use only GitHub-safe static SVG tags (`svg`, `defs`, `style`, `g`, `rect`, `line`, `path`, `circle`, `polygon`, `text`, `tspan`, `title`, `desc`) with no `<clipPath>`, `href`, `onload`, `onclick`, `<script>`, or `<foreignObject>`. Alternating subtle row fills and thin dividers keep rows scannable, and long field names or custom types wrap cleanly at soft breaks (`/ _ - . , ? &` and spaces) without overflowing or overlapping. Cards without structured tables stay compact at `920` px wide; cards with structured tables expand dynamically up to `1120` px with tighter arrow lanes (`38` px) and balanced column widths so multi-field tables breathe cleanly with zero arrow crossings.

In the center operation column, each row renders a subtle 1-line subtitle under the operation name when a short description exists in the prompt (from a `Summary`, `Description`, or `Purpose` table column, or the first sentence of the matching `### <op>` section when it fits on one line), and omits it cleanly when absent.

Completeness validation checks every structured cell by its parsed parts rather than raw punctuation. Every parsed field name (without `?`), every displayed compact type pill label, and every source qualifier or trailing union suffix must appear in full on the card, without requiring literal `{`, `}`, `,`, or `:` punctuation from the Markdown cell.

## Discovery, loading, and layout rules

### `collect_prompts_in`

Finds every `.prompt.md` file across explicit paths and walked folders while skipping hidden, fixture, and build trees.

Folder walks honor `.gitignore` and skip symlinks, dot-prefixed folders (such as `.git` and `.pdd`), `fixtures`, `build`, `dist`, `node_modules`, `target`, and `vendor`. Bare `pdd draw` and `pdd draw --check` also skip `examples/`. Name an example prompt or folder explicitly to draw or check it. Explicit files that do not end in `.prompt.md` or live inside hidden, fixture, or build folders go into `skipped`. **An explicit path that does not exist stops the run right away.**

In a Git sparse checkout, omit prompts Git marks `skip-worktree` when their files are absent. Keep selected tracked source deletions as failures under the existing rules. A present card whose prompt is absent because of sparse checkout does not count as an orphan. A selected prompt still needs its card, so `--check` identifies an excluded required card and suggests including it in the checkout. Draw and check report the sparse scope when Git excludes paths and include the count in `sparse_excluded_paths` in JSON. An explicit target excluded by sparse checkout gives guidance to include the path or rerun in a full checkout.

For example: passing `prompts/` skips `prompts/fixtures/demo.prompt.md`, while passing `prompts/missing.prompt.md` says no with `path_not_found`.

It says no when:

- an explicit path does not exist → `path_not_found`

### `load_prompt`

Reads one `.prompt.md` file and the nearest `contracts/world.md` writer table into a card model, or skips prompts that have no drawable block.

It reads the single collapsed `<details>` block titled `Inputs, outputs & dependencies` for all inputs, outputs, and dependencies (ignoring code fences and other collapsed blocks), plus optional concise first-sentence subtitles from matching `### <op>` body sections. Prompts without that block, without an interface table carrying inputs or outputs, or with `prompt_svg: false` in frontmatter return `outcome: "skip"`.

- Reads the first interface table inside the block, merges adjacent identical inputs or outputs into one flow node, and omits empty cells (`—`, `-`, `none`, `n/a`).
- Parses every `{ field, ... }` or `{ field: type, ... }` cell with 1 or more fields and optional trailing qualifiers into a structured table model while keeping contract link keys recorded for deduplication; non-object, empty `{}`, or malformed cells stay plain text or contract pills.
- Reads external ports, port bindings, shared state, peer prompt links, and contract links only from inside that block. A peer link such as `../other/foo.prompt.md` identifies `other/foo` on every platform.
- Tags each shared state key against `contracts/world.md` as `r/w`, `reads`, `stores`, or `not in world.md`.

**An unclosed or repeated `Inputs, outputs & dependencies` block always fails so broken prompts never generate silent partial diagrams.**

For example: a prompt with two `<summary>Inputs, outputs &amp; dependencies</summary>` blocks says no with `duplicate_details`.

It says no when:

- the path does not end with `.prompt.md` → `not_prompt_file`
- the `Inputs, outputs & dependencies` block has no matching `</details>` → `unclosed_details`
- more than one `Inputs, outputs & dependencies` block appears outside fences → `duplicate_details`
- the file cannot be read → `io_error`

### `render_model`

Draws the three-column flow diagram and dependency bands as deterministic SVG and checks its layout before returning.

The same model and theme always produce the exact same SVG bytes on every operating system. Themes can be `auto` (light with dark-mode media overrides), `light`, or `dark`. Inputs sit on the left, operations (with optional 1-line subtitles) sit in the middle, outputs sit on the right, and dependency bands sit below. Plain cards stay `920` px wide; cards with structured object tables expand dynamically up to `1120` px so grouped field/type tables have clean breathing room. Long names wrap at soft breaks (`/ _ - . , ? &`) and are never cut off.

- Contract links already drawn as input or output nodes (including inside typed object field types) do not repeat in the bottom `CONTRACTS` band, and peer prompts shown inline on a row do not repeat in `PROMPTS`.
- Layout checks require WCAG text contrast of at least `4.5` in both light and dark themes, keep every box, table row, pill, and label inside its bounds with zero overlaps or arrow crossings, confirm every plain label and every structured field name, displayed type pill, and qualifier appears in full, and reject summary shortcuts (`+N more`, `CALLERS`, `CALLED BY`, `ERRORS`, `N internal`).
- Returns card metrics (`entries`, `inputs`, `outputs`, `merged`, `inline`, `crossings`, `deps`, `width`, `height`, `bytes`) alongside any `problems` list.

**A card with any layout or contrast problem fails with `layout_problem` so broken diagrams never reach disk.**

For example: if a table cell label overflows its column width or a parsed field is missing from the SVG text, `render_model` returns `layout_problem` with the offending item in `problems`.

It says no when:

- layout validation reports any geometry, overflow, contrast, missing-label, or forbidden-placeholder problem → `layout_problem`

### `draw_paths_in`

Renders or checks cards across explicit files and walked folders. Empty `paths` selects the working directory’s project and applies the bare command’s scan rules.

**The default card path starts at `.pdd/cards/` and mirrors the prompt's project-relative path with a leading `prompts/` removed.** For example, `prompts/cli/status.prompt.md` maps to `.pdd/cards/cli/status.prompt.svg` and `examples/demo/start.prompt.md` maps to `.pdd/cards/examples/demo/start.prompt.svg`. Each target uses its own Git worktree root. Outside Git, use the nearest ancestor with a `pdd.json` file or a `prompts/` directory. With neither marker, use the working directory for a target within it, or the target directory or file’s parent for an external target. A route through a symlink to the worktree uses the same card paths and orphan checks as the worktree itself. File operations and reported card paths use resolved absolute paths, including the stored path spelling on case-insensitive filesystems. On Windows, ordinary drive paths use standard drive spelling for file operations and Git. Paths that require verbatim spelling keep it. Git receives worktree-relative paths with `/` separators. Reports sort cards by prompt path. With `--out-dir`, the command keeps its existing folder mapping and writes an export.

- In default write mode, the command adds or corrects the card image immediately before the prompt's I/O block. It recognizes existing card links by their local card destination—including any broken, flat, normalized, or stale local `.prompt.svg` link under `.pdd/cards/` whose resolved target is missing or does not belong to another live prompt—even when the alt text has changed, replacing all applicable card spans (including multiple card links on one line) with the single canonical card link instead of duplicating. It preserves non-card images (such as `.ui.svg` mockups and `.png` images, even under `.pdd/cards/`), another live prompt's existing card, inline code spans, and prose, including text after a card image on the same line. Running it again on the same files changes nothing.
- When a sibling card exists, default write mode moves it to the new path using `git mv` for a tracked card or a filesystem move for an untracked card or a project outside Git. When both copies exist, the regenerated card remains in `.pdd/cards/` and the obsolete sibling is removed. Rendering must succeed before moving a card or editing its link.
- Before drawing in a Git worktree, the default write upgrades the generated `.pdd/.gitignore` forms containing just `*` or `*`, `!/cards/` and `!/cards/**`. Both LF and CRLF are recognized and preserved. The updated rules are `*`, `!/cards/`, `!/cards/**`, `!/records/`, `!/records/**`, `!/live-test.md` and `!.gitignore`, in that order. Draw leaves a missing ignore file absent and leaves a customized file untouched with `Warning: .pdd/.gitignore has custom rules and was left unchanged.`
- In a Git worktree the default write reports `Warning: Git ignores .pdd/cards/; update your Git ignore rules so prompt cards can be committed.` when `git check-ignore` finds that the directory or a generated card is ignored. The draw still runs and leaves the root `.gitignore` untouched.
- Check mode writes nothing and labels cards `fresh`, `stale`, `missing`, `orphan`, or `failed`. A missing or incorrect image link makes an existing default card `stale`. Orphan checks in the selected folder scope use the mapped card tree and report a card whose prompt was deleted or no longer draws. A sibling card left beside a drawable prompt fails the default check until migrated. A legacy `*.prompt.svg` in a selected folder under `prompts/` whose prompt is gone or no longer draws is an `orphan`. The check names the file and tells the maintainer to remove the obsolete card or restore its prompt and run `pdd draw`.
- The CLI supports `--check`, `--theme`, `--out-dir`, `--verbose`, and `--json` (`pdd.draw.v1`). Plain text `--check` prints a concise summary plus only stale, missing, orphan, or failed cards by default, and plain text write mode prints written or failed cards plus a concise `Draw OK` summary, keeping the full 10-column SVG layout-telemetry table and per-file skip lines behind `--verbose`. It exits `0` when clean, `1` for stale, missing, orphan, or failed cards, and `2` for bad flags or missing paths.

It says no when:

- an explicit path does not exist → `path_not_found`
- two drawable prompts map to the same output path, including aliases on a case-insensitive filesystem or `prompts/a/x.prompt.md` and `a/x.prompt.md` in one project → `output_collision` before writing any file
- a prompt or card cannot be read, moved, or written → `io_error`
