# SVG layout structural lint

Validates linked `.ui.svg` screen drawings offline as safe, well-formed XML with finite `viewBox` geometry, using zero AI calls, zero network calls, and zero prose scraping.

Drawings are opened in browsers and editors by teammates and automated checks. An unsafe `<script>`, external URL, symlink escape, or absurd `viewBox` could execute active content, break cross-platform checkouts, or crash layout checks.

**In short**
- Starts when offline `pdd lint` scans `.ui.svg` drawings linked by prompts.
- Limits: `viewBox` width and height `>= 1e-3`, aspect ratio `<= 50`, coordinates within `[-1_000_000, 1_000_000]`, exact disk letter case, no symlinks, and 0 AI calls.
- When it fails: emits coded findings (`svg-invalid-xml`, `svg-unsafe-content`, `svg-invalid-viewbox`, `ui-missing-design-link`, or link advisories) without modifying any file.

![Inputs, outputs and dependencies of cli/svg-layout](../../.pdd/cards/cli/svg-layout.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `collect_svg_layout_findings` | `{ root: text, files: text[], prompt_paths: text[] }` | `{ findings: LintFinding[], drawings_count: int }` | — | `fs.read` |
| `validate_svg_xml` | `{ path: text, svg_text: text }` | `{ findings: LintFinding[] }` | — | — |

## External ports

- `fs.read`

## Dependencies

- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)

</details>

## One drawing check from start to finish

Elena adds `prompts/views/ledger__stacked.ui.svg` with `viewBox="0 0 420 220"` and embeds it in `prompts/ledger.prompt.md` as `![Ledger layout](views/ledger__stacked.ui.svg)`. When offline `pdd lint` runs, the checker confirms the file sits inside the workspace with exact letter case and no symlink ancestors. It parses the XML strictly, confirms there are no scripts, event handlers, or external URLs, and verifies the `420×220` `viewBox` has aspect ratio `1.91`. It returns zero findings and `drawings_count: 1`. **Safe, inert drawings always pass offline with zero false alarms from English prose.**

## Finding linked drawings safely

### `collect_svg_layout_findings`

Finds every `.ui.svg` drawing linked by in-scope prompts, checks path safety and link syntax, validates each XML body, and returns `{ findings, drawings_count }`.

**Only workspace-allowed, regular, non-symlink `.ui.svg` files inside `root` whose exact letter case matches disk (with NFC comparison on macOS) and whose ancestor folders contain no symlinks are accepted.**

If a prompt links a `.ui.svg` file outside `## Dependencies` as a plain Markdown link `[label](path.ui.svg)` instead of image syntax `![label](path.ui.svg)`, the checker emits an advisory warning that scoped uploads skip non-image drawing links. Missing files, case mismatches, symlinked paths, or broken XML emit deterministic `Warning: SVG layout <prompt> -> <drawing>: ...` findings.

For example: on macOS, linking `views/Ledger.ui.svg` when disk holds `views/ledger.ui.svg` reports a wrong-case finding so Linux checkouts do not break later.

Lint also checks standalone `.ui.svg` files inside the reporting scope. Skip drawings under `.pdd/` and fixture subprojects. A missing `viewBox` emits `svg-invalid-viewbox`, the same warning used for invalid geometry.

When `product/design.md` is present in the workspace-allowed `files` list and an in-scope prompt (outside `.pdd/` and fixture subprojects) references at least one `.ui.svg` drawing under `## Appearance`, the prompt must link `product/design.md` under `## Dependencies` (relative or repository-rooted, with or without a `#anchor`). If it omits that link, the checker emits one advisory `warn` finding with code `ui-missing-design-link` pointing to the prompt path and the 1-based line of the first `.ui.svg` reference under `## Appearance`, along with a fix suggesting the exact relative Markdown link from that prompt to `product/design.md`. Prompts without `.ui.svg` references under `## Appearance` and repositories without `product/design.md` emit zero `ui-missing-design-link` warnings.

## Validating XML safety and geometry

### `validate_svg_xml`

Parses one `.ui.svg` text purely in memory and returns its structured `{ findings }` list of [LintFinding](../../contracts/lint-and-prove.md#lintfinding) items.

**Every drawing must be well-formed inert `<svg>` XML with no active tags, no event handlers, no external fetches, and finite `viewBox` bounds.**

Three coded rules check every drawing:

| Rule code | Default severity | What triggers it |
|---|---|---|
| `svg-invalid-xml` | `error` | Bad XML entities, malformed or nested XML comments, unsafe processing instructions, mismatched or malformed tags, duplicate attributes, non-whitespace text outside root, non-`<svg>` root, or multiple root elements |
| `svg-unsafe-content` | `error` | Any `<!DOCTYPE>` or `<!ENTITY>` declaration, unsafe processing instructions, active tags (`<script>`, `<foreignObject>`, `<iframe>`, `<object>`, `<embed>`), `on*` event attributes, `@import`, or external resource URLs in `href`, `xlink:href`, `src`, or `url(...)` inside attributes or `<style>` |
| `svg-invalid-viewbox` | `warn` | A root `<svg>` `viewBox` whose 4 numbers (`minX minY width height`) are non-finite, have `width` or `height` `< 1e-3`, have aspect ratio `> 50`, or fall outside `[-1_000_000, 1_000_000]` |

Safe content passes cleanly: an optional leading `<?xml ...?>` declaration, local `#id` fragments, standard CSS selectors inside `<style>`, safe base64 raster data URIs (`data:image/png;base64,`, `jpeg`, `webp`, `gif`, excluding `image/svg+xml`), CDATA as literal text, and valid XML comments. All `<!DOCTYPE>` declarations are rejected as `svg-unsafe-content`.

For example: `<svg viewBox="0 0 1000 10">` has aspect ratio `100`, which exceeds `50` and emits `svg-invalid-viewbox`, while `<rect onclick="alert(1)"/>` emits `svg-unsafe-content`.
