# XML-parsed SVG wireframe layout and screen design lint

Own `crates/pdd-core/src/core/svg_lint.rs`. Validate linked `*.ui.svg` wireframes, their geometry (`viewBox`, in-bounds, non-overlapping sibling boxes), and HTML screen stylesheet classes (omitting retired prose-to-SVG control matching) using a **real XML parser (`roxmltree` — strictly ZERO regex XML/SVG parsing!)**. Pure module over supplied file text inputs: zero filesystem I/O, zero network calls, zero AI calls.

## Domain decisions

- **Real XML parsing & SVG safety (`lintSvgDocument`):**
  - Parse every `.ui.svg` strictly with a real XML DOM parser (`roxmltree::Document::parse`), rejecting malformed XML, nested/invalid XML comments, non-`<?xml ...?>` processing instructions, duplicate attributes, non-single `<svg>` root element, unsafe elements (`script`, `foreignObject`, `iframe`, `object`, `embed`), `on*` event attributes, external `href`/`xlink:href`/`src` (must start with `#`), external `@import`/`url(...)` (only local `#fragment`), and complex `<style>` selectors (allowing only simple tag, `.class`, `#id` selectors).
  - **`viewBox` validation:** require a valid `viewBox="min-x min-y width height"` attribute on `<svg>` with 4 finite numbers where `width > 0` and `height > 0`. Missing or invalid `viewBox` emits `Warning: SVG layout <prompt> -> <drawing>: viewBox: missing or invalid viewBox.`.
  - **Static visibility computation:** resolve `<style>` specificity (`#id`=100, `.class`=10, `tag`=1, inline `style`, `!important`) and exclude `title`, `desc`, `defs`, `metadata`, `style`, `data-context-only="true"`, class `context-only`, `display: none`, `visibility: hidden|collapse`, `opacity: 0`, and all their descendants. Keep CDATA literal and normalize visible `<text>` whitespace.
  - **In-bounds & non-overlapping wireframe geometry checks:**
    - Walk visible `<svg>` descendants tracking cumulative `translate(dx[, dy])` group transforms.
    - For each visible region/control box (an element with a stable `id` that is a `<rect>` or a `<g id="...">` containing a direct child `<rect>` with numeric `x`, `y`, `width > 0`, `height > 0`), exclude full-canvas background rectangles covering `>= 90%` of the `viewBox` area.
    - **Out-of-bounds check:** if a visible box extends outside `[min_x - 1, min_x + vb_w + 1]` or `[min_y - 1, min_y + vb_h + 1]`, emit `Warning: SVG layout <prompt> -> <drawing>: bounds #<id>: element extends outside viewBox.`.
    - **Non-overlapping check:** for every pair of visible non-ancestor/non-descendant sibling boxes `#a` and `#b` (ordered by `(id_a, id_b)`), compute axis-aligned intersection `(overlap_w, overlap_h)`. When `overlap_w > 2.0` AND `overlap_h > 2.0`, emit `Warning: SVG layout <prompt> -> <drawing>: overlap #<a_id> / #<b_id>: sibling regions overlap.`.
- **Prompt vs. drawing control, label, and region alignment:**

| Disagreement | Diagnostic form | Rule |
| --- | --- | --- |
| Link syntax | `Warning: SVG layout <p> -> <d>: link syntax: plain Markdown link outside "## Dependencies" ...` | Drawing linked only via non-image `[label](...)` outside `## Dependencies` |
| Missing control | `Warning: SVG layout <p> -> <d>: control "<v>": prompt control absent from drawing.` | Declared HTML control (`<button>`, non-hidden `<input>`, `<select>`, `<textarea>` `id`/`name`, `<button>` visible text/value, submit/reset/button `<input>` `value`) or affirmative prose control absent from visible drawing `id` or `<text>` (directional phrases map `left`/`right`/`up`/`down` -> `move-<dir>`) |
| Missing label | `Warning: SVG layout <p> -> <d>: label "<v>": drawing label absent from prompt.` | Visible non-numeric `<text>` label absent as a normalized whole word/phrase in prompt prose |
| Unspecified region | `Warning: SVG layout <p> -> <d>: region #<id>: drawing region layout unspecified in prompt.` | Visible stable `id` not acknowledged in prompt prose (`region`/`box`/`bar`/`container`/`button`/`grid`/`heading`/`label`) or backticked under `## Appearance` |

  - Non-control HTML containers (`div`, `main`, `section`, `p`, `span`, `form`, `<input type="hidden">`) and non-control attributes (`class`, `role`, `aria-*`, `data-*`, `style`, `type`, `placeholder`, `title`, `href`) NEVER declare controls.
  - Prose extraction tracks quote (`"..."`, `'...'`, `“...”`) and code-span/fence boundaries so punctuation inside quoted copy never splits literals, and negated clauses (`no button`, `no controls`, `without a button`, `without controls`) declare zero controls.
  - Multi-drawing prompts scope drawing-specific controls by distinguishing state/mode filename tokens per heading/list item/standalone image while requiring shared prose on every linked drawing.
- **HTML screen stylesheet advisory (`lintScreenDesign`):**
  - For eligible HTML screens (`source === "operation"`, `format === "html"`, prompt links `.ui.svg`), warn when effective `stylesheets` is empty, when any stylesheet is missing/unreadable, or when stylesheets define CSS classes (`.name` outside comments/strings/declaration blocks) yet prompt prose declares neither inline `style` nor any defined CSS class token.
- Return deduplicated warnings sorted in ascending ASCII code-unit order. Warnings remain strictly advisory (`exit 0` unless promoted via lint config).

## Public contract

- `lintSvgDocument({ promptPath, promptText, drawingPath, svgXml, plainLinkOnly }) -> { ok: boolean, warnings: string[] }`
- `lintScreenDesign({ appMaps, stylesheets, prompts }) -> { warnings: string[] }`

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`.
- [Discovery and scenario preflight](discovery.prompt.md): `preflight_app_map_json`.
