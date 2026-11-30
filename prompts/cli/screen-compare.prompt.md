# Local screen comparison

Render a live page and its `.ui.svg` layout reference in headless Chrome or Chromium to verify required IDs, visible text labels, approximate regions, spatial order, and optional surface appearance. Comparison runs locally with zero AI calls, PDD runtime traffic, GitHub authentication, or saved check batches.

## Dependencies

- [Screen design check](screen-design-check.prompt.md): required generation/runtime/verification context for optional `look` surface evaluation.
- [Screen rules](../../skills/pdd/references/ui-and-screens.md): required packaged generation and verification context for drawing fidelity and local screen comparison. Its other links are navigation-only for this module's wire contract.

## Domain decisions

### Reference SVG, URL, and browser lifecycle

- Resolve `drawingPath` from `cwd` and require a readable regular `.ui.svg` file; accept only `http` or `https` URLs without embedded credentials.
- Missing drawings, invalid SVG, unsafe references, failed navigation, or browser errors must throw explicit errors—never produce an empty passing comparison.
- Ignore valid XML comments and treat CDATA as literal text; reject malformed or nested comments rather than stripping delimiters. Never run reference scripts or load external SVG resources; reject them clearly.
- Select the browser executable in order: explicit `chromePath`, then `PDD_CHROME_PATH`, then an installed Chrome/Chromium binary. Explain how to set `PDD_CHROME_PATH` when absent; never require a private dependency or downloaded browser. `ports` may replace browser execution and environment in tests.
- Set viewport from the drawing's positive `viewBox` width and height, falling back to positive numeric `width` and `height`; reject missing or invalid viewports and keep nonzero `viewBox` origins in reference geometry.
- Render both drawing and page at the same CSS-pixel viewport and device scale `1`, waiting for page load and fonts within a finite timeout (60,000 ms whole-browser limit), and clean up the browser and temp profile on success and every error.
- Launch Chrome/Chromium with a mock keychain and basic password store so fresh temp profiles never query the OS keychain (avoiding macOS "Chrome Safe Storage" prompts). Read transformed rendered SVG bounding boxes (including nested groups and text), not raw `x`/`y` attributes.

### Required parts, matching, and form controls

- Every visible reference `id` and every visible `<text>` label is required, including numeric labels and duplicates. Exclude `title`, `desc`, `defs`, hidden elements, and context-only subtrees (`data-context-only="true"` or class `context-only`).
- Require at least one required part in the reference so malformed or unsupported content never passes trivially.
- **ID matching:** Map each reference `id` to the exact unique page element `id`. Fail clearly on duplicate page or reference IDs.
- **Text matching:** Match by exact whitespace-normalized visible text preserving case. When a label sits inside a uniquely matched enclosing `id`, only that element's own text or descendants may satisfy it; report `missing` if absent there even when the label appears elsewhere. Without an enclosing `id`, match globally.
- Consume each distinct page text occurrence once so one label cannot satisfy repeated reference labels. Presence of an `id` with unrelated content never hides missing text rows (e.g., missing score box, seed box, or READY bar must fail even if words appear elsewhere).
- **Form controls:** Count only literal displayed labels: text-like input values, textarea values, selected option labels, and explicit button/submit/reset labels. Exclude password secrets and checkbox, radio, color, range, image, file, and hidden input values.
- Never assume native `date`, `month`, `week`, `time`, or `datetime-local` controls display their stored strings (they may satisfy their visible `id` without supplying literal text). Never leak private input values into reports or diagnostics.

### Visibility, collapsed-clip exclusion, and unsupported guards

- Hidden labels, accessibility names, script text, and offscreen copies never satisfy visible labels. Visible means rendered, effective nontransparent paint, nonzero bounds, and intersecting the viewport; report matching hidden/offscreen elements as `hidden` and absent ones as `missing`.
- Text visibility follows effective glyph paint (including text-fill overrides), not CSS color alone, including when text supplies an `id`'s only paint. Masked text cannot supply its underlying literal.
- **Collapsed-clip exclusion (`visible: false`):** Exclude a page element and its descendants as hidden (without halting other comparisons) only when every element in its applied effect chain is HTML (`http://www.w3.org/1999/xhtml`) inside the compared page or selected Screen app surface with `mask-image: none` and `filter: none`:
  - computed `clip-path: inset(...)` (optional `round ...` and geometry-box keyword; non-negative `%` or `px` insets with top+bottom `%` summing to at least `100%` or left+right `%` summing to at least `100%`); or
  - `position: absolute` or `fixed` with computed `clip: rect(top, right, bottom, left)` whose numeric pixel bounds have `bottom <= top` or `right <= left` (and `clip-path` is `none` or collapsed `inset(...)`).
- Never apply collapsed-clip exclusion to `.ui.svg` references, SVG elements, or Screen host/shell ancestors outside the selected app surface.
- **Unsupported-visibility guard:** Fail explicitly (never pass) when clipping is partial or unestablished (`inset` below `100%`, `px`-only `inset`, `calc(...)`, non-inset basic shapes, `url(#...)`, non-empty `rect(...)`, or `clip: rect(...)` on non-`absolute`/`fixed` elements without collapsed `clip-path`).
- Also fail explicitly when text stroke/shadow, masking, formatted native controls, filter effects, or nontransparent paint/geometry (including stroked zero-width/zero-height SVG geometry) cannot be established; apply after hidden/transparent exclusion so excluded reference parts stay excluded.
- Ordinary visible text (including SVG `textPath` IDs), safe local SVG gradient paint, and structural containers with visible painted descendants remain supported; distinguish structural SVG containers and unapplied resource/metadata nodes from unsupported painted elements.

### Regions, spatial order, and report formatting

- **Region:** Normalized center coordinates on each axis may differ by at most `0.15` of the viewport dimension; exceeding this reports `region`.
- **Order:** Preserve visual spatial order of non-nested parts separated vertically or horizontally by more than `2` CSS pixels in reference bounds (overlapping or nested parts impose no order). Compare visual geometry—never SVG source or DOM/focus order; an inversion reports `order` naming the other part.
- Keep one row per required `id` or text occurrence in stable reference order, including failures, and state viewport and reference path. Without `look`, this checks parts, text, approximate regions, and order—not colors, typography, or pixel equivalence.
- Callers must arrange the named reference state and dynamic values beforehand; never drop unmatched words or numbers as "samples" to manufacture a pass.
- `formatScreenComparison` renders a Markdown `Screen vs drawing` table and pass/fail summary, escaping Markdown backslashes, punctuation, and HTML-special characters and flattening line breaks so supplied content stays literal.
- When `report.look` is `true` (or `report.rows` includes `kind: "look"`), end with `Parts, text, regions, order and look within tolerance; pixel equivalence is not required.` instead of the parts-only disclaimer.

### Optional look check (`look: true`)

When `look` is `true`, capture rendered canvas and painted box surfaces from both reference SVG and selected page/app surface in reference-viewport CSS pixels, append `kind: "look"` rows from `evaluateScreenLook`, and include `look: true` in the report. Without `look`, keep exact existing keys, row kinds, and summary wording.

| Look fact | Capture rule (reference-viewport CSS pixels) |
|---|---|
| Reference `canvasColor` | Effective RGB `[r, g, b]` fill of first non-excluded, non-text visible SVG shape covering `>= 85%` of both viewport axes (first visible stop for local gradients), or `null` if unpainted. |
| Page `canvasColor` | Topmost nontransparent background RGB `[r, g, b]` across app root (`host` for shadow doors, else `documentElement`/`body`) and any single visible non-text child covering `>= 85%` of both app-viewport axes (e.g. `<main>` or root `<svg>`), defaulting to `[255, 255, 255]` when transparent. |
| Reference `boxes` | In reference order, each visible required `id` part `>= 24 × 16` CSS px and `< 85%` of at least one viewport axis whose own SVG shape (or single non-text painted child covering `>= 70%` of both group axes) has nontransparent fill distinct from `canvasColor` (RGB distance `> 12`) or visible stroke (`strokeWidth > 0`). Record `{ id, box, fill, stroke }`. |
| Page `boxes` | Per page element with `id`, record `{ id, visible, painted, box, fill, stroke }` using the element (or, if wrapper has no own paint and wraps one visible child covering `>= 80%` of both axes, that child). `painted` is `true` only for nontransparent fill/background distinct from page `canvasColor` (RGB distance `> 12`) or visible border/outline/SVG stroke; descendant text alone never sets `painted`. Set `activeState: true` for active/selected interactive state (`aria-current` not `"false"`, `aria-selected="true"`, `aria-pressed="true"`, `aria-checked="true"`, `data-active="true"`, `data-selected="true"`, `data-state` `"active"` or `"selected"`, `:active`/`:checked`, or `active`/`selected`/`current` class). |

### Supported Prompt Interpreter Screen doors (issue 3038)

```mermaid
flowchart TD
  Load["Page loaded"] --> Door{"Screen door detected?"}
  Door -- "No" --> Top["Compare top-level document"]
  Door -- "Legacy or unsupported" --> Upd["Throw viewer update error"]
  Door -- "Supported door" --> Wait["Poll state passively within deadline"]
  Wait --> State{"Door state?"}
  State -- "Not open or error" --> Fail["Throw not-ready error"]
  State -- "Timeout" --> Fail
  State -- "Ready" --> Surf{"Exactly one usable surface?"}
  Surf -- "No" --> Fail
  Surf -- "Yes" --> Settle["Await fonts, frames, and recheck"]
  Settle --> Cmp["Compare app-local surface"]
```

Defines the public wire format and consumer interpretation (producers own when/how they publish it). All reference, visibility, label-ownership, geometry, order, input, and execution-error rules remain required inside the selected app surface.

- **Door identity:** Recognize version 1 by `data-pdd-screen-door="1"` on `document.documentElement`; never fall back to comparing the door shell. Ordinary pages compare their top-level document without searching unrelated iframes, nested frames, or arbitrary shadow roots.
- **Legacy detection:** Requires all three inert shell fingerprints together: root `data-try-session`, `<base>` resolving to `/__pdd/screen/`, and same-origin `door-screen.js` beneath that prefix. Unsupported door versions on root also require a viewer update; never detect doors from status text, title, URL alone, or a lone iframe.
- **Readiness deadline:** After page load, start one `10,000` ms monotonic deadline (strictly `< 10,000` ms; `>= 10,000` ms is timeout) inside the `60,000` ms whole-browser limit (never extending or resetting it), covering fonts and layout settling.
- **Passive observation:** Read `data-pdd-screen-state` without activating controls or sending actions. `loading` waits (busy actions stay `loading`); `not-open` and `error` stop immediately; unknown action results error even if an older frame stays painted.
  - Never turn expired readiness into a drawing mismatch; earlier browser or navigation errors keep their existing category.
- **Selected surface:** Producer marks one current iframe `data-pdd-app-frame="html"` or one current open shadow host `data-pdd-app-frame="shadow"` beneath `#frame`. Inspect only that same-origin content document or open shadow root, excluding shell UI and other documents.
  - Inaccessible, detached, missing, or ambiguous surfaces are unavailable (not empty apps). Wait for the surface's fonts and `2` animation frames within the deadline, then recheck door state and surface identity (never bypassing cross-origin isolation or mutating state).
- **App-local coordinates:** Use the app's CSS-pixel viewport (iframe content-window viewport for HTML; marked host's local content area for SVG/text/grid). Translate shell offsets out, apply renderer scaling, and normalize axes by positive app viewport width and height.
  - Keep reference and report viewport at the drawing viewport; shell chrome, padding, and page scroll never shift app regions or supply labels, and ready mismatches keep ordinary failed rows.

Not-ready outcomes throw `Error` with `code: "screen-not-ready"`, `exitCode: 6`, `state`, `reason`, and plain actionable `message` (no report or missing-part rows):

| Observation | `state` | `reason` |
|---|---|---|
| Readiness or app settling not completed before deadline | Last valid `loading` or `ready` | `timeout` |
| Initial open required | `not-open` | `not-open` |
| Door publishes error | `error` | `data-pdd-screen-reason`: `state-read-failed`, `render-failed`, or `action-unknown` |
| Unsupported protocol version, missing/invalid state, or invalid error reason | `unknown` | `viewer-update-required` |
| Ready without exactly one usable selected app surface | `ready` | `surface-unavailable` |
| Legacy door without version 1 | `unknown` | `viewer-update-required` |

- Actionable guidance: `not-open` explains the person must deliberately open the app first and opening can spend AI calls; `viewer-update-required` names the Screen viewer update prerequisite; `timeout` names the 10-second ready wait; `action-unknown` requests read-only reconciliation, never an automatic resend.
- Never click Open, press keys, submit, invoke targets, send POST, or spend model calls to make a comparison ready (action lookup and recovery belong to the door).

## Operations

Owned modules: `src/screen-compare.mjs`, `src/core/ui/screen-compare.mjs`, `src/core/ui/screen-snapshot.mjs`

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `compareScreen` (async) | `{ url, drawingPath, cwd, chromePath, look = false }`, `ports = {}` | Report object | `evaluateScreenLook` | `screen-not-ready` |
| `formatScreenComparison` | `report` | Markdown table and pass/fail summary | None | None |

Report shape returned by `compareScreen`:

| Field | Shape |
|---|---|
| `drawing`, `url`, `viewport` | Reference path, page URL, `{ width, height }` in CSS pixels |
| `rows` | Array of `{ part, kind, expected, actual, status }`: `kind` is `id`, `text`, or (`look` only) `look`; `status` is `pass`, `missing`, `hidden`, `region`, `order`, or (`look` only) `look` |
| `passed`, optional `look` | `passed` is `true` only if every required row passes; `look: true` included only when `look` is `true` |

## Caller navigation

[Runtime seam](runtime-seam.prompt.md) binds `@promptdriven/runtime-client`, which owns CLI routing, output and exit codes.
