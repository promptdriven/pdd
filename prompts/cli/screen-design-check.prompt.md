# Screen design check

Detect HTML screens that drop their approved `.ui.svg` design by omitting stylesheets or CSS classes before simulation, or by rendering bare browser defaults without painted surfaces, matching colors, box bounds, or card spacing during look comparison. Both operations are pure deterministic functions that preserve inputs without mutation, file reads, network calls, or AI calls.

## Dependencies

None.

## Domain decisions

### Stylesheet and class-name advisory (`lintScreenDesign`)

Return a fresh `{ warnings }` object with deduplicated `Warning: SVG layout ...` strings sorted in ascending code-unit order. Warnings are purely advisory: they never refuse admission or approve a prompt.

| Input list | Record shape |
|---|---|
| `appMaps` | `{ path, stylesheets, screens }` from `prompt-runtime.app-map.v1` maps; each screen has `{ id, prompt_path, source, format, stylesheets }` |
| `stylesheets` | `{ path, content, error }` (`content` is string when readable, else `null`; `error` is string when unreadable or unsafe, else `null`) |
| `prompts` | `{ path, prose, drawings }` (Runtime interface blocks and comments stripped from `prose`; `drawings` lists linked repo-relative `.ui.svg` paths) |

- **Eligibility:** Inspect only screens with `source` `"operation"`, `format` `"html"`, a matching `prompts` entry (`path` equal to `screen.prompt_path`), and nonempty `drawings`. Emit no warning for SVG mockups (`source` `"mockup"`) or HTML screens without `.ui.svg` links.
- For each eligible screen, set `firstDrawing` to the lexicographically smallest path in `prompt.drawings`, and `effectiveStylesheets` to `appMap.stylesheets` followed by `screen.stylesheets`, deduplicated in first-seen order.
- Evaluate rules in order:
  1. **No stylesheet in app map:** When `effectiveStylesheets` is empty, emit:
     `Warning: SVG layout <appMap.path> -> <prompt.path>: stylesheets: HTML screen "<screen.id>" links <firstDrawing> with no stylesheet in "stylesheets".`
  2. **Missing or unreadable stylesheet:** Look up each `cssPath` in `stylesheets` by exact `path`. For any absent entry, non-`null` `error`, or `null` `content`, emit:
     `Warning: SVG layout <appMap.path> -> <cssPath>: stylesheet: <detail>.` (`<detail>` is `error` if present, else `"stylesheet is missing or unreadable"`).
  3. **No design class named in prompt:** Runs only when `effectiveStylesheets` is nonempty and every referenced stylesheet has `null` `error` and string `content`.
     - Extract CSS class selectors per stylesheet: strip `/* ... */` comments and single/double-quoted CSS strings, scan selector text outside `{ ... }` declaration blocks, and collect every `.([A-Za-z_-][A-Za-z0-9_-]*)` class name.
     - Pass if zero classes are defined across effective stylesheets (element/id-only CSS), or if `prompt.prose` declares inline styles (`/\bstyle\s*=|<\s*style\b/i`) or mentions any extracted class `name` on token boundaries (`(?<![A-Za-z0-9_-])\.?<name>(?![A-Za-z0-9_-])`, case-sensitive).
     - Otherwise pick the first effective stylesheet defining classes (`firstSheet`) and its lexicographically smallest class name (`firstClass`), and emit:
       `Warning: SVG layout <prompt.path> -> <firstSheet.path>: stylesheet classes: HTML screen "<screen.id>" links <firstDrawing> and names no CSS class from its stylesheet (for example .<firstClass>).`

### Optional look comparison (`evaluateScreenLook`)

```mermaid
flowchart TD
  Ref["Reference box"] --> Match{"Unique visible page box?"}
  Match -- "No" --> FailCard["Emit absent, duplicate, or hidden look row"]
  Match -- "Yes" --> Checks["Check paint, fill color, size, and gap"]
  Checks --> Any{"Any look failure?"}
  Any -- "Yes" --> Fail["Status look with joined failures"]
  Any -- "No" --> Pass["Status pass with measured metrics"]
```

Compare rendered canvas and box appearance within layout tolerances without requiring pixel equality. Return fresh `{ rows, passed }` where each row is `{ part, kind: "look", expected, actual, status }` (`status`: `"pass"` or `"look"`) and `passed` is `true` only when every row has `status` `"pass"`.

- **Color format and distance:** Format `[r, g, b]` (`0..255` integers) as lowercase `#rrggbb`; measure color distance via Euclidean RGB distance `sqrt((r1 - r2)^2 + (g1 - g2)^2 + (b1 - b2)^2)`.
- **Canvas color row:** Omit when `reference.canvasColor` is `null`. Otherwise emit first row `part: "canvas"`, `kind: "look"`, `expected: "canvas #<refHex>"`.
  - If `actual.canvasColor` is non-`null` and RGB distance is at most `80`, set `status: "pass"` and `actual: "canvas #<actualHex>"`.
  - Otherwise set `status: "look"` and `actual` to `"canvas #<actualHex>"` when non-`null`, else `"absent"`.
- **Adjacent sibling spacing target:** For each `reference.boxes[i]` (`ref`), search earlier `prev` in `reference.boxes[0..i-1]`:
  - Vertical candidates: positive horizontal overlap (`min(ref.x + ref.w, prev.x + prev.w) - max(ref.x, prev.x) > 0`) and vertical gap `ref.y - (prev.y + prev.h) >= 6`. Pick smallest gap (ties keep earlier) with `axis: "y"`.
  - Else horizontal candidates: positive vertical overlap (`min(ref.y + ref.h, prev.y + prev.h) - max(ref.y, prev.y) > 0`) and horizontal gap `ref.x - (prev.x + prev.w) >= 6`. Pick smallest gap (ties keep earlier) with `axis: "x"`.
  - Otherwise `spacing` is `null`.
- **Painted box rows:** For each `ref` in `reference.boxes` in order, emit `part: "#<ref.id> look"`, `kind: "look"`, and `expected` = `"painted <round(ref.box.width)>×<round(ref.box.height)>"` + (`" #<hex(ref.fill)>"` if `ref.fill` non-`null`) + (`", gap <round(spacing.gap)>px"` if `spacing` non-`null`).

Match `hits` in `actual.boxes` where `box.id` equals `ref.id`:

| Match outcome | `status` | `actual` |
|---|---|---|
| `0` hits | `"look"` | `"absent"` |
| `2+` hits | `"look"` | `"duplicate id"` |
| Single hit with `visible` false | `"look"` | `"hidden/outside"` |
| Single visible `hit`, `0` failures | `"pass"` | `"painted <round(w)>×<round(h)>"` + (`" #<hex(hit.fill)>"` if non-`null`) + (`", gap <round(actualGap)>px"` if measured) |
| Single visible `hit`, `1+` failures | `"look"` | Failure strings joined with `"; "` in check order below |

Collect failures on single visible `hit` in order:

1. **Box paint:** If `hit.painted` is false, record `"unpainted box"`.
2. **Box fill color:** Applies when `ref.fill` is non-`null` and (`reference.canvasColor` is `null` or RGB distance from `reference.canvasColor` exceeds `12`).
   - Skip mismatch checks when `hit.painted` is `true` and `hit` carries an active/selected interactive state: `activeState: true`, `active: true`, `selected: true`, `aria-current` not `"false"`, `aria-selected="true"`, `aria-pressed="true"`, `aria-checked="true"`, or `data-active="true"`.
   - Also skip for `data-selected="true"`, `data-state` in `"active"`, `"selected"`, `"current"`, `"checked"`, or `"on"`, `:active`/`:checked` pseudo-states, or active/selected CSS class tokens while `hit.painted` is `true`.
   - Else if `hit.fill` is non-`null` and RGB distance from `ref.fill` exceeds `90`, record `"color #<hex(hit.fill)>"`.
   - Else if `hit.fill` is `null`, `ref.stroke` is `null`, and (`reference.canvasColor` is `null` or RGB distance between `ref.fill` and `reference.canvasColor` exceeds `40`), record `"missing fill"`.
3. **Box dimensions:** Require `hit.box.width` in `[max(12, ref.box.width * 0.5 - 12), ref.box.width * 1.8 + 24]` and `hit.box.height` in `[max(12, ref.box.height * 0.5 - 12), ref.box.height * 1.8 + 24]`; outside either bound, record `"size <round(hit.box.width)>×<round(hit.box.height)>"`.
4. **Box spacing:** Runs when `spacing` is non-`null` and `actual.boxes` has a single visible match `prevHit` for `spacing.prevId`.
   - Compute `actualGap` = `hit.box.y - (prevHit.box.y + prevHit.box.height)` (`axis: "y"`) or `hit.box.x - (prevHit.box.x + prevHit.box.width)` (`axis: "x"`).
   - Require `actualGap` in `[min(2, spacing.gap * 0.25), max(spacing.gap * 3 + 24, 48)]`; outside that range, record `"gap <round(actualGap)>px"`.

## Operations

Owned modules: `src/screen-design-check.mjs`, `src/core/ui/screen-design-check.mjs`

| Operation | Input | Output | Errors |
|---|---|---|---|
| `lintScreenDesign` | `{ appMaps, stylesheets, prompts }` | `{ warnings }` | None |
| `evaluateScreenLook` | `{ viewport, reference, actual }` | `{ rows, passed }` | None |
