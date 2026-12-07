# Screen design check

Specify the pure checks in `crates/pdd-lint/src/ui/screen_design.rs`.
`lint_screen_design` checks supplied app-map records for stylesheet advisories.
`evaluate_screen_look` compares painted surfaces, colors, box dimensions and
spacing when `pdd test --screen` runs with `--look`. Both checks preserve
supplied inputs and run over data supplied by the caller. Screen authors
describe behavior in plain prose and put appearance in linked `.ui.svg` drawings.

## App-map stylesheet advisories

`lint_screen_design` accepts slices of app-map, stylesheet and prompt records
and returns a sorted, deduplicated list of `Warning: SVG layout ...` strings.
The scenario operation `lintScreenDesign({appMaps, stylesheets, prompts})`
wraps the list in `{warnings}`. These diagnostics are advisory. The app-map
helper's selector heuristic applies to supplied stylesheet records. Screen
authoring and the browser comparison require no CSS class names in prompt prose.

Inputs use these record shapes:

- `appMaps`: array of `{path, stylesheets, screens}` records from discovered
  `prompt-runtime.app-map.v1` maps. Each screen has `{id, prompt_path, source,
  format, stylesheets}`.
- `stylesheets`: array of `{path, content, error}` records for referenced CSS
  files (`content` is string when readable, else `null`; `error` is string when
  unreadable or unsafe, else `null`).
- `prompts`: array of `{path, prose, drawings}` records for inspected prompts,
  with Runtime interface blocks and comments already stripped from `prose` and
  linked `.ui.svg` repository-relative paths in `drawings`.

Inspect only screens where `source === "operation"` and `format === "html"`,
`prompts` contains an entry with `path === screen.prompt_path`, and that prompt's
`drawings` array is nonempty. SVG mockup screens (`source === "mockup"`) carry
their own SVG paint, and HTML screens without `.ui.svg` links declare no drawn
reference; emit no stylesheet warning for either.

For each eligible HTML screen, let `firstDrawing` be the lexicographically
smallest path in `prompt.drawings`, and let `effectiveStylesheets` be
`[...appMap.stylesheets, ...screen.stylesheets]` deduplicated in first-seen
order:

1. **No stylesheet in app map.** When `effectiveStylesheets` is empty, emit:
   `Warning: SVG layout <appMap.path> -> <prompt.path>: stylesheets: HTML screen "<screen.id>" links <firstDrawing> with no stylesheet in "stylesheets".`
2. **Missing or unreadable stylesheet.** When `effectiveStylesheets` is nonempty,
   look up each `cssPath` in `stylesheets` by `path === cssPath`. For any entry
   that is absent, has `error !== null`, or has `content === null`, emit:
   `Warning: SVG layout <appMap.path> -> <cssPath>: stylesheet: <error || "stylesheet is missing or unreadable">.`
3. **No design class named in prompt.** When `effectiveStylesheets` is nonempty
   and every referenced stylesheet has `error === null` and string `content`,
   extract CSS class selectors from each stylesheet: remove `/* ... */` block
   comments and single- or double-quoted CSS string literals, then inspect only
   selector text outside `{ ... }` declaration blocks and collect every
   `.([A-Za-z_-][A-Za-z0-9_-]*)` class name. When at least one effective
   stylesheet defines one or more class names, check whether `prompt.prose`
   either declares inline styles (`/\bstyle\s*=|<\s*style\b/i`) or mentions at
   least one extracted class name `name` on token boundaries
   (`(?<![A-Za-z0-9_-])\.?<name>(?![A-Za-z0-9_-])`, case-sensitive). If neither
   holds, choose the first effective stylesheet with at least one class selector
   (`firstSheet`) and its lexicographically smallest class name (`firstClass`),
   and emit:
   `Warning: SVG layout <prompt.path> -> <firstSheet.path>: stylesheet classes: HTML screen "<screen.id>" links <firstDrawing> and names no CSS class from its stylesheet (for example .<firstClass>).`
   A stylesheet that styles semantic elements or ids only and defines zero CSS
   classes emits no class-name warning.

Return `{warnings}` deduplicated and sorted in standard ascending code-unit
order.

## Optional look comparison

`evaluate_screen_look(reference, actual)` compares two `ScreenLookSnapshot`
records within layout tolerances. The scenario operation
`evaluateScreenLook({viewport, reference, actual})` uses the same comparison,
which needs only the snapshots. Each snapshot has an optional RGB
`canvas_color` (also accepted as `canvasColor`) and a list of `boxes`. Each box
has a string `id`, a `box` with numeric `x`, `y`, `width` and `height` in
pixels, boolean `visible` and `painted` flags and optional RGB `fill` and
`stroke`. A box can also carry the active-state markers described below.
The result is `{rows, passed}`. Each row has string fields `part`, `kind`
(`"look"`), `expected`, `actual` and `status` (`"pass"` or `"look"`).
`passed` is true when every row passes.

Format any `[r, g, b]` color (`0..255` integers) as lowercase `#rrggbb`, and
measure color distance with Euclidean RGB distance
`Math.hypot(r1 - r2, g1 - g2, b1 - b2)`:

1. **Canvas color row.** When `reference.canvasColor !== null`, emit first row
   `part: "canvas"`, `kind: "look"`, `expected: "canvas #<refHex>"`. If
   `actual.canvasColor !== null` and RGB distance is `<= 80`, set
   `status: "pass"` and `actual: "canvas #<actualHex>"`; otherwise set
   `status: "look"` and
   `actual: actual.canvasColor ? "canvas #<actualHex>" : "absent"`. When
   `reference.canvasColor === null`, emit no canvas row.
2. **Adjacent sibling spacing target.** For each `reference.boxes[i]` (`ref`),
   find earlier boxes `prev` in `reference.boxes.slice(0, i)`:
   - Vertical candidates have horizontal overlap
     `Math.min(ref.box.x + ref.box.width, prev.box.x + prev.box.width) - Math.max(ref.box.x, prev.box.x) > 0`
     and vertical gap `gap = ref.box.y - (prev.box.y + prev.box.height) >= 6`.
     If any exist, choose the candidate with the smallest `gap` (ties keep the
     earlier candidate) with `axis: "y"`.
   - Otherwise, horizontal candidates have vertical overlap
     `Math.min(ref.box.y + ref.box.height, prev.box.y + prev.box.height) - Math.max(ref.box.y, prev.box.y) > 0`
     and horizontal gap `gap = ref.box.x - (prev.box.x + prev.box.width) >= 6`.
     If any exist, choose the candidate with the smallest `gap` (ties keep the
     earlier candidate) with `axis: "x"`.
   - Otherwise the box has no spacing target (`spacing = null`).
3. **Painted box rows.** For each `ref` in `reference.boxes`, in order, emit a
   row with `part: "#<ref.id> look"`, `kind: "look"`, and `expected` equal to
   `"painted <round(ref.box.width)>×<round(ref.box.height)>"` followed by
   `" #<hex(ref.fill)>"` when `ref.fill !== null` and
   `", gap <round(spacing.gap)>px"` when `spacing !== null`.
   Match `hits = actual.boxes.filter(box => box.id === ref.id)`:
   - `hits.length === 0` -> `status: "look"`, `actual: "absent"`.
   - `hits.length > 1` -> `status: "look"`, `actual: "duplicate id"`.
   - `!hits[0].visible` -> `status: "look"`, `actual: "hidden/outside"`.
   - Otherwise let `hit = hits[0]` and collect failures in this order:
     a. **Box paint:** if `!hit.painted`, record `"unpainted box"`.
     b. **Box fill color:** when `ref.fill !== null` and
        (`reference.canvasColor === null` or
        `rgbDistance(ref.fill, reference.canvasColor) > 12`), skip fill-color
        mismatch checks when `hit.painted` is true and the snapshot marks the
        box as active. Accept `active_state: true` (alias `activeState`),
        `state` or the `data-state` attribute set to `active`, `selected`,
        `current`, `checked`, `pressed` or `on`, or a nonempty `aria-current`
        attribute other than `false`. Also accept `true` for `aria-selected`,
        `aria-pressed`, `aria-checked`, `data-active` or `data-selected`, and
        `active`, `selected` or `current` class tokens with an optional `is-`
        prefix. Read attributes from the string map `attributes`, with
        camel-case aliases. Trim and compare marker values case-insensitively.
        Otherwise, if `hit.fill !== null` and `rgbDistance(ref.fill, hit.fill) > 90`,
        record `"color #<hex(hit.fill)>"`; else if `hit.fill === null`,
        `ref.stroke === null`, and (`reference.canvasColor === null` or
        `rgbDistance(ref.fill, reference.canvasColor) > 40`), record
        `"missing fill"`.
     c. **Box dimensions:** require `hit.box.width` within
        `[Math.max(12, ref.box.width * 0.5 - 12), ref.box.width * 1.8 + 24]`
        and `hit.box.height` within
        `[Math.max(12, ref.box.height * 0.5 - 12), ref.box.height * 1.8 + 24]`;
        outside either interval, record
        `"size <round(hit.box.width)>×<round(hit.box.height)>"`.
     d. **Box spacing:** when `spacing !== null` and `actual.boxes` has a single
        visible match `prevHit` for `spacing.prevId`, compute `actualGap` as
        `hit.box.y - (prevHit.box.y + prevHit.box.height)` for `axis === "y"` or
        `hit.box.x - (prevHit.box.x + prevHit.box.width)` for `axis === "x"`.
        Require `actualGap >= Math.min(2, spacing.gap * 0.25)` and
        `actualGap <= Math.max(spacing.gap * 3 + 24, 48)`; outside that range,
        record `"gap <round(actualGap)>px"`.
   - With no failures, set `status: "pass"` and `actual` to
     `"painted <round(hit.box.width)>×<round(hit.box.height)>"` followed by
     `" #<hex(hit.fill)>"` when `hit.fill !== null` and
     `", gap <round(actualGap)>px"` when `actualGap` was measured. With one or
     more failures, set `status: "look"` and `actual: failures.join("; ")`.

## Dependencies

None. Both operations are pure deterministic functions over supplied data.
