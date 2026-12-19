# Screen design check

Checks offline that HTML screens linked to `.ui.svg` drawings declare stylesheets and use their CSS classes, and evaluates rendered canvas color, painted box surfaces, sizes, and sibling gaps against a drawing reference under `--look`.

An HTML screen can match every ID and label while silently dropping its stylesheet and rendering plain white unstyled boxes. Catching missing stylesheet links in lint and checking painted appearance within loose tolerances under `--look` stops unstyled screens from passing without requiring brittle pixel equality.

**In short**
- Starts when offline `pdd lint` audits screen manifests or when `pdd test --screen --look` evaluates captured surfaces.
- Limits: Euclidean RGB distance `<= 80` for canvas and `<= 90` for box fills, sibling gaps `>= 6px` in the reference, zero I/O and zero AI calls.
- When it fails: lint returns sorted advisory warnings, and `--look` returns `passed: false` with `status: "look"` rows naming what dropped.

![Inputs, outputs and dependencies of cli/screen-design-check](../../.pdd/cards/cli/screen-design-check.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `lintScreenDesign` | `{ appMaps, stylesheets, prompts }` | `{ warnings: text[] }` | — | — |
| `evaluateScreenLook` | `{ viewport, reference, actual }` | [ScreenCompareResult](../../contracts/lint-and-prove.md#screencompareresult) | — | — |

## Dependencies

- [ScreenCompareResult](../../contracts/lint-and-prove.md#screencompareresult)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One design check from start to finish

Tessa registers an HTML screen `"ledger"` in `app/maps/ledger.json` with stylesheet `styles/pocket.css`, and links `prompts/views/ledger__stacked.ui.svg` in `prompts/ledger_screen.prompt.md`. Her prompt names `.ledger-card` from `styles/pocket.css`, so `lintScreenDesign` returns zero warnings. Next she runs `--look` on a `420×220` page whose `#111827` canvas and painted `380×66` and `380×72` `#1e293b` cards sit `14px` apart against a `#0f172a` reference with `388×68` and `388×74` cards `12px` apart. Every color, size, and gap stays within tolerance, so `evaluateScreenLook` returns `passed: true` with three `pass` rows. **Both checks are pure, never mutate inputs, and do zero file, network, or AI I/O.**

## Auditing stylesheets and CSS classes

### `lintScreenDesign`

Audits screen manifests (`appMaps`), supplied stylesheet texts (`stylesheets`), and prompt entries (`prompts`) and returns deduplicated advisory `{ warnings }` sorted in ascending code-unit order.

**Only HTML operation screens whose prompt links at least one `.ui.svg` drawing are checked; SVG mockup screens and HTML screens without drawings emit zero warnings.** Plain-prose UI screen prompts authored without external screen manifests require no CSS class names; this stylesheet advisory applies only when screen manifests and stylesheets are supplied.

An eligible screen has `source` equal to `"operation"`, `format` equal to `"html"`, a matching prompt entry for `screen.prompt_path`, and a non-empty `prompt.drawings` list. For each eligible screen, pick the lexicographically smallest `firstDrawing` from `prompt.drawings` and build deduplicated `effectiveStylesheets` from `appMap.stylesheets` followed by `screen.stylesheets` in first-seen order.

Check these three rules in order:

1. Empty `effectiveStylesheets` → emit `Warning: SVG layout <appMap.path> -> <prompt.path>: stylesheets: HTML screen "<screen.id>" links <firstDrawing> with no stylesheet in "stylesheets".`
2. Any `cssPath` in `effectiveStylesheets` missing from `stylesheets`, or having a non-null `error` or `null` `content` → emit `Warning: SVG layout <appMap.path> -> <cssPath>: stylesheet: <error or "stylesheet is missing or unreadable">.`
3. When every effective stylesheet is readable, strip `/* ... */` comments and quoted strings, then scan selector text outside `{ ... }` blocks for `.([A-Za-z_-][A-Za-z0-9_-]*)` class names. If at least one class exists and `prompt.prose` neither contains inline `style=` or `<style` nor mentions any extracted class on token boundaries (case-sensitive, optional leading `.`), pick the first effective stylesheet defining classes (`firstSheet`) and its lexicographically smallest class (`firstClass`), and emit `Warning: SVG layout <prompt.path> -> <firstSheet.path>: stylesheet classes: HTML screen "<screen.id>" links <firstDrawing> and names no CSS class from its stylesheet (for example .<firstClass>).`

For example: `styles/pocket.css` defines `.ledger-card` and `.btn-primary`, and `prompts/ledger_screen.prompt.md` names neither. Because `.btn-primary` sorts before `.ledger-card`, the warning cites `(for example .btn-primary)`, and drops to `[]` as soon as the prompt mentions `.ledger-card`.

## Checking rendered look within tolerance

### `evaluateScreenLook`

Compares captured `actual` canvas color and painted boxes against `reference` at `viewport`, and returns `{ rows, passed }` where each row is `{ part, kind: "look", expected, actual, status: "pass" | "look" }`.

**`passed` is `true` only when every emitted row has status `pass`.**

Colors format `[r, g, b]` as lowercase `#rrggbb` and compare by Euclidean RGB distance.

First, when `reference.canvasColor` is non-null, emit a row with `part: "canvas"` and `expected: "canvas #<refHex>"`. It passes when `actual.canvasColor` is non-null and within RGB distance `<= 80` (`actual: "canvas #<actualHex>"`), and fails with `status: "look"` otherwise (`actual: "canvas #<actualHex>"` or `"absent"`). Omit the canvas row when `reference.canvasColor` is `null`.

Next, compute one sibling spacing target for each `reference.boxes[i]`: search earlier boxes for horizontal overlap with vertical gap `>= 6` (picking the smallest gap, breaking ties to the earlier box, vertical axis); if none match, search earlier boxes for vertical overlap with horizontal gap `>= 6` (horizontal axis); otherwise leave the spacing target unset.

Then, for each `ref` in `reference.boxes`, emit `part: "#<ref.id> look"` with `expected: "painted <round(w)>×<round(h)>[ #<hex(fill)>][, gap <round(gap)>px]"`. Match `actual.boxes` by exact `id`:

- 0 matches → `status: "look"`, `actual: "absent"`
- more than 1 match → `status: "look"`, `actual: "duplicate id"`
- matched box is not visible → `status: "look"`, `actual: "hidden/outside"`

Otherwise collect failures in this exact order:

| # | Check | When it fails | Failure text |
|---|---|---|---|
| 1 | Paint | `hit.painted` is `false` | `unpainted box` |
| 2 | Fill color | Skip when `ref.fill` is `null`, when `reference.canvasColor` is non-null and within RGB distance `<= 12` of `ref.fill`, or on active/selected controls while `hit.painted` is `true`. Otherwise: fail with `color #<hex(hit.fill)>` when `hit.fill` is non-null and its RGB distance from `ref.fill` is `> 90`; or when `hit.fill` is `null`, fail with `missing fill` only when `ref.stroke` is `null` and `reference.canvasColor` is either `null` or more than `40` away from `ref.fill` (emit no fill failure when `hit.fill` is `null` and either `ref.stroke` is non-null or `ref.fill` is within `<= 40` of `reference.canvasColor`) | `color #<hex(hit.fill)>` or `missing fill` |
| 3 | Dimensions | `hit.box.width` is outside `[max(12, ref.box.width * 0.5 - 12), ref.box.width * 1.8 + 24]`, or `hit.box.height` is outside `[max(12, ref.box.height * 0.5 - 12), ref.box.height * 1.8 + 24]` | `size <round(w)>×<round(h)>` |
| 4 | Spacing | A spacing target exists, its earlier box has a single visible match in `actual.boxes`, and `actualGap` is outside `[min(2, gap * 0.25), max(gap * 3 + 24, 48)]` | `gap <round(actualGap)>px` |

With zero failures, emit `status: "pass"` and `actual: "painted <round(w)>×<round(h)>[ #<hex(hit.fill)>][, gap <round(actualGap)>px]"` (include the gap clause only when `actualGap` was measured). With one or more failures, emit `status: "look"` and join the recorded failure texts with `"; "`.

For example: dropping the stylesheet turns the canvas to `#ffffff` and leaves `#balance-card` and `#entry-list` unpainted (`hit.painted` is `false`, `hit.fill` is `null`) with `0px` gap. Because both reference cards declare a non-null `stroke` and a `#1e293b` fill within `40` of the `#0f172a` canvas, neither records `missing fill`; the result is `passed: false` with `canvas #ffffff`, `unpainted box`, and `unpainted box; gap 0px`.
