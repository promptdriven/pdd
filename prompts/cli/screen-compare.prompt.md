# Local screen comparison

Renders a live HTTP or HTTPS page next to its `.ui.svg` drawing in local headless Chrome or Chromium and checks visible IDs, text labels, approximate regions, spatial order, and optional `--look` appearance with zero AI calls.

A screen can compile and still drop labels, hide boxes behind broken CSS, or render before a Prompt Interpreter Screen is ready. Checking the real browser paint against the drawing catches broken layouts and dropped stylesheets without spending AI calls or clicking live controls.

**In short**
- Starts when a person runs `pdd test --screen URL --drawing PATH` (with optional `--look` or `--full-page`).
- Limits: 60-second browser limit, 10,000 ms Screen door readiness deadline, `0.15` normalized region tolerance, and `> 2` CSS pixel order threshold; 0 AI calls.
- When it says no: missing or broken parts exit `1`, invalid arguments exit `2`, missing browser or unsupported clipping exits `5`, and an unready Screen door exits `6` (`screen-not-ready`) with no fake missing-part table. When `--json` is passed, all parser, early flag-validation, startup, invalid-URL, and missing-browser errors route through one structured JSON error writer emitting exactly one JSON object on `stdout` (`ok: false`, `passed: false`, `exit_code`, `error: { code, phase, message }`), omitting/sanitizing rejected URLs so embedded credentials are never echoed, and classifying missing-browser failures across all platforms (including Windows) as `browser-unavailable` (`browser_available: false`).

![Inputs, outputs and dependencies of cli/screen-compare](../../.pdd/cards/cli/screen-compare.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `compare_screen` | `{ url: text, drawing_path: text, cwd: text, chrome_path?, look: bool, full_page: bool }` | [ScreenCompareResult](../../contracts/lint-and-prove.md#screencompareresult) | `invalid_drawing`, `invalid_url`, `chrome_not_found`, `unsupported_visibility`, `screen-not-ready` | `screen-design-check.evaluateScreenLook`, `browser.snapshot`, `fs.read` |
| `format_screen_comparison` | `{ report: ScreenCompareResult }` | `{ table: text }` | — | — |

## External ports

- `browser.snapshot`
- `fs.read`

## Dependencies

- [Screen design check](screen-design-check.prompt.md)
- [ScreenCompareResult](../../contracts/lint-and-prove.md#screencompareresult)

</details>

## One comparison from start to finish

Omar serves his ledger app at `http://127.0.0.1:4173` and runs `pdd test --screen http://127.0.0.1:4173 --drawing prompts/views/ledger__stacked.ui.svg --look`. The comparator reads the `.ui.svg` drawing, finds its `420×220` viewport, and starts local headless Chrome with a fresh disposable profile. It waits for fonts and layout to settle within 60 seconds without clicking any control. Every required `#id` and `<text>` label appears inside its owned region and in top-to-bottom order, and the painted cards pass `--look`. It prints a clean table and returns `passed: true`. **Comparison is strictly read-only and never clicks controls, sends actions, or spends AI calls.**

## Comparing a live page against a drawing

### `compare_screen`

Loads the drawing and live URL in isolated headless Chrome at CSS device scale `1`, checks every required part and optional look surface, and returns `{ drawing, url, viewport, rows, passed, look? }`.

**`passed` is `true` only when every required row has status `pass`.**

Browser setup finds Chrome in order: explicit `chrome_path`, then `PDD_CHROME_PATH`, then installed Chrome or Chromium. It launches with a mock keychain and a disposable profile removed on exit or error, rendering both the drawing and the page at the drawing's CSS-pixel viewport within a 60-second cap. Pipe creation owns descriptors cleanly without leaking on partial failure, non-blocking configuration retries `EINTR` and fails closed before launching Chrome, `setsid()` is checked in `pre_exec`, each CDP command computes its deadline before writing to the non-blocking command pipe so stalled writes respect both per-command and 60-second browser deadlines, and teardown signals the confirmed isolated process group before reaping its leader and removing the disposable profile.

Every visible reference `id` and `<text>` (excluding metadata, hidden nodes, and `context-only`) is required. Matching checks these rules:

- Exact unique `id` match; duplicate page IDs fail.
- Exact whitespace-normalized, case-sensitive visible text, consuming each page occurrence once.
- Owned labels: when a reference label sits inside a uniquely matched enclosing `id`, only that page element's own text and descendants can satisfy it. An empty owned set is `missing`, a hidden owned match is `hidden`, and copies outside that box never turn the row into `pass`.
- Private inputs (`password`, `checkbox`, `radio`, `color`, `range`, `image`, `file`, and `hidden`) never contribute values.
- Visible non-transparent paint must intersect the viewport (or full scrollable `scrollHeight` when `full_page` is `true`); offscreen or CSS-hidden matches report `hidden`, and absent items report `missing`.
- Visually hidden HTML accessibility elements (inside the compared page or app surface, with `mask-image: none` and `filter: none`, using collapsed `clip-path: inset(...)` whose non-negative `%` or `px` insets total `>= 100%` vertically or horizontally, or `position: absolute` or `fixed` `clip: rect(...)` with `bottom <= top` or `right <= left`) count as `hidden` and contribute no text to enclosing elements.
- Regions and order: normalized centers stay within `0.15` of each viewport dimension, and `id` width and height stay within `0.15` of each dimension (failure status `region`); non-nested parts separated by more than `2` CSS pixels keep their visual order (failure status `order`).

When `look` is `true`, the comparator extracts `canvasColor` and painted box surfaces (`>= 24×16` px and `< 85%` of at least one axis, recording `activeState` on active or selected controls) and appends the rows from `evaluateScreenLook`.

For Prompt Interpreter Screen doors (`data-pdd-screen-door="1"` on `documentElement`), the comparator waits up to a strict 10,000 ms monotonic deadline watching `data-pdd-screen-state` without activating controls. Once ready, it inspects only the single marked `data-pdd-app-frame="html"` iframe or `data-pdd-app-frame="shadow"` host under `#frame`, measured in the app's own CSS-pixel viewport so shell chrome cannot affect the verdict. A legacy shell fingerprint (`data-try-session`, `/__pdd/screen/` `<base>`, and `door-screen.js`) reports `viewer-update-required`.

It says no when:

- the `.ui.svg` file is missing, unreadable, empty, lacks a positive `viewBox` or numeric size, or contains scripts, external SVG resources, or malformed/nested XML comments → `invalid_drawing`
- the URL is not HTTP/HTTPS or contains embedded credentials → `invalid_url`
- Chrome or Chromium is absent → `chrome_not_found` (tells the caller to set `PDD_CHROME_PATH`)
- partial clipping (`clip-path: inset(49%)`, `circle(0)`), static `clip: rect(...)`, SVG/reference/host/shell clipping, `filter`, `mask-image`, or zero-extent non-line SVG strokes prevent visibility proof → `unsupported_visibility` (exit `5`)
- a Prompt Interpreter Screen door is not ready before the 10,000 ms deadline or fails to expose a ready surface → `screen-not-ready` (exit `6`, returning `{ drawing, url, outcome: "not-ready", code: "screen-not-ready", state, reason, message, exit_code: 6 }` with no `rows` or `passed`, where `reason` is one of `timeout`, `not-open`, `state-read-failed`, `render-failed`, `action-unknown`, `viewer-update-required`, or `surface-unavailable`)

For example: on a `400×400` page, a `#search-box` card with a `.sr-only` span styled with `clip-path: inset(50%)` passes when the drawing only asks for `"Search"`, marks `"Search query"` as `hidden` if the drawing requires it, and exits `5` with `unsupported_visibility` if the span uses `clip-path: inset(49%)`.

## Formatting the terminal table

### `format_screen_comparison`

Turns a [ScreenCompareResult](../../contracts/lint-and-prove.md#screencompareresult) into a sanitized terminal table string in `{ table }`.

**Untrusted page text is scrubbed before printing so a page can never inject terminal escapes or break table columns.**

The formatter strips ANSI and control characters, escapes HTML special characters and table pipes (`\|`), keeps ordinary punctuation readable (such as `#score-box` and `(80, 133)`), and adds a footer hint pointing to `--look` whenever `look` is `false`.

For example: a label containing `Total | $5` prints as `Total \| $5` while `#score-box` at `(80, 133)` stays plain and readable.
