# UI screens, `.ui.svg` drawings, and running UI prompts directly

Write every interactive UI screen as plain-prose Markdown paired with realistic `.ui.svg` mockups (linked under `## Appearance`) and visual design guidance from [design-craft.md](design-craft.md) so layout and styling stay cohesive across runs. Backend servers, APIs, routers, CLIs, and daemons stay screenless.

## 1. Plain-prose UI screen prompts (single-screen and multi-view)

Write plain-Markdown UI prompts covering either a single screen or a multi-view app (using stateful tabs/routes inside one prompt, multiple `.ui.svg` views, or optional `app-map.json` when separate prompts own distinct screens):

- **`render({ state }) -> { state, html }`**: initializes realistic default domain state when `state` is missing, `null`, or `{}` (the Prompt Interpreter opens with `{"state": {}}`). Returns well-structured semantic HTML (`<button id="..." value="...">`, `<a>`, `<form>`, `data-event-kind="key"`, optional `data-pdd-op="<op>"`) with HTML-escaped dynamic text and inline sanitizer-safe `<style>` applying the palette, typography, CSS tokens, and state styling from [design-craft.md](design-craft.md).
- **`handle_event({ state, event }) -> { state, html }`**: handles navigation, clicks, form submits, and keyboard shortcuts in one call (see [Browser event payload shapes](#browser-event-payload-shapes); declarative `data-pdd-op="<op>"` routes directly to `<op>` instead of `handle_event`). For large screens, may return an HTML delta patch `{ state, mode: "patch", base_sha256, edits }`. Keep dense grid markup compact (avoid verbose per-cell attributes).
- **Optional `apply({ state, event }) -> { state }`**: pure JSON state-transition op for fast logic-only checks in `pdd test` without HTML tokens.

A person can try a UI prompt right away with `pdd prompts/<app>.prompt.md` (no Story or test file required); it opens on the **Screen** tab. Run `pdd <story> --new` (or `pdd prompts/<app>.prompt.md --new`) after changing prompts so the Prompt Interpreter uploads the new version. Before handing a preview to the person during the pre-code check, agents may run a bounded preview self-check — using `pdd mcp` (`try_open`, `try_run`, `try_state`, `try_observe`) or `pdd prompts/<app>.prompt.md --no-open --no-wait` (with `--new` after prompt edits) plus live render/interaction inspection and optional `pdd test --screen URL --drawing PATH [--look]` — to catch broken renders, unstyled fallback, or unwired clicks.

### Browser event payload shapes

Every browser preview event uses `event.kind` (not `event.type`) and `event.target` (the control's unique HTML `id`, or a generated `target-<path>` when `id` is omitted or duplicated):

| Control | HTML pattern | `event` passed to `handle_event({ state, event })` |
|---|---|---|
| Button click | `<button type="button" id="cell-4" value="4">` | `{"kind": "button", "target": "cell-4", "value": "4"}` (`value` is `null` if omitted) |
| Form submit | `<form id="order-form">` with named `<input>` / `<select>` / `<textarea>` controls and `<button type="submit">` | `{"kind": "submit", "target": "order-form", "fields": {"ticker": "AAPL", "qty": "5"}}` (field map key is `fields`, not `values`; hidden, file, button, submit, reset, and image inputs are excluded) |
| Link click | `<a id="nav-history" href="/history">` | `{"kind": "link", "target": "nav-history", "href": "/history"}` |
| Key action | `<button type="button" id="key-up" data-event-kind="key" value="ArrowUp">` | `{"kind": "key", "target": "key-up", "value": "ArrowUp"}` (`data-event-kind="key"` on a `<button>` overrides `kind` from `"button"` to `"key"`) |

Example — clicking `<button type="button" id="cell-4" value="4">` calls `handle_event` with:

```json
{"state": {"board": ["", "", "", "", "", "", "", "", ""], "turn": "X"}, "event": {"kind": "button", "target": "cell-4", "value": "4"}}
```

- **Native interactive elements only:** The browser preview dispatches events only from `<button type="button">` (or `<input type="button">`), `<a href="...">`, and `<form>` submitted by `<button type="submit">` or `<input type="submit">` inside the form. `<input type="reset">` and `<button type="reset">` inside a `<form>` perform native form reset without dispatching an event, and `<input type="reset">` or `<input type="submit">` outside a `<form>` never dispatches. Generic elements (`<div>`, `<span>`, `<td>`) never dispatch clicks, even with `data-pdd-op` or `data-event-kind`, and `on*=` attributes are stripped.
- **Declarative `data-pdd-op="<op>"`:** Routes directly to `<op>({ state, event })` (bypassing `handle_event`) with the exact same `event` shape (`button`/`key`/`command` include `value`; `submit` includes `fields`; `link` includes `href`) — only when `<op>` is registered via a scenario JSON step or `Runtime interface`. Direct plain-prose previews (`pdd prompts/<app>.prompt.md`) auto-register `render` and `handle_event`, so prefer `handle_event` with unique `id` and `value` on buttons for direct single-file UI prompts.
- **`<select>` controls:** Plain-prose `handle_event` synthesizes handlers for `button`, `key`, `submit`, and `link` (not `changed`). Place `<select name="...">` inside a `<form>` and read its chosen value on form submit (`kind: "submit"` with `fields`), or use `<button type="button">` controls for immediate single-click selection.
- **Predictable targets and values:** Always give interactive controls a unique `id` (plus `value` on buttons and `name` on form fields) so `event.target`, `event.value`, and `event.fields` stay predictable in both browser previews and scenario JSON tests.

### HTML sanitizer & CSS rules

- Preserved: inline `<style>` (CSS variables, `@keyframes`, `:hover`/`:focus`/`:active`), semantic HTML, `data-pdd-op`, `data-event-kind`.
- Stripped: `<script>`, `<iframe>`, `on*=` attributes, `javascript:` URLs, external `@import`, and `url(...)` loads.
- Prefer `background-color` (not `background`), `aria-current="true"` (not `aria-pressed`), and `display: block` on `<li>` (not `list-style`).

## 2. `.ui.svg` layout drawings

Draw a realistic `.ui.svg` mockup (`views/<state>[--<variant>]__<layout-mode>.ui.svg`) populated with concrete domain sample values (not an empty wireframe) for every primary UI screen or view unless the person asks to skip it, following [design-craft.md](design-craft.md):

- Link under `## Appearance` using Markdown image syntax `![Alt text](views/...)` (never plain `[label](...)` outside `## Dependencies`, which scoped uploads skip).
- SVG owns visual layout, hierarchy, realistic sample copy and figures, spatial order, and stable intent `id`s (`viewBox`, `<title>`, `<desc>`; mark non-compared surroundings `data-context-only="true"` or `class="context-only"`; no scripts, event handlers, external fonts/URLs, or base64 blobs). Prose owns behavior, responsive rules, focus order, and dynamic data; a concise CSS design-token fence (up to ~40 lines) may live under `## Appearance`.
- **Local `pdd lint` structural checks (`<150ms`, 0 AI calls):** validates upload-compatible link syntax (`![...](...)` or under `## Dependencies`), exact-case regular files (no symlinks or repository escapes), inert XML (no `<script>`, `on*` handlers, or external resources), and a finite, sane `viewBox`. Local `pdd lint` does **not** require `<text>` sample values to be duplicated in prompt prose, so realistic mockups with currencies (`$12,450.80`), tickers (`AAPL`), dates (`Jan 31`), or Unicode minus signs (`−1.46%`) pass cleanly.
- **Inline `<svg>` charts/diagrams:** map domain values into a fixed human-aspect `viewBox` (e.g. `viewBox="0 0 600 240"`, `preserveAspectRatio="xMidYMid meet"`) with labeled axes and explicit `stroke-width` / `fill` — never place raw unscaled domain numbers into `viewBox`.
- **Illustrative mockup vs. comparison reference:** declare **illustrative** vs **comparison reference** and fidelity (**Relational**, **Measured**, or **Exact**). When comparing a live browser render with `pdd test --screen URL --drawing PATH [--look]`, the comparator matches every visible non-`context-only` `id` and `<text>` literally (never dropping unmatched sample labels), so comparison-reference drawings must match the seeded preview values and mark non-compared surroundings `data-context-only="true"` or `class="context-only"`.

## 3. HTML checks and Prompt Interpreter rules

- **HTML checks** (always include a tag name in selectors, e.g. `span#score`, never `#score`): `["html_exists", "button#start"]`, `["html_text", "span#score", "=", "42"]`, `["html_attr", "button#start", "value", "=", "start"]`, `["html", "button", "labels_include", ["Start", "Pause"]]`.
- **Link privacy:** keep Prompt Interpreter URLs private (show them only to the person — **never** paste them into files, PRs, issues, or shared channels).
- **Save as test & approvals:** only the person saves cases or approves expected values — **never** call `try_save_case` or invent expected values/approvals without the person. Pull person-saved cases back with `pdd <story>`, verify every criterion has an exact check, and review expected values with the person.
- **Pre-code pause & preview self-check:** keep the pre-code pause after Stories, Prompts, `.ui.svg`, and tests before writing implementation code unless the person said *"all the way"*. Agents may open and inspect their own preview first (`pdd mcp` `try_open`/`try_run`/`try_state`/`try_observe`, or `pdd prompts/<app>.prompt.md --no-open --no-wait` with `--new` after edits, plus optional `pdd test --screen URL --drawing PATH [--look]`) to verify live rendering and wired controls, then recommend `pdd <story>` (or `pdd prompts/<app>.prompt.md`) during the pre-code check so the person can try and iterate before codegen.
