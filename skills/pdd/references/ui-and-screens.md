# UI screens, `.ui.svg` drawings, and running UI prompts directly

Write every interactive UI screen as plain-prose Markdown paired with realistic `.ui.svg` mockups (linked under `## Appearance`) and scoped visual guidance from [design-craft.md](design-craft.md). Backend servers, APIs, routers, CLIs, and daemons stay screenless.

## 1. Plain-prose UI screen prompts (single-screen and multi-view)

Write plain-Markdown UI prompts covering either a single screen or a multi-view app (using stateful tabs/routes inside one prompt, multiple `.ui.svg` views, or optional `app-map.json` when separate prompts own distinct screens):

- **`render({ state }) -> { state, html }`**: initializes default domain state when `state` is missing, `null`, or `{}` (the Prompt Interpreter opens with `{"state": {}}`). Returns semantic HTML (`<button type="button" id="..." value="...">`, `<a>`, `<form>`, `data-event-kind="key"`, optional `data-pdd-op="<op>"`) with HTML-escaped text and sanitizer-safe inline `<style>` scoped per [design-craft.md](design-craft.md). For 2D grid state, prefer `{x, y}` coordinates or a 2D row-major matrix (`board[row][col]`), keep cell markup compact, and use uniform per-value classes (for example `tile-{val}` rather than conditional extra classes on high values) so grid HTML stays regular.
- **`handle_event({ state, event }) -> { state, html }`**: handles clicks, form submits, links, and keys in one call (see [Browser event payload shapes](#browser-event-payload-shapes); declarative `data-pdd-op="<op>"` routes directly to `<op>`).
- **Optional `apply({ state, event }) -> { state }`**: pure JSON state-transition op for fast logic-only checks in `pdd test` without HTML tokens.

A person can try a UI prompt immediately with `pdd prompts/<app>.prompt.md` (`--new` after prompt edits).

### Browser event payload shapes

Every browser preview event uses `event.kind` (not `event.type`) and `event.target` (the control's unique HTML `id`, or generated `target-<path>` if omitted/duplicated):

| Control | HTML pattern | `event` passed to `handle_event({ state, event })` |
|---|---|---|
| Button click | `<button type="button" id="cell-4" value="4">` | `{"kind": "button", "target": "cell-4", "value": "4"}` (`value` is `null` if omitted) |
| Form submit | `<form id="order-form">` with named `<input>`/`<select>`/`<textarea>` and `<button type="submit">` | `{"kind": "submit", "target": "order-form", "fields": {"ticker": "AAPL", "qty": "5"}}` (key is `fields`, not `values`; excludes hidden/file/button/submit/reset/image inputs) |
| Link click | `<a id="nav-history" href="/history">` | `{"kind": "link", "target": "nav-history", "href": "/history"}` |
| Key action | `<button type="button" id="key-up" data-event-kind="key" value="ArrowUp">` | `{"kind": "key", "target": "key-up", "value": "ArrowUp"}` (`data-event-kind="key"` overrides `kind`) |

- **Native interactive elements only:** Only `<button type="button">` (`<input type="button">`), `<a href="...">`, and `<form>` submitted by an inner `<button type="submit">` / `<input type="submit">` dispatch events (`reset` resets natively; `<div>`/`<span>`/`<td>` never dispatch; `on*=` is stripped).
- **Direct `data-pdd-op="<op>"` & `<select>`:** `data-pdd-op` routes to `<op>({ state, event })` only when `<op>` is registered; direct previews auto-register `render` and `handle_event`, so prefer `handle_event` with unique `id` + `value` on buttons. Put `<select name="...">` inside a `<form>` (read via `fields` on submit) or use `<button type="button">` for single-click selection.

### HTML sanitizer & CSS rules

- Preserved: inline `<style>` (CSS variables, `@keyframes`, `:hover`/`:focus`/`:active`), semantic HTML, `data-pdd-op`, `data-event-kind`.
- Stripped: `<script>`, `<iframe>`, `on*=` attributes, `javascript:` URLs, external `@import`, and `url(...)` loads.
- Prefer `background-color` (not `background`), `aria-current="true"` for active nav tabs (not `aria-pressed`), and `display: block` on `<li>` (not `list-style`).

## 2. `.ui.svg` layout drawings

Draw a realistic `.ui.svg` mockup (`views/<state>[--<variant>]__<layout-mode>.ui.svg`) populated with concrete domain values for every primary UI screen unless the person asks to skip it:

- Link under `## Appearance`. Markdown image syntax `![Alt text](views/...)` works with both CLI implementations. Native Rust also uploads local mockups and stylesheets linked with plain Markdown, reference links, HTML image sources, or backticked paths.
- SVG owns layout, hierarchy, realistic sample copy, and intent `id`s (`viewBox`, `<title>`, `<desc>`, `data-context-only="true"` for non-compared surroundings; no scripts, `on*`, external fonts/URLs, or base64). Prose owns behavior and dynamic data.
- **Local `pdd lint` (`<150ms`, 0 AI calls):** checks exact-case files, inert XML, and sane `viewBox`; it does **not** require `<text>` samples to be duplicated in prose.
- **Illustrative vs. comparison reference:** declare fidelity (**Relational**, **Measured**, or **Exact**). `pdd test --screen URL --drawing PATH [--look]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 3. HTML checks and Prompt Interpreter rules

- **HTML checks** (always include a tag name in selectors, e.g. `span#score`, never `#score`): `["html_exists", "button#start"]`, `["html_text", "span#score", "=", "42"]`, `["html_attr", "button#start", "value", "=", "start"]`, `["html", "button", "labels_include", ["Start", "Pause"]]`.
- **Link privacy & approvals:** keep Prompt Interpreter URLs private (never paste into files, PRs, issues, or shared channels). Only the person saves cases or approves expected values — never call `try_save_case` or invent expected values.
- **Pre-code preview self-check:** keep the pre-code pause unless the person said *"all the way"*. Agents may verify live rendering first via `pdd mcp` (`try_open`/`try_run`/`try_state`/`try_observe`) or `pdd prompts/<app>.prompt.md --no-open --no-wait` (`--new` after edits, optional `pdd test --screen URL --drawing PATH [--look]`), then recommend `pdd <story>` to the person.
