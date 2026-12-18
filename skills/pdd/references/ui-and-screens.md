# UI screens: what the person sees, then what each tap does

A UI screen prompt has the same page as every prompt ([prompting.md §1](prompting.md#1-the-page-a-fixed-top-and-a-plain-body)), plus a realistic `.ui.svg` mockup. It carries no HTML, CSS or code — the Prompt Interpreter reads the prose and mockup and renders a live working screen.

## 1. The screen page: mockup, block and plain prose

- **The mockup comes first.** Put a visible `## Appearance` (Fidelity line and `.ui.svg` views) between `**In short**` and the card image. The runtime finds mockups only under that heading.
- **The block holds the selectors and the state.** Inside `<details><summary>Inputs, outputs &amp; dependencies</summary>`, list every interactive control in one `## Controls` table with both its HTML tag and id (Story checks match both). List domain `state.*` fields (or navigation outcomes) in `Returns` — never mention `{ html, state }` wire envelopes in `Returns` or the prompt body. Name display-only regions in one line under the table, and map any form field whose request field has a different name there too. Then list each state field in `## Screen state` with its first value and what the person sees for it.

```markdown
## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Board squares | `button#cell-0` .. `button#cell-8` | `click` | `state.board`, `state.turn` | — |
| New Game | `button#new-game` | `click` | `state.board`, `state.turn` | — |

Display-only: status line `p#status`.

## Screen state

| Field | First value | What the person sees |
|---|---|---|
| `state.board` | 9 empty squares | the board |
| `state.turn` | `"X"` | the status line: `Player X's turn` |
```

- **The body speaks in what the person sees.** Open with one short real run of a named person, then describe what is on screen at first open, in every other state, and what each tap, key or form does. Name each control by its visible label (*"**New Game** clears the board"*). Keep HTML ids, `state.*` names and code out of the body. Put each exact visible text in backticks, word for word. When a first value depends on loaded data, name the field in the block and state the rule in plain words in the body.
- **Say what a tap never does** when that is the point of the screen (*"Opening a card never sends a reply"*).
- **Buttons, keys and deterministic items.** Give every action a button whose `value` matches its action name, and read button actions from `event.value` (falling back to `event.target` when `value` is null). A key may repeat a button action; name keys by browser name (`ArrowUp`, `Enter`, `Escape`, `p`). When the screen spawns, picks or orders items that can vary, state the exact deterministic rule in prose or accept a seed/fixed input in test mode (otherwise assert the invariant in the scenario, not a random slot).
- **One screen per prompt.** Give each separate screen its own prompt and mockup, list sibling screen prompts under `## Dependencies` of the screen that opens first, and link `product/design.md` (for example `- [Design](../product/design.md)` or `- [Design](../../product/design.md)`) under `## Dependencies` of every UI screen prompt.

## 2. Timers

A screen that changes by itself needs one timer line on its own plain line:

```text
timer: 1000ms
```

- `1000ms` is the shortest interval.
- The timer runs while `running` is true in `## Screen state`. To start or resume it, an action sets `running` to true and adds 1 to `run_generation`. To stop it (such as Pause or game over), set `running` to false.
- Say in plain prose what one tick does.

## 3. Draw the `.ui.svg` mockup

- Save each view next to the prompt as `views/<state>[--<variant>]__<layout>.ui.svg` (`prompts/<part>/views/*.ui.svg` in multi-part repos), linked under `## Appearance` (for example `![Snake board](views/ready__board.ui.svg)`).
- Set explicit unitless numeric `width` and `height` on `<svg>` equal to `viewBox` width and height (for example `viewBox="0 0 390 844" width="390" height="844"`; never `%`) so GitHub renders realistic sizes.
- The mockup owns layout, hierarchy, colors and sample text; the prose owns behavior and real data. Draw only specified controls and widgets, match visible text labels verbatim in `<text>`, and avoid adding unrequested decorative glyphs inside `<text>` button labels (preserve intentional product text and use `<symbol>`/`<use>` vector icons).
- **Visual craft (real app screenshot, never a flat wireframe):**
  - **Hierarchy & spacing:** Clear type ramp (`<= 4` sizes: title `28–34`, card `17–20` semibold, body `15–17`, muted secondary `13–14`, pills `12+`) on an 8-point grid (`8, 12, 16, 24, 32`) with `16–20` side margins and thin dividers instead of boxing every line.
  - **Palette & icons:** One neutral ramp, one accent, and status colors (green/amber/red) for status only (`>= 4.5:1` contrast). Define crisp `24×24` stroke icons once as `<symbol>` in `<defs>` and place via `<use href="#id">`. Fill the frame with 3–5 realistic items (or shorten the `viewBox`).
  - **Depth & chrome:** Use `1px` borders, gradients or subtle offset rects (never `<filter>` or `feDropShadow`). Reuse a `<pattern>` tile or `<defs>`/`<use>` for repetitive grids, cells, or boards (never commit temporary helper scripts). Wrap decorative chrome or sibling-owned regions in `<g data-context-only="true">`. Set shared `font-family` and paint attributes once on a parent `<g>` and keep `<style>` selectors simple (tag, `.class`, `#id`). Visually inspect the rendered SVG when a local viewer is available.
- **Shared design tokens (`product/design.md`):** For any UI app (1+ screen with visual styling), write a concise (~25–30 line) `product/design.md` up front before drawing views and link it under `## Dependencies` of every UI screen prompt (for example `- [Design](../product/design.md)` or `- [Design](../../product/design.md)`) so it stays inside the runtime upload closure and is read by the Prompt Interpreter. Keep `product/design.md` short because linked Markdown counts toward each prompt's **64 KiB** cap (`pdd lint` warns with `ui-missing-design-link` if `product/design.md` exists and a UI screen prompt omits it under `## Dependencies`). Non-UI prompts and contracts still never link `README.md` or `product/*.md`, and UI prompts never link `README.md` or other `product/*.md` files.

```markdown
# Design tokens

- **Canvas & surfaces:** page `#F8FAFC`, card `#FFFFFF`, border `1px solid #E2E8F0`
- **Text hierarchy:** primary `#0F172A`, secondary `#475569`, muted `#64748B`
- **Accent & status:** primary `#2563EB` (hover `#1D4ED8`), success `#15803D`, warn `#B45309`, error `#B91C1C`
- **Typography:** `Inter, system-ui, sans-serif`; title `28px/700`, card `18px/600`, body `15px/400`, muted `13px/400`, pill `12px/600`
- **Spacing & radii:** 8pt scale (`8, 12, 16, 24, 32`), page gutter `20px`, card radius `12px`, control radius `8px`, pill `999px`
- **Primary button:** fill `#2563EB`, text `#FFFFFF`, height `40px`, radius `8px`, disabled opacity `0.5`
- **Error banner:** surface `#FEF2F2`, border `1px solid #FECACA`, text `#991B1B`, radius `8px`, `12px 16px` padding
```
- Cover every important state (empty, error, overlay, game over): draw additional `.ui.svg` views whenever empty, error, overlay, layout, focus, or contrast states need visual review, and describe simple text- or value-only changes in prose. Place each error next to its control, and name regions with `<title>`, `<desc>` and `aria-label`.
- **SVG allowlist & rejected traps:** elements `svg`, `g`, `defs`, `title`, `desc`, `rect`, `circle`, `ellipse`, `line`, `polyline`, `polygon`, `path`, `text`, `tspan`, `linearGradient`, `radialGradient`, `stop`, `clipPath`, `mask`, `pattern`, `use`, `symbol`, `a`, `image`, `style`. Presentation attributes preferred; `style=` allows only `fill`, `fill-opacity`, `stroke`, `stroke-width`, `stroke-opacity`, `opacity`, `font-size`, `font-weight`, `font-family`, `font-style`, `text-anchor`, `text-decoration`, `display`, `visibility`. Never use the 4 rejected SVG lint traps: `var(--...)` CSS custom properties, `<!DOCTYPE>`/`<!ENTITY>` declarations, `/* */` comments inside `style=`, or unallowlisted `data-*`/`aria-*` attributes in `.ui.svg` mockups (only `data-context-only`, `data-role`, `data-scope="context-only"`, `aria-label`, `aria-hidden`, `aria-labelledby`, and `aria-describedby` are allowed — never `aria-disabled` or `aria-live`; this restriction applies only to `.ui.svg` mockups, never production HTML).
- Keep all views of one prompt under **64 KiB** total (runtime reads at most 4; with more, add a `phase` field matching filenames). `pdd lint` checks filename case, inert XML and `viewBox` offline.
- **Fidelity:** Declare **Relational**, **Measured** or **Exact**. `pdd test --screen URL --drawing PATH [--look]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 4. Run and test the screen

- Run the screen live on the Prompt Interpreter with `pdd prompts/<app>.prompt.md --page` (sessions refresh on their own after prompt edits; on a headless machine add `--no-open` to print the URL instead of opening a browser, and do not re-run with `--no-wait` in a loop; `pdd mcp` also exposes interactive tools when asked).
- A Story opens the screen with a `render` step and sends each click, key, form or timer tick as a `handle_event` step ([stories.md](stories.md)).
- Keep Prompt Interpreter URLs private and never invent expected values ([SKILL.md](../SKILL.md) Step 3).
