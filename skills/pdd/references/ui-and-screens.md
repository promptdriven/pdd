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
- **Screen ownership, composite shells, and multi-screen wiring (2+ UI screens).** Give each independently opened screen its own `.prompt.md` and `.ui.svg` mockup under the 64 KiB / 4-view cap — the Prompt Interpreter navigates up to 32 linked screen prompts natively without merging separate screens into one monolith or writing a separate routing manifest. Keep a persistent multi-view shell that switches views or panes in place in **one composite `.prompt.md`** linking multiple scoped `.ui.svg` views under `## Appearance` (never splinter tightly coupled shell, navigation, and viewer state across separate mini-prompts): name each viewer slot and what it displays, specify and check concurrent non-empty state across competing slots so updating one slot never hides or blanks another, and scope every empty-state fallback strictly to its own slot. For multi-screen apps (2+ separate screen prompts):
  - **One home/entry screen:** Designate one home/entry screen and record it in `product/plan.md` and/or root `pdd.json` `"entry"`.
  - **Two-way Markdown links:** Add two-way Markdown links (for example `[Screen Name](sibling.prompt.md)`) on every connected screen because the Prompt Interpreter derives allowed next screens strictly from Markdown links inside the currently active screen's `.prompt.md`. Shared tab or nav-bar screens link every sibling tab, and detail or child screens link back to their parent/origin screen. Mark intentionally terminal screens with `<!-- pdd:terminal-screen -->` (or `terminal: true` in frontmatter); otherwise offline `pdd lint` warns via `ui-unreachable-screen` and `ui-dead-end-screen`. Links to sibling UI screen prompts (`.ui.svg` under `## Appearance` or `kind: screen` in frontmatter) are lightweight navigation edges — excluded from the 64 KiB contract cap, `prompt-dependency-cycle`, and cross-screen port leakage.
  - **Navigation prose, not local flags:** Describe navigation controls between separate screen prompts as opening the linked screen (*"tapping **Settings** opens the `[Settings](settings.prompt.md)` screen"*), never only mutating a local `active_screen` flag.
- **Real observable effects.** Every visible control must change the rendered surface, not just metadata or status banners: tabs and filters update displayed content, and privacy-hide actions blank all protected content in scope (values, diffs, previews, charts, labels).
- **Interactive first open (`render({})`).** Every UI screen prompt's default or fresh state (`render({})`) must offer an interactive way forward — for example, a clickable Sign-In or Start control, or landing directly on Setup — never a dead-end text card with zero actions. Do not mask a dead-end initial state in Story tests by only injecting a pre-authenticated session without also covering a fresh-state `render({})` step.
- **Continuous multi-screen click-through.** Multi-screen slices must wire screen-to-screen navigation cleanly (for example, Sign in → Setup → Main → Detail/Action) and include at least one multi-screen click-through check verifying navigation out from the entry screen and back without dead ends in one live Prompt Interpreter session, not only passing isolated headless JSON files with mocked ports.

## 2. Timers

A screen that changes by itself needs one timer line on its own plain line:

```text
timer: 1000ms
```

- `1000ms` is the shortest interval.
- The timer runs while `running` is true in `## Screen state`. To start or resume it, an action sets `running` to true and adds 1 to `run_generation`. To stop it (such as Pause or game over), set `running` to false.
- Say in plain prose what one tick does.

## 3. Draw the `.ui.svg` mockup

- **Choose the surface type explicitly:**
  - **Single-screen interactive UI (games, calculators):** Fixed viewport keeping the board or working area, feedback, and primary controls in view together without scrolling.
  - **Operational app or cockpit:** Fixed-viewport shell with active panes, navigation, and status; keep frequent controls in reach, avoid outer vertical scroll bloat, and show which inner panes scroll on overflow.
  - **Scrollable marketing, editorial, or landing page:** Natural scrollable document flow (never force `100vh`/`overflow: hidden` on the page) drawn through below-the-fold sections and verified with `pdd test --screen URL --drawing PATH --full-page [--look]`. Include custom SVG illustrations or architecture diagrams where visuals explain the content. Keep skip links visually hidden off-screen until `:focus` reveals them (for example `.sr-only` with a `:focus` override), omit them from the default drawing, and verify keyboard focus reveals the link and activation jumps to main content. Keep sticky or fixed mobile headers compact and match their height to the mobile drawing.
- Save each view next to the prompt as `views/<state>[--<variant>]__<layout>.ui.svg` (`prompts/<part>/views/*.ui.svg` in multi-part repos), linked under `## Appearance` (for example `![Snake board](views/ready__board.ui.svg)`).
- Set explicit unitless numeric `width` and `height` on `<svg>` equal to `viewBox` width and height (for example `viewBox="0 0 390 844" width="390" height="844"`; never `%`) so GitHub renders realistic sizes.
- The mockup owns layout, hierarchy, colors and sample text; the prose owns behavior and real data. Draw only specified controls and widgets, match visible text labels verbatim in `<text>`, and avoid adding unrequested decorative glyphs inside `<text>` button labels (preserve intentional product text and use `<symbol>`/`<use>` vector icons).
- **Visual craft (real app screenshot, never a flat wireframe):**
  - **Hierarchy & spacing:** Clear type ramp (`<= 4` sizes: title `28–34`, card `17–20` semibold, body `15–17`, muted secondary `13–14`, pills `12+`) on an 8-point grid (`8, 12, 16, 24, 32`) with `16–20` side margins and thin dividers instead of boxing every line.
  - **Palette & icons:** One neutral ramp, one accent, and status colors (green/amber/red) for status only (`>= 4.5:1` contrast). Define crisp `24×24` stroke icons once as `<symbol>` in `<defs>` and place via `<use href="#id">`. Fill the frame with 3–5 realistic items (or shorten the `viewBox`).
  - **Depth & chrome:** Use `1px` borders, gradients or subtle offset rects (never `<filter>` or `feDropShadow`). Reuse a `<pattern>` tile or `<defs>`/`<use>` for repetitive grids, cells, or boards (never commit temporary helper scripts). Wrap decorative chrome or sibling-owned regions in `<g data-context-only="true">`. Set shared `font-family` and paint attributes once on a parent `<g>` and keep `<style>` selectors simple (tag, `.class`, `#id`). Visually inspect the rendered SVG when a local viewer is available.
- For 2+ screen apps, write a ~25–30 line `product/design.md` (palette, type ramp, spacing, radii, icon style) before drawing views for shared visual consistency. UI screen prompts that reference `.ui.svg` mockups under `## Appearance` must link `product/design.md` under `## Dependencies` (for example `[Design](../../product/design.md)`) so it stays included in the runtime upload closure; keep `product/design.md` short (~25–30 lines) because linked Markdown counts toward the 64 KiB cap. Non-UI prompts and contracts do not link `product/design.md`.
- Cover every important state (empty, error, overlay, game over): draw additional `.ui.svg` views whenever empty, error, overlay, layout, focus, or contrast states need visual review, and describe simple text- or value-only changes in prose. Place each error next to its control, and name regions with `<title>`, `<desc>` and `aria-label`.
- **SVG allowlist & rejected traps:** elements `svg`, `g`, `defs`, `title`, `desc`, `rect`, `circle`, `ellipse`, `line`, `polyline`, `polygon`, `path`, `text`, `tspan`, `linearGradient`, `radialGradient`, `stop`, `clipPath`, `mask`, `pattern`, `use`, `symbol`, `a`, `image`, `style`. Presentation attributes preferred; `style=` allows only `fill`, `fill-opacity`, `stroke`, `stroke-width`, `stroke-opacity`, `opacity`, `font-size`, `font-weight`, `font-family`, `font-style`, `text-anchor`, `text-decoration`, `display`, `visibility`. Never use the 4 rejected SVG lint traps: `var(--...)` CSS custom properties, `<!DOCTYPE>`/`<!ENTITY>` declarations, `/* */` comments inside `style=`, or unallowlisted `data-*`/`aria-*` attributes in `.ui.svg` mockups (only `data-context-only`, `data-role`, `data-scope="context-only"`, `aria-label`, `aria-hidden`, `aria-labelledby`, and `aria-describedby` are allowed — never `aria-disabled` or `aria-live`; this restriction applies only to `.ui.svg` mockups, never production HTML).
- Keep all views of one prompt under **64 KiB** total (runtime reads at most 4; with more, add a `phase` field matching filenames). `pdd lint` checks filename case, inert XML and `viewBox` offline.
- **Fidelity:** Declare **Relational**, **Measured** or **Exact**. `pdd test --screen URL --drawing PATH [--look] [--full-page]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 4. Run and test the screen

- Run the screen live on the Prompt Interpreter with `pdd prompts/<app>.prompt.md --page` (sessions refresh on their own after prompt edits; on a headless machine add `--no-open` to print the URL instead of opening a browser, and do not re-run with `--no-wait` in a loop; `pdd mcp` also exposes interactive tools when asked).
- A Story opens the screen with a `render` step and sends each click, key, form or timer tick as a `handle_event` step ([stories.md](stories.md)).
- **No test-control leakage.** Never add headless test controls (such as `Desktop | Tablet | Mobile` viewport-preset buttons or contrast/overlay test toggles) to Story criteria, public `contracts/*.md`, prompts, or user-facing navigation. Sweep responsive viewports externally against the real app (or `pdd <PROMPT.md> --serve` in Prompt Space) using `pdd test --screen URL --drawing PATH [--full-page] [--look]` per target viewport or a headless browser test.
- **Spatial and XR apps.** Verify spatial/XR cockpits and panels in Prompt Space and CI through a web-app surface preview (`pdd <PROMPT.md> --serve` and `pdd test --screen`) plus non-interactive runtime Stories (`pdd test`) rather than requiring a native Android XR app or emulator build.
- Keep Prompt Interpreter URLs private and never invent expected values ([SKILL.md](../SKILL.md) Step 3).
