# UI screens: prose and `.ui.svg` mockups

A UI screen is a prompt in plain prose plus a realistic `.ui.svg` mockup. The prompt does not carry HTML, CSS, or code — the Prompt Interpreter reads the prose and mockup and renders a live working screen.

## 1. Write the screen in prose

- Say what the person sees at first open and in every other state, and what each control does. Use exact words and numbers.
- Name each state field and HTML id that the Story checks. A check also matches the HTML tag, so name it: "the score is a span with id `score`".
- Give every action a button whose `value` matches its action name, and read button actions from `event.value` (falling back to `event.target` when `value` is null) so interactive triggers work consistently. A key can repeat an action; name keys by browser name, such as `ArrowUp`, `Enter`, `Escape` or `p`.
- When the screen spawns, picks or orders items that can vary (where a new item goes, generated ids, ties), state the exact deterministic rule in the prose, or accept a seed or fixed input in test mode. Otherwise, check the invariant in the scenario (for example, "one new item in an empty slot"), not a hard-coded random position.
- Give each separate screen its own prompt and mockup. List the other screen prompts under `## Dependencies` of the first screen.

## 2. Timers

A screen that changes by itself needs one timer line on its own plain line:

```text
timer: 1000ms
```

- 1000 ms is the shortest interval.
- The timer runs while the state field `running` is true. To start or resume it, an action sets `running` to true and adds 1 to `run_generation`. To stop it (e.g., Pause or game over), set `running` to false.
- Say in prose what one tick does.

## 3. Draw the mockup

- Save it next to the prompt as `views/<state>[--<variant>]__<layout>.ui.svg` (`prompts/<part>/views/*.ui.svg` in multi-part repos). Place `## Appearance` directly after the opening summary, with the Fidelity line and image link under that heading, e.g. `![Snake board](views/ready__board.ui.svg)`.
- Set explicit unitless numeric `width` and `height` attributes on `<svg>` equal to `viewBox` width and height (e.g., `viewBox="0 0 390 844" width="390" height="844"`; never `%`) so GitHub renders realistic sizes.
- The mockup owns layout, hierarchy, colors, and sample text; the prose owns behavior and real data.
- Make it look like a real app screenshot, not a flat wireframe:
  - **Hierarchy & spacing:** Clear type ramp (`<= 4` sizes: title `28–34`, card `17–20` semibold, body `15–17`, muted secondary `13–14`, pills `12+`) on an 8-point grid (`8, 12, 16, 24, 32`) with `16–20` side margins and thin dividers instead of boxing every line.
  - **Palette & icons:** One neutral ramp, one accent, and status colors (green/amber/red) for status only (`>= 4.5:1` contrast). Define crisp `24×24` stroke icons once as `<symbol>` in `<defs>` and place via `<use href="#id">`. Fill the frame with 3–5 realistic items (or shorten the `viewBox`).
  - **Depth & chrome:** `<filter>` and `feDropShadow` are not allowed — use `1px` borders, gradients, or subtle offset rects. Wrap decorative device chrome or sibling-owned regions in `<g data-context-only="true">`. Set shared `font-family` and paint attributes once on a parent `<g>` and keep `<style>` selectors simple (tag, `.class`, `#id`). Visually inspect the rendered SVG when a local viewer is available; skip rendering when headless without one.
- For multi-screen UI products (2+ screen prompts), optionally keep a ~25–30 line `product/design.md` (palette, type ramp, spacing, radii, icon style) so every screen shares one look; prompts and contracts never link `product/design.md` (0 bytes added to the 64 KiB cap).
- Cover every important state (empty, error, game over) by drawing it or stating how it differs. Put each error next to its control. Name regions with `<title>`, `<desc>`, and `aria-label`.
- **SVG allowlist:** elements `svg`, `g`, `defs`, `title`, `desc`, `rect`, `circle`, `ellipse`, `line`, `polyline`, `polygon`, `path`, `text`, `tspan`, `linearGradient`, `radialGradient`, `stop`, `clipPath`, `mask`, `pattern`, `use`, `symbol`, `a`, `image`, `style` (never `<filter>` or `feDropShadow`). Presentation attributes preferred; `style=` allows only `fill`, `fill-opacity`, `stroke`, `stroke-width`, `stroke-opacity`, `opacity`, `font-size`, `font-weight`, `font-family`, `font-style`, `text-anchor`, `text-decoration`, `display`, `visibility`.
- Keep all views of one prompt under 64 KiB total (runtime reads at most 4; with more, add a `phase` state field matching filenames). `pdd lint` checks filename case, inert XML, and `viewBox` offline.
- **Fidelity:** Declare **Relational**, **Measured**, or **Exact**. `pdd test --screen URL --drawing PATH [--look]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 4. Run and test the screen

- `pdd prompts/<app>.prompt.md` runs the screen live on the Prompt Interpreter (add `--new` after a prompt change, or `--no-open --no-wait` for headless checks; `pdd mcp` also exposes interactive Prompt Interpreter tools when the person asks).
- A Story opens the screen with a `render` step and sends each click, key, form, or timer tick as a `handle_event` step ([stories.md](stories.md)).
- Keep Prompt Interpreter URLs private and never invent expected values ([SKILL.md](../SKILL.md) Step 3).
