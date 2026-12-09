# UI screens: prose and a mockup

A UI screen is a prompt in plain prose plus a realistic `.ui.svg` mockup. The prose says what the screen does. The mockup shows how it looks. The runtime writes the HTML and CSS. Backends, APIs, CLIs and daemons have no screen. For a complete example, see [examples/ui-screen-snake](https://github.com/promptdriven/pdd/tree/main/examples/ui-screen-snake).

## 1. Write the screen in plain prose + one Controls table

- **Why first:** Open right under `# Title` with 2–3 sentences stating what the person does on this screen and why its layout or guardrails matter, followed immediately by `## Appearance` with the `.ui.svg` view(s).
- **Behavior in visible labels only:** Describe what the person sees at first open and in every other state, and what happens when they tap, type, or submit. Refer to controls by their **visible label** (e.g., *"Clicking **New Game** resets the board"* or *"Submitting **Link computer** without checking **I understand** shows the warning"*). Keep **zero CSS selector soup** (`button#open-item-<id>`, `form#pairing-form`, `h1#screen-title`) and **zero code expressions** (`===`, `!==`, `fields.x === "yes"`) inside behavior prose.
- **One compact Controls table at the bottom:** List every Story-checked HTML element and state hook once at the end of the screen prompt (include the HTML tag because Story checks match tag + id):

```markdown
## Controls

| Control | Tag#id | State / Action |
|---|---|---|
| Status line | `p#status` | Shows `"Player X's turn"`, `"Player O's turn"`, winner, or `"Draw!"` |
| Board squares | `button#cell-0` .. `button#cell-8` | Places current mark on click |
| New Game | `button#new-game` | Clears the board and resets turn to `X` |
```

- Give every action a button; a key may repeat it (name keys by browser name: `ArrowUp`, `Enter`, `Escape`, `p`).
- When the screen spawns, picks, or orders items that can vary, state the exact deterministic rule in prose or accept a seed/fixed input in test mode (otherwise assert the invariant in the scenario, not a random slot).
- Give each separate screen its own prompt and mockup; list sibling screen prompts under `## Dependencies` of the first screen.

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
  - **Depth & chrome:** `<filter>` and `feDropShadow` are not allowed — use `1px` borders, gradients, or subtle offset rects. Wrap decorative device chrome or sibling-owned regions in `<g data-context-only="true">`. Set shared `font-family` and paint attributes once on a parent `<g>` and keep `<style>` selectors simple (tag, `.class`, `#id`).
- For multi-screen UI products (2+ screen prompts), optionally keep a ~25–30 line `product/design.md` (palette, type ramp, spacing, radii, icon style) so every screen shares one look; prompts and contracts never link `product/design.md` (0 bytes added to the 64 KiB cap).
- Cover every important state (empty, error, game over) by drawing it or stating how it differs. Put each error next to its control. Name regions with `<title>`, `<desc>`, and `aria-label`.
- **SVG allowlist:** elements `svg`, `g`, `defs`, `title`, `desc`, `rect`, `circle`, `ellipse`, `line`, `polyline`, `polygon`, `path`, `text`, `tspan`, `linearGradient`, `radialGradient`, `stop`, `clipPath`, `mask`, `pattern`, `use`, `symbol`, `a`, `image`, `style` (never `<filter>` or `feDropShadow`). Presentation attributes preferred; `style=` allows only `fill`, `fill-opacity`, `stroke`, `stroke-width`, `stroke-opacity`, `opacity`, `font-size`, `font-weight`, `font-family`, `font-style`, `text-anchor`, `text-decoration`, `display`, `visibility`.
- Keep all views of one prompt under 64 KiB total (runtime reads at most 4; with more, add a `phase` state field matching filenames). `pdd lint` checks filename case, inert XML, and `viewBox` offline.
- **Fidelity:** Declare **Relational**, **Measured**, or **Exact**. `pdd test --screen URL --drawing PATH [--look]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 4. Try and test the screen

- `pdd prompts/<app>.prompt.md` opens the screen (add `--new` after a prompt change, or `--no-open --no-wait` for headless checks; `pdd mcp` also exposes `try_open`, `try_state`, `try_run`, `try_check`, and `try_save_case` only when the person asks).
- A Story opens the screen with a `render` step and sends each click, key, form, or timer tick as a `handle_event` step ([stories.md](stories.md)).
- Keep Prompt Interpreter URLs private and never invent expected values ([SKILL.md](../SKILL.md) Step 3).
