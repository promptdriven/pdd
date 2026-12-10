# UI screens: prose and a mockup

A UI screen is a prompt in plain prose plus a realistic `.ui.svg` mockup. The prose says what the screen does. The mockup shows how it looks. The runtime writes the HTML and CSS. Backends, APIs, CLIs and daemons have no screen. For a complete example, see [examples/ui-screen-snake](https://github.com/promptdriven/pdd/tree/main/examples/ui-screen-snake).

## 1. Write the screen in prose

- Say what the person sees at first open and in every other state, and what each control does. Use exact words and numbers.
- Name each state field and HTML id that the Story checks. A check also matches the HTML tag, so name it: "the score is a span with id `score`".
- Give every action a button whose `value` matches its action name, and read button actions from `event.value` (falling back to `event.target` when `value` is null) so interactive triggers work consistently. A key can repeat an action; name keys by browser name, such as `ArrowUp`, `Enter`, `Escape` or `p`.
- When the screen spawns, picks or orders items that can vary (where a new item goes, generated ids, ties), state the exact deterministic rule in the prose, or accept a seed or fixed input in test mode. Otherwise, check the invariant in the scenario (for example, "one new item in an empty slot"), not a hard-coded random position. A check on a random position can fail even when the screen is right.
- Give each separate screen its own prompt and mockup. List the other screen prompts under `## Dependencies` of the first screen.

## 2. Timers

A screen that changes by itself needs one timer line. Write it exactly like this, as its own plain line:

```text
timer: 1000ms
```

- 1000 ms is the shortest interval.
- The timer runs while the state field `running` is true. To start or resume it, an action sets `running` to true and adds 1 to `run_generation`. To stop it, for example on Pause or game over, set `running` to false.
- Say in prose what one tick does.

## 3. Draw the mockup

- Save it next to the prompt as `views/<state>[--<variant>]__<layout>.ui.svg` (`prompts/<part>/views/*.ui.svg` in multi-part repos). Place `## Appearance` directly after the opening one-line summary (before `## Domain decisions` and controls), with the Fidelity line and image syntax under that heading, for example `![Snake board](views/ready__board.ui.svg)`.
- Set explicit unitless numeric `width` and `height` attributes on `<svg>` equal to the `viewBox` width and height (for example `viewBox="0 0 390 844" width="390" height="844"`; never `%`) so GitHub renders mobile and desktop mockups at realistic size.
- The mockup owns layout, hierarchy, colors and sample text. The prose owns behavior and real data.
- Make it look like a real app screenshot, not a flat wireframe:
  - **Type scale, not one size.** Large screen title `28–34`, section/card title `17–20` semibold, body `15–17`, secondary `13–14` in a muted color, captions and pills `12` or more, buttons `15–17` semibold. Use at most 4 text sizes on a screen.
  - **Spacing on an 8-point grid** (`8, 12, 16, 24, 32`). Use `16–20` side margins. Group related rows with whitespace and thin hairline dividers instead of putting every line in its own filled box.
  - **Deliberate palette.** Pick one neutral ramp, one accent, and status colors (green, amber, red) for status only — chosen for the product rather than defaulting blindly to dark Tailwind slate (`#0f172a`/`#2563eb`). Keep body text contrast at least `4.5:1`.
  - **Crisp vector icons.** Draw simple `24×24` stroke icons with `<path>`, define each once as a `<symbol>` in `<defs>`, and place it with `<use href="#id">`. Give list rows and status pills an icon or status dot.
  - **Device chrome in context-only groups.** Draw the device status bar and home indicator (mobile) or window bar (desktop) inside `<g data-context-only="true">` so `pdd test --screen` ignores decorative chrome. Draw the real app navigation bars the prompt describes.
  - **Fill the frame.** Show 3–5 realistic items and avoid leaving the lower third blank; if a screen is short, make the `viewBox` shorter.
  - **Depth without `<filter>`.** `<filter>` and `feDropShadow` are not in the hosted runtime allowlist. Create elevation with subtle `1px` borders (`stroke-opacity`), `linearGradient` surfaces, or a second rect offset `2px` lower at ~4% opacity. Use one corner radius per component kind (cards `16`, buttons `10`, pills fully round).
  - **Keep files compact.** Set `font-family` and shared paint attributes once on a parent `<g>` rather than repeating them on every `<text>`. Keep `<style>` selectors simple (tag, `.class`, or `#id` only). Visually inspect the rendered SVG at full and thumbnail size when a local image renderer or viewer is available; skip rendering when headless without one (do not waste turns probing missing image packages).
- For multi-screen UI products (2 or more screen prompts), optionally keep a short ~25–30 line `product/design.md` (hex palette, type ramp, spacing, radii, icon style, tone) so every screen shares one look; prompts and contracts never link `product/design.md` (0 bytes added to the 64 KiB cap).
- Cover every important state, such as empty, error and game over. Draw it, or say how it differs from a drawn view. Put each error next to its control.
- Name regions with `<title>`, `<desc>` and `aria-label`. Mark regions that other prompts own with `data-context-only="true"`.
- The runtime accepts only an allowlist of SVG features: the elements `svg`, `g`, `defs`, `title`, `desc`, `rect`, `circle`, `ellipse`, `line`, `polyline`, `polygon`, `path`, `text`, `tspan`, `linearGradient`, `radialGradient`, `stop`, `clipPath`, `mask`, `pattern`, `use`, `symbol`, `a`, `image` and `style` (never `<filter>` or `feDropShadow`), with common shape, text and paint attributes. Set looks with presentation attributes; a `style=` attribute may set only `fill`, `fill-opacity`, `stroke`, `stroke-width`, `stroke-opacity`, `opacity`, `font-size`, `font-weight`, `font-family`, `font-style`, `text-anchor`, `text-decoration`, `display` and `visibility`.
- Keep the views of one prompt under 64 KiB in total. The runtime reads at most 4. With more, add a state field `phase` that matches the file names.
- `pdd lint` checks file-name case, inert XML and `viewBox` offline.
- **Illustrative vs. comparison reference:** declare fidelity (**Relational**, **Measured**, or **Exact**). `pdd test --screen URL --drawing PATH [--look]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 4. Run and test the screen

- `pdd prompts/<app>.prompt.md` opens the screen. Add `--new` after a prompt change.
- A Story opens the screen with a `render` step. It sends each click, key, form or timer tick as a `handle_event` step. [stories.md](stories.md) shows the event shapes.
- Before the pre-code pause, you can check the live screen with the `pdd mcp` Prompt Interpreter tools or `pdd prompts/<app>.prompt.md --no-open --no-wait`.
- **Link privacy & approvals:** keep Prompt Interpreter URLs private (never paste into files, PRs, issues, or shared channels). Only the person saves cases or approves expected values — never call `try_save_case` or invent expected values.
