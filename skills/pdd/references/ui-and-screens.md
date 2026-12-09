# UI screens: prose and a mockup

A UI screen is a prompt in plain prose plus a realistic `.ui.svg` mockup. The prose says what the screen does. The mockup shows how it looks. The runtime writes the HTML and CSS. Backends, APIs, CLIs and daemons have no screen. For a complete example, see [examples/ui-screen-snake](https://github.com/promptdriven/pdd/tree/main/examples/ui-screen-snake).

## 1. Write the screen in prose

- Say what the person sees at first open and in every other state, and what each control does. Use exact words and numbers.
- Name each state field and HTML id that the Story checks. A check also matches the HTML tag, so name it: "the score is a span with id `score`".
- Give every action a button. A key can repeat it. Name keys by browser name, such as `ArrowUp`, `Enter`, `Escape` or `p`.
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
- Make it look real: believable sample data, text of 16 px or more, one palette with clear contrast, one main focus, tabs for separate views, and charts with labeled axes and a legend.
- Cover every important state, such as empty, error and game over. Draw it, or say how it differs from a drawn view. Put each error next to its control.
- Name regions with `<title>`, `<desc>` and `aria-label`. Mark regions that other prompts own with `data-context-only="true"`.
- The runtime accepts only an allowlist of SVG features: the elements `svg`, `g`, `defs`, `title`, `desc`, `rect`, `circle`, `ellipse`, `line`, `polyline`, `polygon`, `path`, `text`, `tspan`, `linearGradient`, `radialGradient`, `stop`, `clipPath`, `mask`, `pattern`, `use`, `symbol`, `a`, `image` and `style`, with common shape, text and paint attributes. Set looks with presentation attributes; a `style=` attribute may set only `fill`, `fill-opacity`, `stroke`, `stroke-width`, `stroke-opacity`, `opacity`, `font-size`, `font-weight`, `font-family`, `font-style`, `text-anchor`, `text-decoration`, `display` and `visibility`.
- Keep the views of one prompt under 64 KiB in total. The runtime reads at most 4. With more, add a state field `phase` that matches the file names.
- `pdd lint` checks file-name case, inert XML and `viewBox` offline.
- **Illustrative vs. comparison reference:** declare fidelity (**Relational**, **Measured**, or **Exact**). `pdd test --screen URL --drawing PATH [--look]` matches every visible non-`context-only` `id` and `<text>` literally, so comparison drawings must match seeded preview values.

## 4. Try and test the screen

- `pdd prompts/<app>.prompt.md` opens the screen. Add `--new` after a prompt change.
- A Story opens the screen with a `render` step. It sends each click, key, form or timer tick as a `handle_event` step. [stories.md](stories.md) shows the event shapes.
- Before the pre-code pause, you can check the live screen with the `pdd mcp` try tools or `pdd prompts/<app>.prompt.md --no-open --no-wait`.
- **Link privacy & approvals:** keep Prompt Interpreter URLs private (never paste into files, PRs, issues, or shared channels). Only the person saves cases or approves expected values — never call `try_save_case` or invent expected values.
