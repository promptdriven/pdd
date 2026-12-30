# Screens, mockups, and diagrams

A UI screen prompt uses the standard page ([Prompting](prompting.md)) plus realistic `.ui.svg` mockups — draw one `.ui.svg` per visually distinct screen state (such as empty/setup, active/ready, and error/confirmation) so layout and state changes stay concrete. Keep HTML, CSS, and code out of the prompt — the Prompt Interpreter renders a live screen from prose and mockups.

## 1. Screen prompt layout

1. **Mockup first:** Visible `## Appearance` (`Fidelity: Relational|Measured|Exact` + relative `.ui.svg` links) directly under `**In short**`.
2. **Controls & state in `<details>`:** List controls in `## Controls` (`Control | Tag#id | Takes | Returns | Calls`) with domain `state.*` fields in `Returns` (no wire envelopes). Add a `Display-only:` line for read-only regions, then `## Screen state` (`Field | First value | What the person sees`).
3. **Plain prose body:** Describe first open, every state, and each click/key/submit by visible label (*"**Clear** resets the meter"*). Keep HTML IDs and `state.*` names out of the body; put exact checked text in backticks.

- **Browser events (`handle_event`):** PDD dispatches `{kind, target, value}` — button clicks send `{kind: "button", target, value}` (set `value` to the action name, falling back to `target`), links send `{kind: "link", target, value}`, form submits send `{kind: "submit", target, value: {<field>: <string>}}` (from `FormData` / named inputs), and shortcuts send `{kind: "key", target, value: <ev.key>}` (e.g. `ArrowUp`, `Enter`, `Escape`). Every `handle_event` (including timer ticks) returns the refreshed full screen view alongside updated state — never return an empty view after a state change.
- Every visible control produces a real visible change, and first open (`render({})`) always offers an interactive action.
- State exact deterministic rules (or accept a seed input) whenever items spawn, sort, or vary.
- **Multi-screen apps:** Give each independently opened screen its own prompt and mockups (or keep an in-place multi-view shell inside one prompt). Link peer screens both ways under `## Dependencies` (`<!-- pdd:terminal-screen -->` for intentional exits). When a Story navigates across separate screen prompts, set each step's `entry_path` to the screen prompt being rendered or acted on so the Interpreter uses that screen's rules and markup. For 2+ screens, keep a ~25–30 line `product/design.md` (palette, type, spacing) linked from UI screen prompts under `## Dependencies`.

## 2. Timers

Put `timer: 1000ms` (minimum `1000ms`) on its own line. Track `running` and `run_generation` in `## Screen state` (start/resume sets `running` true and increments `run_generation`; pause/stop sets `running` false) and state one tick in prose.

## 3. Drawing `.ui.svg` mockups

- Save as `views/<state>[--<variant>]__<layout>.ui.svg` with unitless numeric `width`/`height` matching `viewBox` (never `%`). Keep all views of one prompt under 64 KiB total (up to 4 views).
- Match surface: fixed viewport for interactive boards, tools, and dashboards; scrollable flow for marketing/editorial pages.
- Visual craft: clear hierarchy (`<= 4` font sizes), consistent spacing, `>= 4.5:1` contrast, 1px borders/fills (no `<filter>`), `<symbol>`/`<defs>` reuse, sample labels matching prose verbatim, `<g data-context-only="true">` for decorative chrome.
- Clean SVG for `pdd lint`: standard presentation attributes, `<title>`, `<desc>`, `aria-label`; avoid `var(--...)`, `<!DOCTYPE>`/`<!ENTITY>`, comments in `style=`, and `<filter>`.
- **Responsive & errors:** Full-bleed background across phone/tablet/desktop with fluid content inside; separate views (`__phone`, `__tablet`, `__desktop`) when layouts differ (`__phone` previews in a phone frame in Try). Style errors as danger states with plain user messages — never raw internal errors.

Example: [ready__panel.ui.svg](../examples/interactive-app/prompts/views/ready__panel.ui.svg) and [parking-meter.prompt.md](../examples/interactive-app/prompts/parking-meter.prompt.md).

## 4. Screen checks and diagrams

- Start scenarios with `render` (`{"state": {}}`), then send `button`, `key`, `submit`, `link`, or `tick` via `handle_event` (include the active `run_generation` on `tick` steps whenever the prompt uses `timer:` + `run_generation`). Target single-element tag-prefixed `#id` or `data-*` selectors (`button#add-15`, `span#time`; no descendant spaces, combinators, or pseudo-classes), not brittle CSS styling classes that the Interpreter may vary. Assert `html_*` on open and view/status changes, and `/state/...` for state updates. Check responsive layouts externally via `pdd test --screen URL --drawing PATH` instead of fake UI toggles.
- `pdd lint --fix` (or `pdd draw`) generates `.pdd/cards/` SVGs automatically. For non-UI modules with 3+ states or 4+ branches, add a Mermaid `flowchart TD` (4–10 nodes, plain labels, quote punctuation, avoid `end` as a node ID, no `subgraph` or hex styles).
