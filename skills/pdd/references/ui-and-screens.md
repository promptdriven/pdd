# UI screens: what the person sees and what each action does

Read when writing or editing any screen prompt or `.ui.svg` view. A screen prompt follows [Prompting §1](prompting.md#1-the-page-a-fixed-top-and-a-plain-body) plus realistic `.ui.svg` views and carries no markup, styles, or code. The Prompt Interpreter previews every screen as a web page regardless of target platform (web, mobile, desktop, kiosk, terminal, watch, TV, embedded display); declared `Tag#id` selectors map to native test hooks in Code Space ([Verification §3](verification.md#3-native-test-strategy-by-work-kind)).

## 1. The screen page: views, block, and plain prose

- Views first: put visible `## Appearance` between `**In short**` and the card image with `Fidelity: Relational` (or `Measured`/`Exact` when requested) and relative `.ui.svg` links.
- Selectors and pinned text in `<details>`: list interactive controls in `## Controls` with rendered HTML `Tag#id` (`button#send`, `input#email`), putting domain `state.*` fields or destinations in `Returns` (omit wire envelopes). Name display-only regions and form mappings below `## Controls`, then list every state field in `## Screen state` with initial value and pinned text.

```markdown
## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Email | `input#email` | `text` | `state.email` | — |
| Role | `select#role` | `change` | `state.role` | — |
| Send invite | `button#send` | `click` | `state.pending_count`, `state.status` | `invites.send` |

Display-only: status `p#status`, pending counter `span#pending-count`.

## Screen state

| Field | First value | What the person sees |
|---|---|---|
| `state.email` | `""` | empty email input |
| `state.role` | `"Member"` | `Member` selected |
| `state.pending_count` | `0` | `span#pending-count` shows `0 pending` (template `{n} pending`) |
| `state.status` | `"Ready"` | `p#status` shows `Ready`, `Invite sent to {email}`, or `Enter a valid email` |
```

- **Pin every checked text:** in `## Screen state`, pin the exact displayed string or template (e.g., `` `{n} pending` ``) for every element asserted by `html_text`. Separate static labels from dynamic values when both are checked; for unpinned composite text, pair `contains` with an exact `/state/...` check. Declared `Tag#id` entries (`span#pending-count`, `p#status`, `button#send`) are rendered HTML elements, not SVG `<text>` or `<rect>` tags from `.ui.svg` views.
- Plain user prose: open with a short run by a named person, then describe first open, distinct states, and controls by visible label (**Send invite**). Keep `Tag#id`, `state.*`, and operation headings (`render`, `handle_event`) out of the body. State what an action does not do when that matters (*"Previewing a draft does not send it"*).
- Interactive first open (`render({})`): fresh open always offers an enabled action (start, sign-in, or setup), not a dead-end card; cover fresh `render({})` in at least one Story even when others seed a session.
- Visible effects and actions: filters update displayed items, tabs switch panes, and hide/mask actions blank every protected value in scope. Name the action, not the gesture or device (swipes, voice, long presses, physical keys become named controls or plain-input ops; native adapters bind physical input). For varying ordering or spawns, state a deterministic rule or accept a seed/input.
- Ownership and navigation: give each independently opened screen its own prompt and views; keep in-place panes in one prompt and verify updating one pane preserves the others. Set `"entry"` in `pdd.json` and link reachable screens bidirectionally under `## Dependencies` (up to 32 screens; mark deliberate exits `<!-- pdd:terminal-screen -->`).

## 2. Timers and shared design

A screen that updates on a schedule puts `timer: 1000ms` on its own line (`1000ms` minimum). It runs while `state.running` is true; starting/resuming sets `running` true and increments `run_generation`; pausing/stopping sets `running` false. Describe one tick in prose.

For 2+ screens, write a ~25–30 line `product/design.md` (palette, type scale, spacing, radii, icon style) before drawing views. Screen prompts with `.ui.svg` views link it under `## Dependencies` (counts toward `64 KiB`); single-screen apps, non-UI prompts, and contracts omit it.

## 3. Draw realistic `.ui.svg` views

- Choose surface layout explicitly: **fixed working area** (canvas, workspace, board, calculator — scales to fit without outer scrolling), **operational shell** (fixed viewport with active panes, navigation, scrolling inner panes), or **scrollable document** (landing, editorial, catalog — natural flow drawn below the fold, checked with `--full-page`).
- Save views beside the prompt as `views/<state>[--<variant>]__<layout>.ui.svg` (`prompts/<part>/views/*.ui.svg` in multi-part repos), linked under `## Appearance`, with unitless `width` and `height` matching `viewBox` (e.g., `viewBox="0 0 1280 800" width="1280" height="800"`).
- **Visual craft — real app screenshot, never a flat wireframe:** a reader should recognize the screen with its title hidden.
  - Content and realism: draw every control in `## Controls` with its exact label; fill lists, feeds, or tables with 3–5 realistic items (or size `viewBox` to fit); illustrate the real subject (chart, map, form, timeline, canvas); omit unspecified widgets and stray glyphs inside button `<text>` labels.
  - Distinct per-screen and per-state layouts: keep one `.ui.svg` when state changes happen in place on the same layout (status, counters, pause/resume, selection, validation) rather than creating separate phase drawings for the same layout; draw another `.ui.svg` only when layout structure genuinely changes (empty state, modal, distinct error screen, focus/contrast mode, wider device layout). Give each screen its own layout instead of copying one template across screens with swapped words.
  - Hierarchy and spacing: clear type ramp (at most 4 sizes; phone-width reference title `28–34`, heading `17–20` semibold, body `15–17`, secondary `13–14`, badges `12+`, scaled proportionally for wider canvases) on an 8-point grid (`8, 12, 16, 24, 32`) with generous margins and thin dividers instead of boxing every row.
  - Palette, contrast, and icons: one neutral ramp, one accent, and status colors (green success, amber warning, red danger) at `>= 4.5:1` contrast. Define `24×24` stroke icons once as `<symbol>` in `<defs>` and place via `<use href="#id">`.
  - Depth, repeats, and chrome: use `1px` borders, gradients, or subtle offset shapes (omit `<filter>`/`feDropShadow`). Reuse `<pattern>` or `<defs>`/`<use>` for repeated cells/grids. Wrap decorative chrome or sibling navigation in `<g data-context-only="true">`. Set shared typography/paint on parent `<g>`, keep `<style>` selectors simple (tag, `.class`, `#id`), and label regions with `<title>`, `<desc>`, and `aria-label`.
- SVG rules and budget: use inert standard SVG elements and presentation attrs; omit `var(--...)`, `<!DOCTYPE>`/`<!ENTITY>`, `/* */` in `style=`, and unallowlisted `data-*`/`aria-*` attrs (allowed: `data-context-only`, `data-role`, `data-scope="context-only"`, `aria-label`, `aria-hidden`, `aria-labelledby`, `aria-describedby`). Keep all views of one prompt under `64 KiB` (runtime reads up to 4); `pdd lint` checks SVG rules offline.

## 4. Target devices and layout

Design for the device classes named in the request (phone, tablet, desktop, TV, watch, headset panel, terminal, embedded display); when unnamed, design for compact mobile and wide desktop. Paint backgrounds edge-to-edge at every size, centering single-column tools and reflowing multi-pane layouts across columns. Draw separate `views/<state>__<layout>.ui.svg` files whenever a device class changes layout structure (e.g., bottom nav vs sidebar). Native device apps preview and Story-check as web surfaces in Prompt Space; device effects (sensors, camera, haptics, gestures, secure storage, notifications) belong to `kind: native-only` adapters verified on target devices in Code Space.

## 5. Errors and user-facing copy

Style error banners in unmistakable danger styling (red surface, border, high-contrast text) beside the failed control; reserve green for success and amber for warnings/pending. Map every failure to short, plain, actionable copy stated verbatim in the prompt, keeping raw port, fixture, runtime, and exception strings out of UI.

## 6. Run and test the screen

Start the entry Story with `render` (`{"state": {}}`) and check an actionable control renders. Drive interactions via `handle_event` (`button`, `key`, `submit`, `link`, `tick`; `submit` puts fields in `event.value`; standard keys like `ArrowUp`, `Enter`, `Escape`; read button actions from `event.value` falling back to `event.target`).

```json
{
  "id": "send", "op": "handle_event",
  "input": {"state": {"$step": "open#/state"}, "event": {"kind": "button", "target": "send", "value": "send"}},
  "checks": {"invite-sent": [["result", "/state/pending_count", "=", 1], ["html_text", "span#pending-count", "=", "1 pending"], ["html_text", "p#status", "=", "Invite sent to ada@example.com"]]}
}
```

- Assert `html_*` on initial `render` and genuine view, screen, modal, or status switches; assert repeated updates or ticks via `/state/...`. Use simple tag-prefixed selectors (`span#pending-count`, `button[data-action=retry]`; no bare `#id`, spaces, or combinators). Check boolean attrs via `html_attr` `=` `""` or `html_exists` `[attr=""]` paired with an exact check.
- Pass `input.state` directly for late states; step through events only when the sequence is under test ([Stories](stories.md)).
- Keep test-only controls out of Stories, contracts, prompts, and UI. Compare pages externally across target sizes via `pdd test --screen URL --drawing PATH [--full-page] [--look]`. When a person is present or asks, preview via `pdd prompts/<screen>.prompt.md --page` (or `--serve [PORT]`).
