# Warn when multi-screen UI apps have unreachable or dead-end screens

As a UI screen author working on a multi-screen app, I want offline lint to warn when any UI screen prompt is unreachable from an entry screen or offers no route back, so that every screen stays wired for live navigation without dead ends.

## Acceptance criteria

1. **connected-tabs-pass** When `prompts/phone/inbox.prompt.md`, `prompts/phone/start-work.prompt.md`, and `prompts/phone/settings.prompt.md` each reference a `.ui.svg` mockup under `## Appearance` and link each other two-way, `check_ui_screen_connectivity` returns zero findings and one `prompts/phone` surface with `screen_count` `3` and `reachable_count` `3`.
2. **unreachable-screen-warns** When `prompts/phone/detached/inbox.prompt.md` and `prompts/phone/detached/start-work.prompt.md` link each other two-way while `prompts/phone/settings.prompt.md` is omitted from their links, `check_ui_screen_connectivity` emits one `warn` finding `ui-unreachable-screen` on `prompts/phone/settings.prompt.md` at line `5` with no duplicate `ui-dead-end-screen` and `reachable_count` `2`.
3. **dead-end-screen-warns** When `prompts/phone/flow/inbox.prompt.md` links `prompts/phone/session.prompt.md` and `prompts/phone/session.prompt.md` links only `../../product/design.md`, `check_ui_screen_connectivity` emits one `warn` finding `ui-dead-end-screen` on `prompts/phone/session.prompt.md` at line `5` and `reachable_count` `2`. If Inbox opens Tour and Tour and Help link only to each other, Tour and Help each get `ui-one-way-screen`.
4. **terminal-screen-exempt** When `prompts/phone/exit/inbox.prompt.md` links `prompts/phone/goodbye.prompt.md` and `prompts/phone/goodbye.prompt.md` has zero outgoing screen links plus `<!-- pdd:terminal-screen -->`, `check_ui_screen_connectivity` returns zero findings and `reachable_count` `2`.
5. **single-screen-and-non-ui-pass** When `prompts/counter.prompt.md` references a `.ui.svg` mockup under `## Appearance` and `prompts/billing.prompt.md` has none, `check_ui_screen_connectivity` returns zero findings and one `prompts` surface with `screen_count` `1` and `reachable_count` `1`.
6. **explicit-entry-overrides-default** When terminal screen `prompts/app/welcome.prompt.md` has no link to `prompts/app/home.prompt.md` and `entry_paths` is `["prompts/app/welcome.prompt.md"]`, `check_ui_screen_connectivity` keeps `entry_paths` as `["prompts/app/welcome.prompt.md"]` and emits one `warn` finding `ui-unreachable-screen` on `prompts/app/home.prompt.md` at line `5` with `reachable_count` `1`.

## What must not change

- The three connectivity findings stay advisory (`warn`, category `svg layout`), run offline with zero AI or network calls, never modify files, and skip single-screen surfaces and non-UI prompts. Marked terminal screens only warn when unreachable.
