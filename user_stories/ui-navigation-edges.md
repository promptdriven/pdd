# Treat links to UI screens as lightweight navigation edges

As a multi-screen app author wiring 6 or more UI screens with two-way Markdown links, I want offline lint and preflight to treat UI screen links as lightweight navigation edges, so that multi-screen apps stay within the 64 KiB contract cap without false dependency-cycle warnings or cross-screen port leakage.

## Acceptance criteria

1. **seven-screen-cap-and-cycle-safe** When UI screen `prompts/phone/inbox.prompt.md` links 6 sibling UI screens totaling `72,000` bytes with sibling external ports (`sessions.list`, `settings.save`) plus a `2,400`-byte `product/design.md` contract, `classify_ui_navigation_edges` returns `accounted_bytes` `2400`, `cycle_edges` `[]`, `imported_ports` `[]`, all 6 sibling screens in `navigation_edges`, and `["product/design.md"]` in `contract_dependencies`.
2. **non-ui-peer-keeps-budget-cycle-and-ports** When UI screen `prompts/phone/inbox.prompt.md` links sibling UI screen `prompts/phone/settings.prompt.md` (`12,000` bytes, port `inbox.fetch`) plus non-UI peer `prompts/domain/billing.prompt.md` (`8,500` bytes, port `ledger.write`), `classify_ui_navigation_edges` returns `accounted_bytes` `8500`, `cycle_edges` `["prompts/domain/billing.prompt.md"]`, `imported_ports` `["ledger.write"]`, `navigation_edges` `["prompts/phone/settings.prompt.md"]`, and `contract_dependencies` `["prompts/domain/billing.prompt.md"]`.
3. **non-ui-caller-keeps-cycle-edge** When non-UI caller `prompts/domain/router.prompt.md` (`caller_is_ui_screen` `false`) links UI screen `prompts/phone/inbox.prompt.md` (`11,000` bytes, port `inbox.fetch`), `classify_ui_navigation_edges` keeps `["prompts/phone/inbox.prompt.md"]` in `cycle_edges` and `navigation_edges` while returning `accounted_bytes` `0` and `imported_ports` `[]`.
4. **kind-screen-frontmatter-discovered** When `prompts/kiosk/home.prompt.md` and `prompts/kiosk/help.prompt.md` declare `kind: screen` in YAML frontmatter with no `.ui.svg` under `## Appearance` and link only one-way (`home` to `help`), `check_ui_screen_connectivity` emits one `warn` finding `ui-dead-end-screen` on `prompts/kiosk/help.prompt.md` at line `1`.

## What must not change

- Non-UI contract and peer prompt links still count toward the `65,536`-byte contract cap, dependency-cycle checks, and external-port binding checks, and cycles involving any non-UI prompt remain flagged.
