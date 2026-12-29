# UI screen links

Tells offline lint and preflight which links between prompts only move a person from screen to screen.

Screens in one app link to each other in both directions. If lint treated those links as normal dependencies, it would report false circles and count every linked screen toward the size limit.

**In short**
- Starts when offline lint or preflight reads the links of a prompt.
- A link to a screen adds `0` bytes to the 64 KiB contract limit and imports no ports.
- Lint does not judge the navigation. Whether a screen needs a way in or a way back is a question for `pdd lint --ai`.

![Inputs, outputs and dependencies of cli/ui-screen-connectivity](../../.pdd/cards/cli/ui-screen-connectivity.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors |
|---|---|---|---|
| `classify_ui_navigation_edges` | `{ caller_path: text, caller_is_ui_screen: bool, targets: { path: text, is_ui_screen: bool, bytes: int, external_ports?: text[] }[] }` | `{ navigation_edges: text[], contract_dependencies: text[], cycle_edges: text[], accounted_bytes: int, imported_ports: text[] }` | — |

</details>

## Linking screens in both directions

Maya's phone app has an inbox and a settings screen. Each one links to the other. Lint sees two screen links, reports no circle, and adds nothing to the size of either prompt.

A prompt is a screen when its `## Appearance` section references a `.ui.svg` drawing outside code blocks, or when its frontmatter has `kind: screen`. A `kind: native-only` prompt is never a screen.

### `classify_ui_navigation_edges`

Classifies a prompt's outgoing target links into lightweight UI navigation edges versus inlined contract and code dependencies, returning `{ navigation_edges, contract_dependencies, cycle_edges, accounted_bytes, imported_ports }`.

**Links to UI screen prompts act as lightweight navigation edges that contribute zero contract bytes, import zero sibling external ports, and never form UI-to-UI dependency cycles.**

Ignore self-links where `target.path` equals `caller_path`, and deduplicate `targets` by `path` (first occurrence wins). Sort every output string list (`navigation_edges`, `contract_dependencies`, `cycle_edges`, and `imported_ports`) lexicographically.

Classify each remaining target by `target.is_ui_screen`:

- When `target.is_ui_screen` is `true`, add `target.path` to `navigation_edges`. It adds `0` to `accounted_bytes` (never counted in the `65,536`-byte / 64 KiB contract cap and not transitively expanded into the caller's contract budget) and its `external_ports` are excluded from `imported_ports` (preventing cross-screen port leakage and `unknown-target` errors in single-screen tests). Exclude `target.path` from `cycle_edges` when `caller_is_ui_screen` is `true` so two-way UI screen links never trigger `prompt-dependency-cycle`; include `target.path` in `cycle_edges` when `caller_is_ui_screen` is `false` so cycles involving non-UI prompts remain flagged.
- When `target.is_ui_screen` is `false`, add `target.path` to `contract_dependencies`, add `target.bytes` to `accounted_bytes`, add `target.path` to `cycle_edges` if `target.path` ends with `.prompt.md`, and union any `external_ports` (when present) into `imported_ports` (deduplicated).

Links in `navigation_edges` stay in the multi-screen upload closure so the Prompt Interpreter can navigate across linked screens live. For example: when `prompts/phone/inbox.prompt.md` links 6 sibling UI screens totaling `72,000` bytes with sibling external ports plus a `2,400`-byte `product/design.md` contract, `accounted_bytes` is `2400`, `cycle_edges` is `[]`, `imported_ports` is `[]`, all 6 screens appear in `navigation_edges`, and `contract_dependencies` is `["product/design.md"]`.
