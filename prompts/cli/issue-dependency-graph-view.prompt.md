# Interactive native dependency graph

Render the read-only interactive HTML dependency graph view and its visible selection, filter, and reason facts from the shared dependency model. Bind browser search, filter, selection, pan, zoom, and refresh display to the same renderer without deciding trust, invoking AI, or mutating GitHub.

## Dependencies

- [Pure graph model](issue-dependencies.prompt.md): supplies all domain states and facts.
- [Split pane view](views/waiting-refreshing__split-pane.ui.svg): required appearance context for generation and verification.
- [Stacked view](views/waiting-refreshing__stacked.ui.svg): required appearance context for generation and verification.
- [Offline split pane](views/waiting-offline__split-pane.ui.svg) and [empty stacked](views/empty__stacked.ui.svg): required appearance context for generation and verification.

## Domain decisions

### Search, filtering, and node selection

- Search uses form `search` with named field `query` (control label `Search issues`), matching issue number, canonical key, and title case-insensitively.
- Node button values are canonical issue keys; element IDs include repository and issue number so linked repositories cannot collide. Synthetic `issue-example-crm-42` appears above `issue-example-crm-17` in `graph-canvas`.

| Filter button value | Matching model criteria |
|---|---|
| `filter-all` | All issues in the graph |
| `filter-waiting` | `dependencyState` is waiting or cycle, or `reviewState` is question or pending |
| `filter-ready` | Model `eligible` is true |
| `filter-running` | Model `execution` is running |
| `filter-unknown` | `dependencyState` is unknown, or `reviewState` is unchecked, stale, unverified, or conflict |

- Return matching `visible` keys in graph order and retain reachable prerequisites as dimmed `context` keys so filtering never hides the cause of a wait. Counts state whether they count matches or context; never alter model readiness.
- Selecting a node keeps the surrounding graph and shows its full issue link, review/dependency/execution states, each blocker reason, evidence links, missing reason, conditions, and unknown facts.
- Return `reasons` from the selected node plus its native edge reasons, unique in that order. Return selected `facts` unchanged and display their exact text, owning issue, source, and native state.
- Comment links must use their owning issue. Never replace a saved question or condition with a generic reason code. A missing selection returns empty with no invented issue; selecting an external linked node retains its repository.
- Node labels include issue number and short title (full titles remain in details). Edges point from dependent to prerequisite and visually differ from optional hierarchy, which is never interpreted as blocking. No project board is required.

### Viewport, layout, and sync states

- Controls labeled `Zoom in`, `Zoom out`, and `Fit graph`, plus pan, change the viewport only. Fit uses available graph width while keeping node text readable at normal size; tall graphs stay navigable by pan or scroll rather than shrinking to full height, with the last node reachable above viewport controls.
- Arrange dependency-connected sets in deterministic columns and pack independent issues into available desktop width with compact spacing (or one readable column on narrow screens). Keep native dependency arrows clear, retain graph order in returned facts, and never imply dependencies between independent issues.
- Search and filter preserve the selected issue; background model updates preserve selection and viewport whenever the node still exists.
- Cache paints first: show refreshing and last successful sync while the read owner refreshes. A failed refresh keeps graph facts and reports offline without turning empty or error responses into readiness. `refresh-graph` requests only the read owner's refresh. Display source repository, capture time, and unavailable VM facts.
- An incomplete graph with empty `lastSync` is an uncached partial observation: display `Partial observations; no successful sync`, retain it ephemerally across a failed refresh, and replace it on a complete refresh. Describe eligibility from observed dependency facts without promising admission, account room, or automatic start.
- Accept `graph: null` directly (passed unchanged via `runIssueGraph` -> `viewer.open` `graphJson: "null"`, including `--open` before first refresh): return empty `visible`, `context`, `reasons`, `facts`, empty `selected`, and `emptyMessage: "No saved graph"`.
  - Render `No saved graph` and the separate `prepare-dependencies` intake action (reading/refreshing never runs analysis). Never convert `null` into an apparently current empty graph; non-null graphs return empty `emptyMessage`.

### Security, inert content, and accessibility

- Render private issue content via text nodes and escape it in generated HTML. Only validated canonical GitHub evidence links become `href`s; no issue text becomes HTML, CSS, scripts, event handlers, or shell content, and no external assets or tokens enter the page.
- Keyboard order is search, filters, refresh, viewport controls, node list, selected details. Nodes and edge reasons provide accessible names and a list/details alternative. `Enter`/`Space` selects, `Escape` clears, and focus stays on the chosen control.
- Announce refresh, offline, and selection updates in a polite live region. Controls show visible focus, color is not the only state cue, touch and keyboard users can select and zoom without dragging, and labels remain readable at narrow widths.

## Operations

Module: `src/core/graph/view.mjs` (compatibility facade `src/issue-dependency-graph-view.mjs`)

| Operation | Input | Output | Errors |
|---|---|---|---|
| `renderIssueGraph` | `{ graph, query?, filter?, selected?, sync, lastSync?, repository? }` | `{ html, visible, context, reasons, facts, selected, emptyMessage }` | None |

## Appearance

Fidelity: relational. These are comparison references for the named synthetic
`waiting-refreshing` and `waiting-offline` states and the `empty` state. In the synthetic waiting states, CRM issue 42 waits for issue 17. Real titles, counts,
reasons, links, states and timestamps come only from `graph`. The drawing owns
parts and their relationships; prose owns behavior and responsive conditions.

View `waiting-refreshing__split-pane`, at 960 by 640, applies when search, graph
and details fit side by side. Keep `graph-header`, `search`, `filters`, `sync-status`,
`graph-canvas`, `zoom-in`, `zoom-out`, `fit-graph` and `issue-details` regions.
Use `filter-all`, `filter-waiting`, `filter-ready`, `filter-running`, `filter-unknown`
and `refresh-graph` as the named controls. The graph is the main region, and the
selected issue's reasons and evidence sit beside it.

![Dependency graph with selected CRM issue and refresh status](views/waiting-refreshing__split-pane.ui.svg)

View `waiting-refreshing__stacked`, at 400 by 900, applies when those panes cannot
fit without clipped labels. Keep header/search/filters first, graph next and
selected issue reasons below it. The viewport is a reference, not a fixed size.

![Narrow dependency graph with details below the graph](views/waiting-refreshing__stacked.ui.svg)

View `waiting-offline__split-pane`, at 960 by 640, uses the split-pane
arrangement when refresh has failed. The last saved graph and selected details
remain visible, with offline status and the last successful sync. Announce optional
body-free refresh warnings in the existing status region without altering saved
graph data, selection, viewport or details scrolling.

![Saved dependency graph with offline status](views/waiting-offline__split-pane.ui.svg)

View `empty__stacked`, at 400 by 900, uses the stacked arrangement before any
graph is saved. The `empty-message` says `No saved graph`, `sync-status` says
`No saved sync`, and `issue-details` says `No issue selected`. The separate
`prepare-dependencies` action is labeled `Prepare dependencies`.
The illustration shows example/crm as a synthetic repository identity. When `graph` is null, display the optional caller-supplied `repository` identity in the header; without it display `Repository graph`. When `graph` is non-null, its repository is authoritative.

![Empty dependency graph and separate preparation action](views/empty__stacked.ui.svg)

Group summaries appear in the existing issue-list disclosure, before issue rows. For each graph.groups row show member count, rootCause and a safe umbrella link (or pending). Keep the existing controls and arrangement. The saved graph is the group authority; escape cause text and validate URLs as for issue links.
