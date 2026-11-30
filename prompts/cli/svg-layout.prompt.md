# SVG layout, app-map, and scenario structural lint

Inspect `.ui.svg` drawings, app maps, and scenarios in a single local pass to return deterministic advisory warnings for structural, XML safety, schema, and layering issues. Run offline with zero AI calls, zero network calls, and zero file writes, preserving Check admission so warnings never refuse a test or approve a prompt.

## Dependencies

- [Runtime seam](runtime-seam.prompt.md#public-contract): required generation/runtime/verification context for workspace opt-in permission (`loadRuntimeWorkspace`, `allowsRuntimePath`).
- [Short scenario compiler](scenario-compile.prompt.md): required generation/runtime/verification context for compiling Short JSON scenario files in-memory before scenario schema, `app_maps`, `simulation`, and `simulation_overrides` checks.
- [Screen rules](../../skills/pdd/references/ui-and-screens.md): authoring and verification context.

## Domain decisions

### Scope, workspace authority, and drawing discovery

```mermaid
flowchart TD
  In["Repository files and scope filters"] --> Policy["Apply workspace policy"]
  Policy --> Svg["Check linked SVG drawings"]
  Policy --> Layer["Check native-only layering"]
  Policy --> Scen["Compile and check scenarios"]
  Policy --> Map["Check app maps and timers"]
  Svg --> Out["Deterministic warning list"]
  Layer --> Out
  Scen --> Out
  Map --> Out
```

- `root` is the repository root; `files` is its Git-visible repository-relative file list (always used as the full lookup index).
- With `promptPaths`, inspect those prompts only; with optional `appMapPaths` or `scenarioPaths`, restrict app-map or scenario checks strictly to those selected files while still resolving referenced prompts and drawings against full `files`. Without them, inspect all Git-visible `*.prompt.md`, app maps, and scenarios.
- Use shared workspace authority (`src/shared/workspace-policy.mjs`) before prompt or drawing reads, including no-Story local scans, with zero imports from `src/runtime-seam.mjs`. Filter excluded candidates without opening them, retain strict no-link reads, and keep warnings advisory.
- Read local inline and reference-style Markdown image/link destinations ending in `.ui.svg` outside fenced code blocks and inline code spans, relative to their prompt; ignore remote links, fragments, and duplicate destinations.
- Files must stay inside `root`, match exact letter case on disk and in Git, and be regular files with no symlink ancestors; unreadable, missing, wrong-case, escaping, unsafe, malformed, or bad-`viewBox` drawings emit a warning naming the prompt and drawing.

### Structural `.ui.svg` validation

Validate linked `.ui.svg` files strictly as inert XML and sane SVG geometry; never regex-match controls, labels, or region names against English prompt prose.

- **Upload-compatible link syntax:** When a prompt links an in-repo `.ui.svg` ONLY via plain non-image Markdown link (`[label](...)`) outside `## Dependencies` (no `![label](...)` anywhere and no link under `## Dependencies`), emit:
  - `Warning: SVG layout ${prompt} -> ${drawing}: link syntax: plain Markdown link outside "## Dependencies" is skipped by scoped uploads (causes dependency-file-unreadable); use image syntax ![label](...) or link it under "## Dependencies".`
- **Existence and symlink safety:** Reject missing drawings, case mismatches against Git-visible files (naming the exact file on disk when only casing differs), paths escaping `root`, symlink ancestors, and non-regular files.
- **Inert XML safety:** Decode XML entities strictly; reject malformed/nested comments, unsafe processing instructions, mismatched/malformed elements, duplicate attributes, text outside root, non-`<svg>` or multiple roots, active/unsafe tags (`<script>`, `<foreignObject>`, `<iframe>`, `<object>`, `<embed>`), and `on*` event attributes.
- **Resource and CSS rules:** Reject external resources (`href`/`xlink:href`/`src` not starting with `#`, or `@import`/external `url(...)` in attributes or `<style>`). Allow any standard CSS selectors in `<style>` without a selector allowlist; treat CDATA as literal text and ignore valid comments.
- **Finite and sane `viewBox`:** When root `<svg>` declares `viewBox`, require 4 finite numbers (`minX minY width height` separated by whitespace or commas) with `width > 0`, `height > 0`, and `max(width/height, height/width) <= 50`.
  - Coordinates must stay in `[-1_000_000, 1_000_000]` with `width` and `height` at most `1_000_000`; otherwise emit `Warning: SVG layout ${prompt} -> ${drawing}: viewBox: ...`.

### Native-only layering and scenario checks

- **Inverted `native-only` dependency:** Scoped to checkable prompts reached from checkable Runtime scenario entries (`steps[].entry_path` or scenario `app_maps`), read plain-Markdown `.prompt.md` links only from `## Dependencies` (outside code fences, ignoring `## Caller navigation` and prose).
  - When a checkable prompt reaches an in-repo `kind: native-only` prompt via `## Dependencies` or `calls`, warn `Warning: ${prompt}: checkable prompt links kind: native-only prompt ${target} (invert the dependency and inject a <port>.<op> port so Story checks do not skip)`.
- **Short JSON scenario preflight:** Compile Short JSON scenarios (`isShortScenarioDoc`) in-memory against their paired Story so they pass `schema_version` and participate in `app_maps`, `native-only`, `simulation`, and `simulation_overrides` checks.
  - When `includeShortDiagnostics` is `true`, emit compact-scenario compile refusals and warnings (such as `patch-null-deletes-key`) for in-scope candidate scenarios.
- **Scenario `simulation` and `simulation_overrides` alignment:** For each Git-visible non-fixture `prompt-runtime.program-scenario.v1` file in `files` whose reachable in-repo `steps[].entry_path` prompts are in scope:
  - Warn when an operation key does not match `<port>.<operation>`.
  - When all reachable prompts carry embedded `Runtime interface` blocks, validate `simulation_overrides` operations and `port.write` access against declared `resources` (never regex-scrape plain-Markdown prose for port names).
  - On `simulation` and `simulation_overrides`, warn when an embedded resource `result_schema` excludes `result_value_pointer` (`impossible-result-value-pointer`) or a non-empty `result_value_pointer` is absent from `result_template` (`missing-result-placeholder`).
  - On `simulation_overrides`, expand `initial_world.$seed` safely inside `root` (applying `initial_world.set` overrides) and warn when a `port.write` `world_pointer` fails to resolve, `criterion_id` is unchecked by that step, or a nonblank `failure_quote` is absent from that criterion's text.

### App-map preflight

Inspect every workspace-allowed non-fixture `app-map.json`, `app/maps/*.json`, and string entry in scenario `app_maps` within scope, accepting compact app maps, `"prompt-runtime.app-map.v1"`, and `"prompt-runtime.app-map.v2"`. Emit an exact 1-line fix warning for any violation:

| App-map area | Required rule |
|---|---|
| Document structure | Valid JSON; valid `schema_version`; non-empty `screens`; object `state_schema`; existing screen `prompt_path`. |
| State and event refs | Every `{"$ref": "/state/..."}` and `state`/`after[].bind` pointer resolves in `state_schema`. Preserve field pointers (`{"$ref": "/event/value"}`, `{"$ref": "/event/key"}`); reject whole-event `{"$ref": "/event"}` in handler/timer `input` as offline `app-map-whole-event-ref`. |
| `timers` | Max `16` timers; unique non-wildcard `screen`; `interval_ms` in `1000..3600000`; valid `enabled_pointer`, `generation_pointer`, `tick_operation` / `handler.prompt_path` existence, and nonblank `handler.operation` checked against embedded `Runtime interface` entries when present (never regex-scraping prose or stylesheet `.class` names). |

## Operations

Owned modules: `src/svg-layout.mjs`, `src/core/ui/svg-layout.mjs`, `src/core/ui/svg-xml.mjs`, `src/core/ui/app-map-lint.mjs`, `src/core/ui/scenario-lint.mjs`

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `lintSvgLayouts` | `{ root, files, promptPaths, appMapPaths, scenarioPaths, tests, includeShortDiagnostics }` | Deterministic array of warning strings | `isShortScenarioDoc`, `compileScenario` | None |

## Caller navigation

The CLI exposes this advisory through [Runtime seam](runtime-seam.prompt.md) and [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md).
