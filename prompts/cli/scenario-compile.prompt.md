# Short scenario compiler

Compile authored PDD Short JSON scenario documents and omitted-`criteria` `prompt-runtime.program-scenario.v1` scenarios deterministically into canonical `prompt-runtime.program-scenario.v1` JSON, and inspect or bind explicit Story criterion content IDs for `pdd lint --bind-criteria`. Run purely synchronously with zero network, model, GitHub, Herdr, or automatic filesystem writes while preserving exact integers beyond IEEE-754 safe precision.

## Dependencies

None.

## Domain decisions

### Story scanning and exact JSON codec

- `normalizeLineEndings` normalizes Windows CRLF (`\r\n`), lone CR (`\r`), and optional leading UTF-8 BOM (`\uFEFF`) to `\n`.
- `hasAcceptanceHeading` detects line-starting `## Acceptance` or `## Acceptance Criteria` headings identically across LF, CRLF, CR, and mixed endings after line-ending normalization.
- `numberedStoryCriteria` and `extractStoryCriteria` extract numbered items from `1` under `## Acceptance criteria` (`## Acceptance`)—with `extractStoryCriteria` falling back to top-level bullets when no numbered items exist—identically across all line endings and optional UTF-8 BOM.
- **Exact `BigInt` JSON codec:** `parseExactScenarioJson` parses unsafe exact integer tokens (`^-?(?:0|[1-9][0-9]*)$`) outside IEEE-754 `Number.MAX_SAFE_INTEGER` as `BigInt`.
  - `stringifyExactScenarioJson` serializes `BigInt` leaves via `JSON.rawJSON`; `jsonSafeScenario` converts `BigInt` leaves to JavaScript `Number` for `JSON.parse`-compatible discovery documents.
- `criterionContentId(text, storyPath = "")` returns `"ac-sha256-"` followed by the first `48` lowercase hex characters of `sha256(storyPath + "\0" + text)`, matching `@promptdriven/runtime-client`.

### Short JSON detection and compile classification

`isShortScenarioDoc(doc)` returns `true` only when `doc` is a plain JSON object using at least one Short JSON construct:

- `doc.schema_version` equals `SHORT_SCENARIO_SCHEMA`, top-level `seeds`, or top-level singular `entry_path`.
- `doc.steps` is an array while `schema_version` is omitted, or `initial_world` is omitted while `schema_version` is omitted.
- `doc.criteria` is an array containing a number (`1`), numeric or labeled string (`"1"`, `"2: ..."`), or object with a numeric or labeled `id`.
- Any nested plain object using `$use`, `$from`, `$json`, `$step`, or inline `$seed` naming an own key of `doc.seeds`.
- Any plain-object step in `doc.steps` using `id`, `op`, `error`, `from`, `patch`, or `set`, or omitting `step_id`, `entry_path`, `operation`, or `input` when `doc.schema_version` is not `V1_SCENARIO_SCHEMA`.
- Any step `checks` that is a plain-object map keyed by criterion ID, an array containing tuple arrays, or a check object with omitted or numeric/labeled `criterion_id` or Short JSON operator aliases.

`needsScenarioCompile(doc)` returns `true` when `isShortScenarioDoc(doc)` is `true`, or when `doc` is a `V1_SCENARIO_SCHEMA` plain object with an array `steps` omitting top-level `criteria`. Standard `V1_SCENARIO_SCHEMA` documents with explicit `criteria` pass through unchanged (`changed: false`) without rewriting explicit criterion IDs in memory.

### Compilation rules (`compileScenario` and `compileScenarioText`)

```mermaid
flowchart TD
  In["Scenario document"] --> Kind{"Document kind?"}
  Kind -- "Explicit canonical" --> Pass["Pass through unchanged"]
  Kind -- "Canonical missing criteria" --> BindCrit["Bind numbered Story criteria"]
  Kind -- "Short JSON" --> Top["Normalize top-level defaults"]
  Top --> Crit["Resolve criteria and content IDs"]
  Crit --> Macro["Expand seeds and value macros"]
  Macro --> Steps["Normalize steps and checks"]
  Steps --> Out["Emit canonical document and warnings"]
  BindCrit --> Out
```

`compileScenario` never mutates its input and returns `{ doc: compiledDoc, changed, refusal, warnings }` (`warnings` is an array of structured non-breaking diagnostics, empty when none).

#### 1. Omitted-`criteria` `V1_SCENARIO_SCHEMA` binding

- Applies when `isShortScenarioDoc(doc)` is `false`, `doc.schema_version` is `V1_SCENARIO_SCHEMA`, `doc` omits own property `criteria`, and `doc.steps` is an array.
- Extract numbered Story criteria via `numberedStoryCriteria(storySource, { requireHeading: true })`. If absent, return `{ doc, changed: false, refusal: null }` so preflight reports `story-criteria-missing`.
- When `effectiveStoryPath` and numbered criteria exist, synthesize `criteria: [{ id: criterionContentId(text, effectiveStoryPath), text }, ...]`.
- Map positional `criterion_id` references (`"AC1"`, `"ac-1"`, `"1"`, `1`, or omitted `criterion_id` on a single-criterion Story) across `steps[*].checks`, `steps[*].simulation_overrides`, `check_exemptions`, and `criteria_scope` to those `ac-sha256-...` IDs, leaving out-of-range or unknown IDs unmapped for normal preflight validation.

#### 2. Short JSON top-level fields and defaults

- Allow `schema_version` to be omitted, `SHORT_SCENARIO_SCHEMA`, or `V1_SCENARIO_SCHEMA`, emitting `schema_version: V1_SCENARIO_SCHEMA`; refuse any other value (`invalid-document`).
- Default omitted `story_path` to `storyPath` when `storyPath` is a nonblank string; default omitted `initial_world` to `{}`.
- Use optional nonblank string top-level `entry_path` as default `step.entry_path` (else `doc.entry_paths[0]` when `entry_paths` has length `1`). Strip `entry_path` and `seeds` from emitted `v1` top-level output, and refuse keys outside `v1` keys plus `seeds` and `entry_path` (`invalid-document`).

#### 3. Criteria resolution and content-bound IDs

- Extract Story criteria with `extractStoryCriteria(storySource)`. When `doc.criteria` is omitted and Story criteria exist, emit `criteria` with `criterionContentId(text, effectiveStoryPath)` when `effectiveStoryPath` is a nonblank string (falling back to `AC1..ACn` only without `storyPath`).
- Map positional references (`1`, `"1"`, `"AC1"`, `"ac-1"`, labeled `"2: label"`, or omitted `criterion_id` on a single-criterion Story) across `steps[*].checks`, `steps[*].simulation_overrides`, `check_exemptions`, and `criteria_scope` to matching criterion IDs.
- When a `: label` suffix is supplied and Story criteria exist, verify the referenced Story criterion text contains `label` (case-insensitively after collapsing whitespace and normalizing curly quotes to straight quotes), else refuse `story-criterion-mismatch`; out-of-range indices refuse `unknown-criterion`.
- When `doc.criteria` explicitly gives `{ id, text }` items, preserve explicit string IDs (`"AC1"`, `"ac-sha256-..."`, etc.) without silently rewriting legacy IDs in memory, and map unambiguous positional check keys (`1`, `"1"`, `"AC1"`) to `criteria[index - 1].id`.
- When `doc.criteria` lists shorthand items (`1`, `"1"`, `"AC1"`, `{"id": "1"}`) without `text`, expand them against `storySource` criteria, refusing duplicates (`duplicate-criterion`).

#### 4. Named `seeds` and recursive value macros

Resolve `doc.seeds` lazily with cycle detection (`seed-cycle`), and expand value macros recursively inside `initial_world`, `steps[*].input`, `simulation`, and `steps[*].simulation_overrides`:

| Macro | Expansion behavior | Refusal |
|---|---|---|
| `{"$use": ref, "patch"?: mergePatch, "set"?: pointerMap}` (also `$from`, or `$seed` when `ref` is an own key of `doc.seeds`; external file `{"$seed": "path.json"}` stays untouched) | Clone named seed (`ref` or `$seed.<name>`) or earlier compiled step input (`step:<step_id>`), apply RFC 7396 JSON Merge Patch `patch` (merging plain objects, deleting `null` keys), then apply RFC 6901 JSON Pointer overrides in `set`. | `invalid-seed` on unknown seed/step, invalid pointer, or extra keys |
| `{"$json": inner}` | Recursively expand `inner` and return `stringifyExactScenarioJson(expandedInner)`. | Macro refusals from `inner` |
| `{"$step": spec}` | Accept `"<step_id>"`, `"<step_id>#<pointer>"`, or `["<step_id>", "<pointer>"]`; emit `{"$step_result": {"step_id": stepId, "path": pointer}}`. | `invalid-step-ref` on malformed spec |

- **Step-result scope (#3748):** A step result resolves only in step `input`. After expanding each check, refuse any `$step_result` anywhere in it (from `$step`, literal `$step_result`, or a seed) with `invalid-step-ref`, the check's section, and exact message:
  - `"$step" resolves only in step "input"; a check cannot compare against an earlier step's result. Write the expected value literally.`
- **Explicit `null` in `"patch"` (`patch-null-deletes-key`):** When an applied Short JSON `"patch"` object holds explicit `null` after macro expansion (`step.patch`, `initial_world`/world patch, or nested `$use`/`$from`/`$seed` `patch` in `initial_world`, `seeds`, `steps`, `simulation`, or `check_exemptions`), keep RFC 7396 `mergePatch` unchanged.
  - Emit no refusal; append one structured warning per `null` leaf walked across nested plain objects in `patch` (never recursing into arrays, which RFC 7396 replaces wholesale). Explicit `null` in `"set"` preserves `null` with zero warnings.

Warning fields for `patch-null-deletes-key`:

| Field | Rule |
|---|---|
| `code`, `path`, `section`, `step_id`, `step` | `code: "patch-null-deletes-key"`; for `seeds.*`, `step_id` and `step` are `null` regardless of which step resolved the seed |
| `field_path`, `pointer`, `exists_on_target` | Dotted key path; RFC 6901 JSON Pointer (`~` -> `~0`, `/` -> `~1`); Boolean own-property check on target object at that path |
| `message` | `Warning: <path> <location>: "patch" sets "<field_path>" to null, which <effect> (RFC 7396 Merge Patch...). Use "set": { "<pointer>": null } to set a nullable field to null.` |

- `<location>` is `step "<step_id>"` for step-level `patch`, `step "<step_id>" (<subpath>)` for nested macros inside a step, or `<section without trailing .patch>` outside steps (including `initial_world`, `initial_world.<key>`, and `seeds.<name>`).
- `<effect>` distinguishes deleting an existing key (`exists_on_target: true`) from omitting/deleting an absent key (`exists_on_target: false`).

#### 5. Steps and checks (`doc.steps`)

- Require a nonempty `steps` array (`missing-steps`). Refuse conflicting duplicate aliases, unknown step keys, or specifying both `from` and `input` (`invalid-step`).
- Map `id` -> `step_id` (default `"step-" + (index + 1)`), `op` -> `operation`, `error` -> `expected_error` (normalizing `{"code": "<code>"}` to `"<code>"`), and default `entry_path` from top-level `entry_path` or single `entry_paths[0]`.
- When both `error` and `expected_error` are omitted, auto-infer `expected_error` if step `checks` assert one distinct `target: "error", path: "/code", op: "equals"` nonblank string code.
- Accept `step.checks` as an array of check items or a plain object mapping criterion keys to check items (or a single tuple when its first item is a string).
- Normalize operator aliases (`=`, `==`, `!=`, `>=`, `<=`, `len>=`, `length_at_least`, `len<=`, `length_at_most`, `>`, `<`, `contains_all`, `includes_all`), `calls` shorthands (`internal:<node>`, `<node>.<resource>.<op>`, `<resource>.<op>`), and `["error", op, code]`.
- Normalize HTML tuples (`html_exists`, `html_text`, `html_attr`, `["html", selector, "labels_include", [...]]`).
- Refuse unknown check operators (`invalid-check`) listing every supported canonical operator and alias:
  - `=`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `len>=`, `length_at_least`, `len<=`, `length_at_most`, `equals`, `not_equals`, `contains`, `not_contains`, `contains_all`, `includes_all`, `count`, `exists`, `one_of`, `all_in`, `equals_ignore_case`, `at_least`, `at_most`, `lt`, `lte`, `gt`, `gte`, `integer_relation`.

### Explicit criterion binding inspection and `--bind-criteria` rewrite

`classifyExplicitCriteriaBinding` inspects explicit `criteria` against `numberedStoryCriteria(storySource, { requireHeading: true })` in order:

| Condition | Result |
|---|---|
| Any `ac-sha256-` ID no longer matches current Story criterion text or `criterionContentId(text, effectiveStoryPath)` | `{ kind: "stale-content-id", criterionId, text }` |
| `criteria` texts do not match numbered Story criteria 1-for-1 word for word (or with `allowSubset: true`, any declared text is absent from remaining Story criteria) | `{ kind: "text-mismatch" }` |
| All IDs already equal `criterionContentId(text, effectiveStoryPath)` | `{ kind: "already-bound" }` |
| Every text matches word for word, zero stale `ac-sha256-` IDs, and at least one non-`ac-sha256-` legacy ID | `{ kind: "legacy-unbound", legacyIds, bindings }` |

- `bindScenarioCriteriaText` (for `pdd lint --bind-criteria`) refuses without changing `text` when numbered `## Acceptance criteria` are missing, when `classifyExplicitCriteriaBinding` returns `stale-content-id` or `text-mismatch`, or when an omitted-`criteria` or bound Short JSON scenario hits a compile/criterion refusal.
- When legacy IDs match word for word, rewrite only `criteria[*].id` and matching `criterion_id` refs (`steps[*].checks`, `steps[*].simulation_overrides`, `check_exemptions`, `criteria_scope`) to `criterionContentId(text, effectiveStoryPath)`.
  - Use token-preserving JSON string replacement verified by exact `BigInt` deep equality before falling back to `stringifyExactScenarioJson`.
- Verify `compileScenarioText` succeeds on bound Short JSON output and preserve 100% of check expectations. When `criteria` is omitted on disk, materialize `criteria` and mapped `criterion_id` references with `ac-sha256-...` IDs while preserving all check expectations.

## Operations

Owned modules: `src/scenario-compile.mjs`, `src/shared/story-criteria.mjs`

| Constant | Value |
|---|---|
| `V1_SCENARIO_SCHEMA` | `"prompt-runtime.program-scenario.v1"` |
| `SHORT_SCENARIO_SCHEMA` | `"pdd.scenario.short.v1"` |

| Operation | Input | Output | Errors |
|---|---|---|---|
| `normalizeLineEndings` (`src/shared/story-criteria.mjs`) | Story Markdown text | LF-normalized text without leading UTF-8 BOM | None |
| `hasAcceptanceHeading` (`src/shared/story-criteria.mjs`) | Story Markdown text | Boolean | None |
| `numberedStoryCriteria` (`src/shared/story-criteria.mjs`, re-exported) | Story Markdown text, options (`{ requireHeading }`) | Array of numbered criterion strings | None |
| `extractStoryCriteria` (`src/shared/story-criteria.mjs`, re-exported) | Story Markdown text | Array of criterion strings | None |
| `parseExactScenarioJson` | UTF-8 JSON text | Parsed value with `BigInt` unsafe integers | None |
| `stringifyExactScenarioJson` | `value`, `space` | Exact JSON text (`JSON.rawJSON` for `BigInt`) | None |
| `jsonSafeScenario` | `value` | Value with `BigInt` leaves converted to `Number` | None |
| `criterionContentId` | `text`, `storyPath = ""` | Content-bound `ac-sha256-...` ID | None |
| `isShortScenarioDoc` | Parsed scenario object | Boolean | None |
| `needsScenarioCompile` | Parsed scenario object | Boolean | None |
| `compileScenario` | `doc`, `{ path = "tests/story.json", storyPath = null, storySource = null } = {}` | `{ doc, changed, refusal, warnings }` | `invalid-document`, `story-criterion-mismatch`, `unknown-criterion`, `duplicate-criterion`, `seed-cycle`, `invalid-seed`, `invalid-step-ref`, `missing-steps`, `invalid-step`, `invalid-check` |
| `compileScenarioText` | `text`, `{ path, storyPath, storySource, space = 2 } = {}` | `{ text, doc, exactDoc, changed, refusal, warnings }` | `invalid-document`, `story-criterion-mismatch`, `unknown-criterion`, `duplicate-criterion`, `seed-cycle`, `invalid-seed`, `invalid-step-ref`, `missing-steps`, `invalid-step`, `invalid-check` |
| `classifyExplicitCriteriaBinding` | `doc`, `{ storyPath, storySource, allowSubset = false } = {}` | Binding classification record | None |
| `bindScenarioCriteriaText` | `text`, `{ path, storyPath, storySource, space = 2 } = {}` | Bound JSON text result or refusal | None |

<details><summary>Runtime interface</summary>

```json
{"kind":"native-only","status":"draft","prose_sha256":"caea6e0ee8151f6142e9e6581718765171c9064f4874ba73640fd2ddd62c6077","reason":"Pure synchronous BigInt-preserving JSON compiler leaf loaded directly by src/runtime-seam.mjs without external ports."}
```
</details>
