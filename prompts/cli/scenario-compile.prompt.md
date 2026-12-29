# Short scenario compiler

Turns authored Short JSON scenarios and omitted-`criteria` scenarios into canonical `prompt-runtime.program-scenario.v1` JSON offline, and resolves Story criterion references for execution.

Hand-written scenarios use shorthands, macros, and large integers that must mean the same thing on every operating system and every run. Silent integer rounding, unexpanded macros, or drifted Story criteria would let broken tests look green.

**In short**
- Starts when `pdd lint`, `pdd test`, or `pdd vector export` reads a scenario file or Story.
- Limits: exact arbitrary-precision integers, `integer_relation` trees of 2 to 8 args, depth at most `8`, and at most `64` nodes; zero network or disk writes.
- When it says no: it returns a coded refusal (`invalid-document`, `seed-cycle`, `invalid-step-ref`, `story-criterion-mismatch`, and peers) and leaves the input untouched.

![Inputs, outputs and dependencies of cli/scenario-compile](../../.pdd/cards/cli/scenario-compile.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `extractStoryCriteria` | `{ story_source: text }` | `{ criteria: [{ index: int, name?: text, text: text }] }` | — | — |
| `parseExactScenarioJson` | `{ text: text }` | `{ value }` | `invalid_json` | — |
| `compileScenario` | `{ doc, path?, storyPath?, storySource? }` | `{ doc: ScenarioSpec, changed: bool, prompt_only_steps?: text[], refusal?, warnings }` | `invalid-document`, `invalid-criteria-scope`, `seed-cycle`, `invalid-step-ref`, `invalid-check`, `unknown-criterion`, `story-criterion-mismatch` | — |
| `classifyExplicitCriteriaBinding` | `{ doc, storyPath?, storySource, allowSubset?: bool }` | `{ kind: "already-bound" \| "legacy-unbound" \| "stale-content-id" \| "text-mismatch", bindings? }` | — | — |

## Shared state

- `scenarios` — `r/w` — [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One scenario compile from start to finish

Leo writes `tests/ledger.json` with a `seeds.base` balance of `9007199254740993`. His Story names the outcome `exact-balance`. Two steps group their checks under that name. The compiler expands `$use` on `seeds.base` without rounding the balance. It returns `prompt-runtime.program-scenario.v1` for execution. **Compilation never writes to disk or mutates the caller's input.**

## Reading Stories and exact JSON

### `extractStoryCriteria`

Reads a Story's Markdown text and returns its ordered acceptance criteria as `{ criteria: [{ index, text }] }`.

**A criterion name stays with its promise when the author moves or renumbers the line.**

Before scanning, the parser normalizes LF, CRLF, CR, and any leading UTF-8 BOM. It recognizes `##` and `###` acceptance headings (`## Acceptance` and `## Acceptance Criteria`, case-insensitive). Inside that section it reads numbered items and their continuation lines, including items after a numbering gap. It ignores fenced examples and HTML comments. A named item starts with a bold lowercase slug made up of letters and digits joined by hyphens. The text of the promise starts after the name. The compatibility reader also accepts the previously supported unnamed list formats. Each content-bound ID is `ac-sha256-<first-48-hex-sha256(storyPath + "\0" + text)>`.

For a named Story, two items with the same name say no with `duplicate-criterion`. A named check must match a name exactly. Unknown or numeric references in named scenarios say no with `unknown-criterion`.

### `parseExactScenarioJson`

Parses scenario JSON text into a value structure that preserves arbitrary-precision integers and authored key order.

**Integers outside IEEE-754 safe precision never round to floating-point approximations.**

Malformed JSON says no → `invalid_json`.

For example: parsing `{"balance": 9007199254740993}` keeps `9007199254740993` intact instead of rounding it to `9007199254740992`.

## Compiling Short JSON into canonical scenarios

### `compileScenario`

Compiles a Short JSON scenario or an omitted-`criteria` `program-scenario.v1` document into a canonical [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec) and returns `{ doc, changed, prompt_only_steps, refusal?, warnings }` (with `prompt_only_steps: []`, `refusal: null`, and `warnings: []` on a clean compile).

**Valid canonical `program-scenario.v1` documents that already declare explicit `criteria` pass through unchanged with `changed: false`.**

For a `fixture.lookup` binding in `simulation` or a step's `simulation_overrides`, `world_pointer` selects calls by number. Every case then needs its own explicit, unique `call_index` from `1` through `1024`. Preserve authored indices in any order. Without `world_pointer`, a case with just `args` and `result` can match repeatedly. Never infer a call number from array position. Resource-kind compatibility across bindings sharing a resource prefix is validated both on the top-level `simulation` map and on each step's effective map after applying `steps[].simulation_overrides` (including `key-value.*` and `collection.*` families), rejecting every resource group whose combined kind intersection is empty (even when every pair overlaps), ignoring invalid `null` override bindings consistently with parity analysis, and emitting actionable conflict hints distinguishing stateless fixtures from indexed port fixtures (`world_pointer` + 1-based `call_index`). Refusal hints are code- and section-specific without repeating `Fix: Fix...`.

A missing index, even in a single case or a canonical document, stops `pdd lint`, `pdd test --files` and `pdd test` before upload. **For this omission compileScenario returns a normal result containing the original `doc`, `changed: false`, and a `refusal` object with `code: "invalid-simulation-binding"`, `section` and `message`. Never raise an operation error for this case.** Set `refusal.section` to the first missing field, for example `simulation.clock.now_ms.cases[0].call_index`. In `refusal.message`, tell the author to add an explicit `call_index` per call or remove `world_pointer` and all indices for repeatable matches with distinct arguments. For a step override, use a path such as `steps[0].simulation_overrides[0].binding.cases[0].call_index`.

Top-level `simulation` bindings that share a `<resource>.*` prefix (after expanding any compact shorthands such as `"port.write(/path)"` or `"blob.read(/path)"`) must share at least one compatible resource kind, even when steps enter distinct modules via step-level `entry_path`:

- `world.read`, `world.write` → `key-value`
- `clock.now`, `port.write`, `port.prompt` → `port`
- `blob.read`, `blob.write`, `blob.stat` → `blob`
- `sql.execute` → `sql`
- `http.prompt` → `http`
- `service.prompt` → `command`, `http`, `model`, `port`
- `prompt.mapping-required` → `http`, `port`
- Indexed `fixture.lookup` (with a `world_pointer` string and explicit one-based `call_index` on every case) → `command`, `port`
- Unindexed `fixture.lookup` (without `world_pointer`) → `blob`, `command`, `http`, `model`

**Bindings sharing a `<resource>.*` prefix pass whenever their required resource kinds overlap — including mixing indexed `fixture.lookup` for exact-argument reads with `port.write` (or `port.prompt` / `clock.now`) for raw-argument logging on kind `port`, across directly entered modules.** When two bindings on the same `<resource>.*` prefix require disjoint resource kinds — including in a canonical `program-scenario.v1` document, checked after missing `call_index` validation — `compileScenario` returns a normal result containing the original `doc`, `changed: false`, and a `refusal` object with `code: "invalid-simulation-binding"`, `section: "simulation.<first_op>"` (picking the alphabetically first conflicting pair on that resource, sorted by operation name), and `message` naming both operations, their actions, their required kinds, and the shared resource prefix. Never raise an operation error for this case. When the conflicting pair combines unindexed `fixture.lookup` with a `port` action (`port.write`, `port.prompt`, or `clock.now`), tell the author in `refusal.message` to use indexed `fixture.lookup` (seed a `0` counter in `initial_world`, set `world_pointer`, and add an explicit one-based `call_index` per case) to share the `port` prefix, or use separate resource prefixes. For other disjoint kind pairs (such as `blob.read` with `port.write` or `sql.execute` with `port.write`), tell the author to use separate resource prefixes or matching simulation action families without suggesting `call_index`.

For example: binding `remote_store.read_doc` with indexed `fixture.lookup` (`world_pointer: "/read_doc_calls"` and `call_index: 1`) alongside `remote_store.revoke_tokens` with `port.write` (`world_pointer: "/revocation_log"`) compiles cleanly with `refusal: null`, while binding `remote_store.read_doc` with unindexed `fixture.lookup` alongside `remote_store.revoke_tokens` with `port.write` returns `refusal.code: "invalid-simulation-binding"` at `simulation.remote_store.read_doc` advising indexed `fixture.lookup` (`world_pointer` and `call_index`) or separate resource prefixes.

A document triggers Short JSON compilation when it sets `schema_version` to `pdd.scenario.short.v1`, omits `schema_version`, omits `criteria`, uses top-level `seeds` or singular `entry_path`, uses `$use`, `$from`, `$json`, or `$step` macros, uses shorthand `id`, `op`, `error`, `from`, `patch`, or `set`, sets step-level `target`, writes `checks` as a map or tuple, or uses operator aliases.

On the compatibility path, when `criteria` is omitted and `storySource` has criteria, the compiler emits content-bound `ac-sha256-...` IDs (or `AC1`..`ACn` when `storyPath` is absent). It maps positional references (`1`, `"1"`, `"AC1"`, `"ac-1"`, labeled `"2: text"`, or omitted on a 1-criterion Story) across `checks`, `simulation_overrides`, `check_exemptions`, and `criteria_scope`. Any `: label` suffix is checked case-insensitively against the referenced Story criterion text.

For named files, a step uses grouped Short JSON such as `"checks": { "exact-balance": [["result", "/balance", "=", 9007199254740993]] }`. Simulation overrides use the same name in `criterion_id`. The hosted payload uses v1 criterion IDs and includes the rows for that file’s checks. The caller receives the mapping to the original names. Named scenario files omit `schema_version`, `story_path`, `criteria`, `criteria_scope`, and `check_exemptions`.

Seeds resolve lazily. Local value macros `{"$use" | "$from", "patch"?, "set"?}` apply RFC 7396 Merge Patch and then RFC 6901 Pointer `set`. Compilation leaves external file references like `{"$seed": "path.json"}` untouched. An external file seed wrapper accepts `$seed` and optional `set`. The seed names a repository-root `.json` file without a fragment. Its pointer assignments require existing parent containers and may replace existing array items. Whenever any `patch` sets a property to `null`, the compiler emits the non-breaking warning `patch-null-deletes-key` reminding authors to use `"set": { "/ptr": null }` for nullable fields. `{"$json": inner}` expands to exact JSON text. `{"$step": spec}` expands to `{"$step_result": { step_id, path }}` inside `step.input` only.

Steps normalize `id`, `op`, and `error`, copy top-level `entry_path` onto every step omitting `entry_path`, auto-infer `expected_error` from a single `/code = "..."` error check, and accept `checks` as a criterion-keyed map `{ "<criterion>": [tuple, ...] }` or an array of `[criterion, ...]` tuples or check objects. Each step also accepts an optional inline step-level `"target": "prompt" | "both"` field (default `"both"` when omitted) so authors editing one single `tests/<name>.json` file in a mixed-module PR can mark a not-yet-implemented step Prompt-Space-only without creating `.delta.json` companion files (check objects retain their existing assertion-surface `"target"` field such as `"result"`, `"world"`, `"error"`, `"calls"`, or `"input"`). Any step `"target"` value other than `"prompt"` or `"both"` (including non-strings or blanks) says no offline with `invalid-document` naming `"target"`. Compilation records the ordered IDs of every step marked `"target": "prompt"` in `prompt_only_steps` (`[]` when none) and strips step-level `"target"` from the emitted `prompt-runtime.program-scenario.v1` `doc` so hosted Prompt Interpreter runs execute every step unchanged with zero wire schema drift. Valid check tuples compile to `{ criterion_id, target, path, op, value }` check objects covering `["result" | "world", "/<ptr>", <op>, <expected>]`, `["error", <op>, "<code>"]` (compiled to `target: "error", path: "/code"`), and `["calls", "<resource>.<op>" | "internal:<node>" | "<node>.<resource>.<op>", <op>, <count>]`, normalizing operator aliases (`=` and `==` → `"equals"`, `!=` → `"not_equals"`, `<` → `"lt"`, `>` → `"gt"`, `<=` → `"at_most"` with `measure: "value"`, `>=` → `"at_least"` with `measure: "value"`, `len>=` → `"at_least"` with `measure: "length"`, `len<=` → `"at_most"` with `measure: "length"`, and `contains_all` / `includes_all` expanding into one `"contains"` check per substring). Offline `integer_relation` ASTs require `left`, `compare` in `eq`, `le`, or `ge`, `right`, valid leaf pointers, signed 64-bit base-10 string integers, `sum` or `product` with `2` to `8` arguments, depth at most `8`, and at most `64` nodes.

It says no when:

- `doc` is not an object, `steps` is missing or empty, a step carries an invalid `"target"` value outside `"prompt"` | `"both"`, or a step mixes conflicting aliases or combines `from` and `input` → `invalid-document`
- `criteria_scope` is empty, not an array, or contains blank entries (checked before binding IDs) → `invalid-criteria-scope`
- `seeds` contain a circular reference → `seed-cycle`
- `$step` or `$step_result` appears inside `checks` → `invalid-step-ref`
- a check operator, pointer, or `integer_relation` AST breaks its bounds → `invalid-check`
- `storySource` has criteria and a positional check, override, exemption, or scope reference exceeds the Story criterion count → `unknown-criterion`
- a `: label` suffix disagrees with the Story's criterion text → `story-criterion-mismatch`

For example: an `integer_relation` node with `9` arguments inside `sum`, or a `checks` entry containing `{"$step": "s1#/id"}`, fails offline with `invalid-check` or `invalid-step-ref` before any test runs.

For HTML check tuples, validate string selectors and selector objects with the same rules. An object needs a lowercase string `tag`. Its optional `attributes` object accepts up to `64` names with string values. Names preserve case and may contain dots, as in `viewBox` and `data-x.y`. Both `id` and `class` are valid. Report malformed selectors with `invalid-check`.

## Explicit criterion binding

### `classifyExplicitCriteriaBinding`

Compares an explicit `criteria` map against `storySource` (allowing a subset when `allowSubset` is `true`) and classifies the binding status.

**Every explicit criterion map falls into exactly one of four states: `already-bound`, `legacy-unbound`, `stale-content-id`, or `text-mismatch`.**

When all entries match the Story's criteria (either already hashed or legacy labels like `AC1`), it returns `bindings` mapping each old ID to its content-bound `ac-sha256-...` ID.

For example: a scenario using `AC1` whose text matches criterion 1 of `user_stories/ledger.md` classifies as `legacy-unbound` with a binding from `AC1` to its `ac-sha256-...` ID.
