# Short scenario compiler

Turns authored Short JSON scenarios and omitted-`criteria` scenarios into canonical `prompt-runtime.program-scenario.v1` JSON offline, and binds legacy criterion IDs to content-bound hashes.

Hand-written scenarios use shorthands, macros, and large integers that must mean the same thing on every operating system and every run. Silent integer rounding, unexpanded macros, or drifted Story criteria would let broken tests look green.

**In short**
- Starts when `pdd lint`, `pdd test`, `pdd vector export`, or `pdd test --bind-criteria` reads a scenario file or Story.
- Limits: exact arbitrary-precision integers, `integer_relation` trees of 2 to 8 args, depth at most `8`, and at most `64` nodes; zero network or disk writes.
- When it says no: it returns a coded refusal (`invalid-document`, `seed-cycle`, `invalid-step-ref`, `story-criterion-mismatch`, and peers) and leaves the input untouched.

![Inputs, outputs and dependencies of cli/scenario-compile](../../.pdd/cards/cli/scenario-compile.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `extractStoryCriteria` | `{ story_source: text }` | `{ criteria: [{ index: int, text: text }] }` | — | — |
| `parseExactScenarioJson` | `{ text: text }` | `{ value }` | `invalid_json` | — |
| `compileScenario` | `{ doc, path?, storyPath?, storySource? }` | `{ doc: ScenarioSpec, changed: bool, refusal?, warnings }` | `invalid-document`, `invalid-criteria-scope`, `seed-cycle`, `invalid-step-ref`, `invalid-check`, `unknown-criterion`, `story-criterion-mismatch` | — |
| `classifyExplicitCriteriaBinding` | `{ doc, storyPath?, storySource, allowSubset?: bool }` | `{ kind: "already-bound" \| "legacy-unbound" \| "stale-content-id" \| "text-mismatch", bindings? }` | — | — |
| `bindScenarioCriteriaText` | `{ text: text, path?, storyPath?, storySource }` | `{ text: text, changed: bool, refusal? }` | `story-criteria-missing`, `stale-content-id`, `text-mismatch` | — |

## Shared state

- `scenarios` — `r/w` — [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One scenario compile from start to finish

Leo writes `tests/ledger.json` in Short JSON with a `seeds.base` balance of `9007199254740993` and two steps using shorthand `id`, `op`, and `"1"` check keys. When `pdd lint` runs, the compiler reads `user_stories/ledger.md` and extracts its numbered criteria under `## Acceptance criteria`. It hashes each criterion with the Story path to make `ac-sha256-...` IDs and binds key `"1"` to the first criterion. It expands `$use` on `seeds.base` without rounding `9007199254740993`, normalizes `=` checks to `equals`, and returns canonical `program-scenario.v1` JSON with `changed: true` and zero warnings. **Compilation never writes to disk or mutates the caller's input.**

## Reading Stories and exact JSON

### `extractStoryCriteria`

Reads a Story's Markdown text and returns its ordered acceptance criteria as `{ criteria: [{ index, text }] }`.

**Windows, macOS, and Unix line endings always produce the exact same criterion list and hashes.**

Before scanning, the parser normalizes LF, CRLF, CR, and any leading UTF-8 BOM. It recognizes `##` and `###` acceptance headings (`## Acceptance` and `## Acceptance Criteria`, case-insensitive). Inside that section it reads a numbered list starting at `1`, or falls back to top-level bullets when no numbered list exists. Each content-bound ID is `ac-sha256-<first-48-hex-sha256(storyPath + "\0" + text)>`.

For example: `user_stories/ledger.md` with CRLF endings and two numbered items yields indexes `1` and `2` with the exact same `ac-sha256-...` IDs as the LF copy.

### `parseExactScenarioJson`

Parses scenario JSON text into a value structure that preserves arbitrary-precision integers and authored key order.

**Integers outside IEEE-754 safe precision never round to floating-point approximations.**

Malformed JSON says no → `invalid_json`.

For example: parsing `{"balance": 9007199254740993}` keeps `9007199254740993` intact instead of rounding it to `9007199254740992`.

## Compiling Short JSON into canonical scenarios

### `compileScenario`

Compiles a Short JSON scenario or an omitted-`criteria` `program-scenario.v1` document into a canonical [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec) and returns `{ doc, changed, refusal?, warnings }` (with `refusal: null` and `warnings: []` on a clean compile).

**Canonical `program-scenario.v1` documents that already declare explicit `criteria` pass through unchanged with `changed: false`.**

A document triggers Short JSON compilation when it sets `schema_version` to `pdd.scenario.short.v1`, omits `schema_version`, omits `criteria`, uses top-level `seeds` or singular `entry_path`, uses `$use`, `$from`, `$json`, or `$step` macros, uses shorthand `id`, `op`, `error`, `from`, `patch`, or `set`, writes `checks` as a map or tuple, or uses operator aliases.

When `criteria` is omitted and `storySource` has criteria, the compiler emits content-bound `ac-sha256-...` IDs (or `AC1`..`ACn` when `storyPath` is absent). It maps positional references (`1`, `"1"`, `"AC1"`, `"ac-1"`, labeled `"2: text"`, or omitted on a 1-criterion Story) across `checks`, `simulation_overrides`, `check_exemptions`, and `criteria_scope`. Any `: label` suffix is checked case-insensitively against the referenced Story criterion text. When `criteria` is omitted and `storySource` is absent or has no criteria, compilation still succeeds with `refusal: null`: it omits `criteria` from the compiled document and maps positional references (`1`, `"1"`, `"AC1"`, `"ac-1"`) to `"AC1"`..`"ACn"` (keeping other nonblank criterion IDs as-is).

Seeds resolve lazily. Value macros `{"$use" | "$from" | "$seed", "patch"?, "set"?}` apply RFC 7396 Merge Patch and then RFC 6901 Pointer `set`, while leaving external file references like `{"$seed": "path.json"}` untouched. Whenever any `patch` sets a property to `null`, the compiler emits the non-breaking warning `patch-null-deletes-key` reminding authors to use `"set": { "/ptr": null }` for nullable fields. `{"$json": inner}` expands to exact JSON text. `{"$step": spec}` expands to `{"$step_result": { step_id, path }}` inside `step.input` only.

Steps normalize `id`, `op`, and `error`, auto-infer `expected_error` from a single `/code = "..."` error check, and accept `checks` as a criterion-keyed map `{ "<criterion>": [tuple, ...] }` or an array of `[criterion, ...]` tuples or check objects. Valid check tuples cover `["result" | "world", "/<ptr>", <op>, <expected>]`, `["error", <op>, "<code>"]` (compiled to `target: "error", path: "/code"`), and `["calls", "<resource>.<op>" | "internal:<node>" | "<node>.<resource>.<op>", <op>, <count>]`, normalizing operator aliases (`=`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `len>=`, `len<=`, `contains_all`, `includes_all`). Offline `integer_relation` ASTs require `left`, `compare` in `eq`, `le`, or `ge`, `right`, valid leaf pointers, signed 64-bit base-10 string integers, `sum` or `product` with `2` to `8` arguments, depth at most `8`, and at most `64` nodes.

It says no when:

- `doc` is not an object, `steps` is missing or empty, or a step mixes conflicting aliases or combines `from` and `input` → `invalid-document`
- `criteria_scope` is empty, not an array, or contains blank entries (checked before binding IDs) → `invalid-criteria-scope`
- `seeds` contain a circular reference → `seed-cycle`
- `$step` or `$step_result` appears inside `checks` → `invalid-step-ref`
- a check operator, pointer, or `integer_relation` AST breaks its bounds → `invalid-check`
- `storySource` has criteria and a positional check, override, exemption, or scope reference exceeds the Story criterion count → `unknown-criterion`
- a `: label` suffix disagrees with the Story's criterion text → `story-criterion-mismatch`

For example: an `integer_relation` node with `9` arguments inside `sum`, or a `checks` entry containing `{"$step": "s1#/id"}`, fails offline with `invalid-check` or `invalid-step-ref` before any test runs.

## Explicit criterion binding

### `classifyExplicitCriteriaBinding`

Compares an explicit `criteria` map against `storySource` (allowing a subset when `allowSubset` is `true`) and classifies the binding status.

**Every explicit criterion map falls into exactly one of four states: `already-bound`, `legacy-unbound`, `stale-content-id`, or `text-mismatch`.**

When all entries match the Story's criteria (either already hashed or legacy labels like `AC1`), it returns `bindings` mapping each old ID to its content-bound `ac-sha256-...` ID.

For example: a scenario using `AC1` whose text matches criterion 1 of `user_stories/ledger.md` classifies as `legacy-unbound` with a binding from `AC1` to its `ac-sha256-...` ID.

### `bindScenarioCriteriaText`

Rewrites legacy criterion IDs or omitted `criteria` in raw scenario JSON text to content-bound `ac-sha256-...` IDs for `pdd test --bind-criteria`, returning `{ text, changed, refusal? }`.

**When anything does not match the Story cleanly, the text comes back unchanged.**

It says no when:

- `storySource` has zero acceptance criteria → `story-criteria-missing`
- an existing `ac-sha256-...` ID no longer matches the Story's current hash → `stale-content-id`
- an explicit criterion's text disagrees with the Story → `text-mismatch`

For example: Leo edits criterion 1 in `user_stories/ledger.md` without updating `tests/ledger.json`. Running `bindScenarioCriteriaText` returns `stale-content-id` and leaves `tests/ledger.json` untouched.
