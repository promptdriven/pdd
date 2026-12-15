# Formal-to-Vector Short JSON export

Converts deterministic formal test specs (`pdd.formal-vectors.v1`) and Quint/Apalache Informal Trace Format (ITF) JSON traces into `pdd lint`-clean Short JSON companion scenarios (`tests/<Story>.<focus>.json`) offline with zero AI or network calls.

Boundary tables and model-checker counterexamples often use large integers, chained steps, or dozens of cases. Writing uncompilable JSON, rounding big integers, splitting a `$step` chain across two files, or silently overwriting paths on disk would break replay and corrupt a repository.

**In short**
- Starts when a person runs `pdd vector export` over stdin or a file, or calls the pure exporter on a formal spec or ITF trace.
- Limits: default `15` steps per file (configurable `1..1000`), dry-run by default (writes `0` files without `--write`), exact arbitrary-precision integers, and at least `2` states for an ITF trace.
- When it says no: returns `{ ok: false, refusal: { code, section, message, hint } }` (exit `1`) or a usage/path error (exit `2`), and writes zero files.

![Inputs, outputs and dependencies of cli/vector-export](../../.pdd/cards/cli/vector-export.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `exportFormalVectors` | `{ inputDoc, options?: { entryPath?, storyPath?, defaultOp?, defaultCriterion?, storySource?, maxSteps?, split?, outputBasePath? } }` | `{ ok: bool, schema_version?, files?, warnings?, refusal? }` | `missing-cases`, `missing-checks`, `invalid-pointer`, `max-steps-exceeded`, `step-chain-exceeds-max-steps`, `invalid-step-ref`, `patch-null-deletes-key` | `scenario-compile.compileScenario` |
| `normalize_itf_value` | `{ value }` | `{ value }` | — | — |
| `convert_itf_trace` | `{ input, story_path?, entry_path?, default_op?, default_criterion?, initial_world?, simulation? }` | `{ spec }` | `invalid-itf` | — |
| `run_vector_export_with_io` | `{ request, stdin_text? }` | `{ exit_code: int, stdout, stderr }` | `usage_error`, `io_error` | `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`

## Dependencies

- [Short scenario compiler](scenario-compile.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One export from start to finish

Dev has a `pdd.formal-vectors.v1` file for `prompts/option-grant.prompt.md` with `2` boundary cases: a valid grant with `shares: 10` and `strike_cents: 4200`, and a `0`-share case expecting error `pool_exhausted` and `0` calls to `ledger.save`. He runs `pdd vector export` without `--write`. The exporter validates both cases, checks every RFC 6901 JSON Pointer, formats idiomatic Short JSON preserving exact integers and authored key order, and verifies the chunk through `scenario-compile.compileScenario`. It prints the verified preview (`step_count: 2`), writes zero files on disk, and exits `0`. **Every exported file compiles cleanly before anything is returned or written.**

## Converting formal specs and ITF traces

### `exportFormalVectors`

Converts a `pdd.formal-vectors.v1` document or Quint ITF trace into verified Short JSON file objects and returns `{ ok: true, schema_version: "pdd.formal-vectors-export.v1", files: [{ path, text, doc, step_count, check_count }], warnings }` or `{ ok: false, refusal: { code, section, message, hint } }`.

**Every emitted Short JSON chunk is verified through `scenario-compile.compileScenario` and must pass with zero refusals and zero `patch-null-deletes-key` warnings.**

Callers may pass options inside `options` (or at the top level). An input is detected as an ITF trace when it has an array `states` with `#meta` on the root or any state.

Validation checks all cases and IDs across the whole input before filtering: it requires an object input, a non-blank effective `entry_path`, a non-empty `cases` array, known keys only, unique step IDs, RFC 6901 pointers starting with `/`, and at least one check per case. When cases declare per-case `entry_path` and `entryPath` (`--entry PATH`) is set, it keeps only cases whose trimmed effective entry equals `PATH`, preserving original order and default `"case-1"` IDs.

Each exported file carries the idiomatic Short JSON `doc` (not the expanded canonical v1 output), its pretty-printed JSON `text`, its `path`, `step_count` (the number of steps in `doc.steps`), and `check_count` (the total number of check tuples across those steps). Top-level `doc` preserves exact integers outside IEEE-754 safe precision (`9007199254740993`), keeps insertion key order (numeric array-index keys first ascending), omits `schema_version`, `criteria`, and empty `initial_world`, `simulation`, or `seeds`, and never emits `criteria_scope` or `check_exemptions`. Each case becomes a Short JSON step with `id` (default `"case-1"`, `"case-2"`, …), `op` (falling back to `options.defaultOp` then `inputDoc.default_op`), optional per-step `entry_path` only when it differs from the top-level `entry_path`, `from` or `input` (default `{}`), optional `patch` and `set`, optional `error`, and `checks` as a map `{ "<criterion>": [...] }` keyed by the case criterion (default `options.defaultCriterion`, then `inputDoc.default_criterion`, then `"1"`). The check list appends in order: `["error", "=", error]` when `error` is set, `["result", pointer, "=", expected]` for each `expect` entry, `["world", pointer, "=", expected]` for each `expect_world` entry, and each explicit tuple from `case.checks`.

Before returning, each Short JSON chunk `doc` is passed to `scenario-compile.compileScenario` with `path`, optional `storyPath`, and optional `storySource`. Any compiler refusal is returned as `{ ok: false, refusal }`, and any `patch-null-deletes-key` warning fails the export. An advisory warning is added to `warnings` only when `"kind": "stateful"` or `"stateful": true` is set on a multi-step export with zero `$step` references.

Step limits default to `maxSteps: 15` (allowed range `1..1000`). Output paths default to `outputBasePath: "tests/formal-export.json"`, keeping `dir/name.json` unchanged for a single chunk. When `split` is `true`, connected `$step` intervals stay together in one chunk so no `$step` crosses a file boundary, and multi-chunk outputs are named `dir/name-01.json`, `dir/name-02.json`, … (zero-padded to at least `2` digits).

It says no when:

- `cases` is missing, non-array, empty, or empty after `--entry` filtering → `missing-cases`
- any case has zero checks → `missing-checks`
- any `expect` or `expect_world` key does not start with `/` → `invalid-pointer`
- selected steps exceed `maxSteps` with `split` false → `max-steps-exceeded`
- a single connected `$step` chain exceeds `maxSteps` even with `split` true → `step-chain-exceeds-max-steps`
- a retained `$step` points outside the selected cases → `invalid-step-ref`
- compiling a chunk reports a `patch-null-deletes-key` warning → `patch-null-deletes-key`

For example: exporting `3` cases with `maxSteps: 2` and `split: false` returns `ok: false` with `refusal.code: "max-steps-exceeded"`, whereas setting `split: true` and `outputBasePath: "tests/ledger.formal.json"` returns `ok: true` with `tests/ledger.formal-01.json` (`2` steps) and `tests/ledger.formal-02.json` (`1` step).

### `normalize_itf_value`

Recursively unwraps Quint ITF JSON value encodings into plain exact-precision JSON values and returns `{ value }`.

**ITF `{ "#bigint": "<digits>" }` numbers unwrap to exact arbitrary-precision integers without losing digits.**

It also unwraps `#tup` tuples, `#set` sets, and string-keyed `#map` maps recursively at every nesting level.

For example: `{ "balance": { "#bigint": "9007199254740993" } }` normalizes to `{ "balance": 9007199254740993 }`.

### `convert_itf_trace`

Converts a Quint/Apalache ITF trace into a `pdd.formal-vectors.v1` spec using state `0` as `initial_world` and states `1..n` as transition cases, returning `{ spec }`.

**An ITF trace needs at least `2` states so state `0` seeds `initial_world` and states `1..n` produce at least one checked transition step.**

State `0` populates `initial_world` with every key except `#meta`, `action`, `op`, `input`, `result`, and `error` (unless the caller supplies `initial_world`). Each transition state `i` becomes case `"case-<i>"` with `op` from `action`, `op`, or `default_op`, `criterion` from `default_criterion` (default `"1"`), `input` (default `{}`), and checks from nonblank `error`, else non-empty object `result` (`expect` entries `/<key>`), else changed non-meta state keys (or all non-meta state keys if none changed). Malformed ITF structures or traces with fewer than `2` states say no → `invalid-itf`.

For example: a 2-state trace starting at `balance: { "#bigint": "100" }` and stepping to `action: "withdraw"`, `input: { amount: { "#bigint": "25" } }`, `balance: { "#bigint": "75" }` emits `initial_world.balance: 100` and `1` `withdraw` step with `input.amount: 25`.

## Running the CLI export safely

### `run_vector_export_with_io`

Runs `pdd vector export` over stdin or an input file with optional `--write`, `--out`, `--split`, `--entry`, `--max-steps`, and `--json`, returning `{ exit_code, stdout, stderr }`.

**Dry-run is the default: zero files are created or modified unless `--write` is explicitly passed, and every output path is verified before any file is written.**

When `--write` is set, `--out` is required, and every target file path must sit strictly inside the repository root or platform temporary folder. Any NUL byte, backslash, `..`, repeated separator, `.` or `.git` segment, symlink ancestor or target below that root, non-directory ancestor, or non-regular target stops the write before touching disk.

It says no when:

- CLI arguments are invalid or `--write` is given without `--out` → `usage_error` (exit `2`)
- reading input fails or any output target fails path or symlink safety checks → `io_error` (exit `2`)
- input validation or scenario compilation refuses the export → exit `1` (writes zero files)

For example: running `pdd vector export --split --out ../escape.json --write` stops with `io_error` and exit `2` before creating any chunk file.
