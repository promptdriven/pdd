# Formal-to-Vector Short JSON export

Convert deterministic formal test specs (`pdd.formal-vectors.v1` from Hypothesis, seeded PRNG loops, or finite boundary grids) and Quint/Apalache Informal Trace Format (ITF) JSON traces into `pdd lint`-clean PDD Short JSON companion scenarios (`tests/<Story>.<focus>.json`). All conversion, exact integer handling, compilation checks, and chunking run offline with zero AI or network calls.

## Dependencies

None.

## Domain decisions

### Output invariants and exact integers

- **Dry-run by default:** Write zero files unless `--write` (`write: true`) is supplied; otherwise return or print the generated Short JSON preview and exit `0`.
- **Exact integers:** Preserve integers outside IEEE-754 safe precision (`BigInt` and `JSON.rawJSON`), unwrapping Quint ITF `{ "#bigint": "<digits>" }` directly to exact integers without floating-point rounding.
- **Idiomatic Short JSON:** Omit `schema_version` and `criteria` so PDD binds numbered Story criteria automatically, omit empty `initial_world`, `simulation`, and `seeds`, and never emit `criteria_scope` or `check_exemptions`. Verify every emitted document compiles cleanly via the Short scenario compiler before returning or writing.
- **Option precedence:** Option overrides (`entryPath`, `storyPath`, `defaultOp`, `defaultCriterion`) override spec fields (`entry_path`, `story_path`, `default_op`, `default_criterion`), with criterion falling back to `"1"`.

### Input formats and conversion

```mermaid
flowchart TD
  In["Input JSON"] --> D{"Format?"}
  D -- "Formal vectors" --> V["Validate spec and cases"]
  D -- "ITF trace" --> U["Unwrap tags and transitions"]
  U --> V
  D -- "Other" --> R["Fail closed"]
  V --> C["Build checks and chunk"]
  C --> E["Compile-verify and emit"]
```

| Format | Detection | Conversion rules |
|---|---|---|
| `pdd.formal-vectors.v1` | `schema_version` is `"pdd.formal-vectors.v1"`, or plain object with array `cases` | Validate allowed keys below. Build a Short JSON step per case: `id` (default `"case-1"`, `"case-2"`, …), `op` (fallback `default_op`), per-step `entry_path` only when differing from top-level `entry_path`, `input` (default `{}` when `from` is omitted), optional `from`/`patch`/`set`/`error`, and `checks` keyed by `criterion` (default `default_criterion`, else `"1"`). |
| Quint / Apalache ITF trace | Plain object with array `states` where root or `states[0]` has `"#meta"` | Unwrap `#bigint`, `#tup`, `#set`, and string-keyed `#map` recursively. Require at least `2` states (`states[0]` initial, `states[1..n]` transitions) and strip `#meta`. Derive `initial_world` from `states[0]` excluding `action`, `op`, `input`, `result`, and `error` unless explicit `initialWorld` is passed. Per transition: op from `state.action`, else `state.op`, else `defaultOp`; input from `state.input`, else `{}`; optional `state.error`; exact checks from `state.result` (object `/k` checks) or changed non-meta vars (`/<var> = <value>`). |

- Allowed top-level spec keys: `schema_version`, `story_path`, `entry_path`, `default_op`, `default_criterion`, `initial_world`, `simulation`, `seeds`, `cases`.
- Allowed case keys: `id`, `op`, `entry_path`, `criterion`, `input`, `from`, `patch`, `set`, `error`, `expect`, `expect_world`, `checks`.

### Check construction and fail-closed refusals

For each case, build checks in order:

1. If `error` is a nonblank string, set `step.error` to `error` and add `["error", "=", error]`.
2. For each `[pointer, expected]` in plain-object `expect` (in key order), require `pointer` starting with `/` (else refuse `invalid-pointer`) and add `["result", pointer, "=", expected]`.
3. For each `[pointer, expected]` in plain-object `expect_world` (in key order), require `pointer` starting with `/` (else refuse `invalid-pointer`) and add `["world", pointer, "=", expected]`.
4. Append explicit Short JSON tuples from `checks` (array of non-empty tuple arrays).
5. Require at least `1` check per case; zero checks refuse with `missing-checks`.

- Also fail closed (writing zero files) on non-object inputs, missing or blank `entry_path`, empty or non-array `cases`, unknown spec or case keys, duplicate step IDs, or `cases` count above `maxSteps` unless `split` is `true` (`max-steps-exceeded`).

### Companion chunking and CLI path safety

- When `split` is `true` and `cases` exceeds `maxSteps`, split cases sequentially in input order into chunks of at most `maxSteps` steps.
- `formatCompanionOutputPaths` returns `[basePath]` for `1` or fewer chunks (keeping `dir/name.json` unchanged); else `dir/name-01.json`, `dir/name-02.json`, … zero-padded to at least 2 digits (wider when `chunkCount` is `100` or more).
- `runVectorExport` reads `inputPath` (or stdin when `inputPath` is `"-"` or omitted with piped stdin). With `write: true`, validate repo-safe regular output paths—refusing path traversal, null bytes, repo-escaping absolute paths, and symlinks—and write only when `write: true`.
- CLI exit codes: `0` success, `1` validation or compile refusal, `2` usage, argument, or I/O error.

## Operations

Owned module: `src/core/lint/vector-export.mjs`

| Constant | Value |
|---|---|
| `FORMAL_VECTORS_SCHEMA` | `"pdd.formal-vectors.v1"` |
| `FORMAL_EXPORT_RESULT_SCHEMA` | `"pdd.formal-vectors-export.v1"` |
| `DEFAULT_EXPORT_MAX_STEPS` | `15` |

| Operation | Input | Output | Errors |
|---|---|---|---|
| `normalizeItfValue` | `value` (pure) | Unwrapped ITF value (`#bigint`, `#tup`, `#set`, `#map`) | None |
| `convertItfTrace` | `itfDoc`, `{ storyPath, entryPath, defaultOp, defaultCriterion = "1", initialWorld, simulation } = {}` (pure) | `{ ok: true, spec }` or `{ ok: false, refusal }` | `invalid-pointer`, `missing-checks` |
| `formatCompanionOutputPaths` | `basePath`, `chunkCount` (pure) | Output path array | None |
| `exportFormalVectors` | `inputDoc`, `{ storyPath, entryPath, defaultOp, defaultCriterion = null, maxSteps = 15, split = false, outputBasePath = "tests/formal-export.json", storySource = null } = {}` (pure) | `{ ok: true, schema_version: FORMAL_EXPORT_RESULT_SCHEMA, files: [{ path, doc, text, step_count, check_count }], warnings }` or `{ ok: false, refusal: { code, section, message, hint } }` | `invalid-pointer`, `missing-checks`, `max-steps-exceeded` |
| `runVectorExport` | `{ cwd, inputPath, outPath, storyPath, entryPath, op, criterion, maxSteps, split, write, json }`, `ports` | Exit code (`0`, `1`, or `2`) | None |
