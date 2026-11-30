# Scenario size hygiene

Evaluate parsed PDD scenario documents offline against configurable step and serialized state byte limits while recording declared simulated ports as factual context. Emit non-blocking `scenario-oversized` advisories suggesting focused companion files (`tests/<story>.<focus>.json`) purely in memory with zero AI calls, zero network calls, and zero file writes.

## Dependencies

None.

## Domain decisions

### Thresholds, severity, and companion guidance

- **Defaults:** `DEFAULT_SCENARIO_MAX_STEPS = 15` (matching `stories.md` cap `15`; live hosted-interpreter scaling confirmed 10–15 sequential mutating steps pass without state-copy drift) and `DEFAULT_SCENARIO_MAX_WORLD_BYTES = 16384` (16 KiB across serialized `initial_world` and `seeds`).
- **Non-blocking default:** `scenario-oversized` emits `defaultSeverity: 'warn'` so offline lint exits `0` unless `"rules": { "scenario-oversized": "error" }` (or `"off"`) is set in `pdd.json`.
- **No client call-cap guesswork:** `pdd` imposes no client-side `max_calls` shrink-clamp (`prompt-runtime` owns execution caps), never compares against guessed caps, and never multiplies `simulation` ports by step count. Count distinct keys in plain-object `doc.simulation` as informational `simulated_ports` only.
- **Companion path:** from `dir/stem.json`, derive `<story>` before the first `.` in `stem` (or `stem` if none) and suggest `dir/<story>.<focus>.json` (default `tests/<story>.<focus>.json`).

| Metric | Formula | Default limit | Reason when exceeded |
|---|---|---|---|
| `steps` | `doc.steps.length` | `15` (`maxSteps`) | `<steps> scenario steps (limit: <maxSteps>)` |
| `state_bytes` | UTF-8 byte length of compact JSON `initial_world` + `seeds` (each when present) | `16384` (`maxWorldBytes`) | `<state_bytes> serialized state bytes (limit: <maxWorldBytes>)` |
| `simulated_ports` | Key count of plain-object `doc.simulation` (`0` otherwise) | Informational only | Never triggers alone; shown as `(<simulated_ports> simulated port[s])` when non-zero on oversized finding |

### Evaluation and batch collection

- **Skip rules:** `evaluateScenarioHygiene` never mutates `doc`; return `{ oversized: false, metrics: { steps: 0, state_bytes: 0, simulated_ports: 0 }, reasons: [], finding: null }` when:
  - `doc` is not a plain object,
  - `doc.steps` is not an array,
  - `doc.cases` is an array, or
  - `doc.schema_version` starts with `'pdd.native-cases.'`.
- **Limit normalization:** use integer `maxSteps` (`>= 1`, fallback `15`) and `maxWorldBytes` (`>= 1`, fallback `16384`). Collect exceeded reasons in table order (`steps`, `state_bytes`); when empty, return `{ oversized: false, metrics, reasons: [], finding: null }`.
- **Oversized finding:** when `reasons` is non-empty, return `{ oversized: true, metrics, reasons, finding }`:

| Field | Value |
|---|---|
| `filePath`, `line`, `order` | `path`, `1`, `12` |
| `code`, `category`, `defaultSeverity`, `rerun` | `'scenario-oversized'`, `'scenario hygiene'`, `'warn'`, `'pdd lint'` |
| `detail` | `Scenario "<path>" has <reasons joined by " and "><portNote>.` (`<portNote>`: `""` for `0`, `" (1 simulated port)"` for `1`, `" (<simulated_ports> simulated ports)"` for `> 1`) |
| `fix` | `Split into focused companion scenarios (<companionPath>) or adjust "lint.scenario" in pdd.json` |

- **Collection (`collectScenarioHygieneFindings`):** deduplicate and sort candidates via shared `isCandidateScenarioJsonPath` (`src/shared/test-paths.mjs`), skipping fixtures, tooling configs, `cases.json`, `*-cases.json`, `*.cases.json`, `app-map.json`, `*.app-map.json`, unreadable, non-JSON, and native-cases files.
- Evaluate each candidate with `scenarioConfig` overrides (`{ maxSteps, maxWorldBytes }`) and return non-null `finding` objects.

## Operations

Module: `src/core/lint/scenario-hygiene.mjs`.

| Operation | Input | Output |
|---|---|---|
| `DEFAULT_SCENARIO_MAX_STEPS`, `DEFAULT_SCENARIO_MAX_WORLD_BYTES` | — | `15`, `16384` |
| `evaluateScenarioHygiene` | `doc`, `{ path = 'tests/story.json', maxSteps = 15, maxWorldBytes = 16384 } = {}` | `{ oversized, metrics, reasons, finding }` |
| `collectScenarioHygieneFindings` | `{ realRoot, scenarioPaths = [], readFile, scenarioConfig = {} } = {}` | `finding[]` |
