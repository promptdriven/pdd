# Scenario size hygiene

Checks a parsed scenario file offline against step count and serialized state byte limits, and warns when a scenario grows too large to stay focused.

Oversized scenarios bundle unrelated behaviors into one brittle run that is slow to debug and hard to review. Counting simulated ports or guessing call caps would raise false alarms on normal 10 to 15 step scenarios, so the check uses concrete size limits only.

**In short**
- Starts when offline `pdd lint` checks a parsed Story scenario document.
- Limits: default `15` steps and `16384` bytes (`16 KiB`) across compact `initial_world` plus `seeds`.
- When it fails: `oversized` is `true` with non-blocking `scenario-oversized` (`defaultSeverity: "warn"`) and companion split advice; offline lint still exits `0` unless the repo overrides severity to `"error"`.

![Inputs, outputs and dependencies of cli/scenario-hygiene](../../.pdd/cards/cli/scenario-hygiene.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `evaluateScenarioHygiene` | `{ doc, options?: { path?, maxSteps?, maxWorldBytes? } }` | `{ oversized: bool, metrics: { steps, state_bytes, simulated_ports }, reasons: text[], finding? }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## One hygiene check from start to finish

Priya runs `pdd lint` on `tests/ledger.json`, which has `15` steps and `15` bytes of `initial_world`. The check measures `steps: 15`, `state_bytes: 15`, and `simulated_ports: 0`. Both numbers stay at or below the default limits of `15` steps and `16384` bytes. It returns `oversized: false`, empty `reasons`, and `finding: null`. When Priya adds a 16th step, the check returns `oversized: true` with a non-blocking `scenario-oversized` warning suggesting `tests/ledger.<focus>.json`. **A normal 15-step scenario with any number of simulated ports passes with zero warnings.**

## Measuring scenario size

### `evaluateScenarioHygiene`

Inspects one parsed scenario object purely in memory without mutating `doc` or reading files, and returns `{ oversized, metrics, reasons, finding }`.

**Only step count and compact serialized state bytes can trigger `scenario-oversized`; simulated ports are recorded for context only.**

If `doc` is not a plain object, lacks an array `steps`, carries an array `cases`, or has a `schema_version` starting with `pdd.native-cases.`, the check treats it as out of scope and returns `{ oversized: false, metrics: { steps: 0, state_bytes: 0, simulated_ports: 0 }, reasons: [], finding: null }`.

Limits default to `maxSteps: 15` and `maxWorldBytes: 16384` (`16 KiB`). Callers may supply `path`, `maxSteps`, and `maxWorldBytes` inside `options` (or at the top level). Any non-integer override or integer below `1` falls back to its default.

The check measures three metrics and tests the two limits in order (`steps` first, then `state_bytes`):

| Metric | How it is measured | Default limit | Reason text when exceeded |
|---|---|---|---|
| `steps` | Length of `doc.steps` | `15` | `<steps> scenario steps (limit: <maxSteps>)` |
| `state_bytes` | UTF-8 byte length of compact JSON `initial_world` (when present) plus compact JSON `seeds` (when present) | `16384` | `<state_bytes> serialized state bytes (limit: <maxWorldBytes>)` |
| `simulated_ports` | Distinct key count of plain-object `doc.simulation` (`0` otherwise) | None (context only) | Appends ` (1 simulated port)` or ` (<N> simulated ports)` to the finding detail when non-zero |

When neither limit is exceeded, `oversized` is `false`, `reasons` is `[]`, and `finding` is `null`. Never compare against a guessed call cap and never multiply `simulated_ports` by `steps`.

When one or both limits are exceeded, `oversized` is `true` and `finding` is:

- `filePath`: `path`
- `line`: `1`
- `order`: `12`
- `code`: `"scenario-oversized"`
- `category`: `"scenario hygiene"`
- `defaultSeverity`: `"warn"`
- `detail`: ``Scenario "<path>" has <reasons joined by " and "><portNote>.``
- `fix`: ``Split into focused companion scenarios (<companionPath>) or adjust "lint.scenario" in pdd.json``
- `rerun`: `"pdd lint"`

To build `<companionPath>` from `dir/stem.json`, take `<story>` as the prefix before the first `.` in `stem` (or `stem` when there is no dot) and form `dir/<story>.<focus>.json` (defaulting to `tests/<story>.<focus>.json`).

For example: `tests/ledger.json` with `16` steps and `0` simulated ports produces `oversized: true`, `finding.code: "scenario-oversized"`, `finding.defaultSeverity: "warn"`, detail containing `16 scenario steps (limit: 15)`, and fix containing `tests/ledger.<focus>.json`. Meanwhile `tests/connector.approved-chat.json` with `6` steps and `10` simulated ports produces `oversized: false`, `metrics.simulated_ports: 10`, and `finding: null`.
