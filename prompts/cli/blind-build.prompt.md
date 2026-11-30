# Blind build

Verifies whether a prompt and its declared dependencies alone suffice to build its module by giving fresh agents only the prompt packet—never approved cases, existing code, or chat. Runs Story cases on each build and, with two builds, compares both builds across cases, decisions, and prober inputs to surface every multi-reading ambiguity.

## Dependencies

- [Compiled Story checker](compiled-test.prompt.md): Story selection, `executeCodeTestReport`, `implementationRoot`, `runCliStep`, and `writeLocalReport`.
- [Language-agnostic code transports](code-transports.prompt.md): `createHttpSession` and `isTransportOrHarnessError`.
- [Runtime seam](runtime-seam.prompt.md#public-contract): `captureSource`, `checkInput`, `exactValue`, `parseScenarioJson`, and `stringifyScenarioJson`.
- [Own-agent adapters](agent-adapters.prompt.md): `agentCommand` and `jobEnvironment` (from `src/shared/agent-process.mjs`).
- [Agent definitions](agent-config.prompt.md): `loadAgentDefinitions`.

## Domain decisions

### Blind-build pipeline

```mermaid
flowchart TD
  S["Select CLI or HTTP Stories"] --> P["Assemble prompt packet"]
  P --> R["Run builders and optional prober"]
  R --> C["Run Story cases per finished build"]
  C --> T{"Two finished builds?"}
  T -- "No" --> W["Write report and exit"]
  T -- "Yes" --> M["Compare collected inputs"]
  M --> H{"Harness or transport error?"}
  H -- "Yes" --> I["Record inconclusive"]
  H -- "No" --> G["Group items"]
  I --> W
  G --> W
```

### Opt-in isolation, packet boundary, and roles

- **Why blind and opt-in only:** Passing `pdd test --target code` cannot prove the prompt alone is enough when one agent saw cases, code, or chat (#3272); a blind builder removes that shared point of failure. Because it invokes agents and costs money, only `pdd test --blind-build` runs it—never another command or Autopilot.
- **Prompt packet:** Include selected Stories' entry prompts and declared dependencies—exact files `captureSource` selects minus `user_stories/`, `tests/`, and selected scenario paths. Keep Runtime interface blocks and repo-relative paths; exclude code, Git data, reports, and chat.
- **Folder isolation:** Each agent runs in a fresh directory under the system temp dir holding only the packet, instructed to read only that folder. This is not a sandbox (full access like Autopilot agents); report `isolation: "folder"`.

| Role | Count | Responsibilities |
|---|---|---|
| Builder (fresh agent) | `1` (default) or `2` | Prompt packet only; builds implementation so each entry's `implementation.command` runs from its folder; writes `pdd-decisions.json` |
| Prober (fresh agent) | `1` (only when `builds` is `2`) | Prompt packet only; no code; writes `pdd-probes.json` with multi-reading spots and separating inputs, never expected values |
| `pdd` (no AI) | Host | Runs Story cases on each finished build, runs collected inputs on both builds, compares results, merges all three sources |

- Builder decisions are leads, not proof (a builder misses unnoticed choices like accepting `-0`); keep measured build differences apart from agent text. Missing or malformed `pdd-decisions.json` or `pdd-probes.json` is reported (`decisions: null`, with reason) and never stops cases.

### Agent launch and execution steps

- Match `agent` by `name` or `id` ignoring case (else first definition); unknown name prints `Unknown agent: NAME` to `stderr` and exits `2` before any work.
- Launch via `agentCommand` with `jobEnvironment(env, {stripGithubTokens: true})` plus the definition's `env` so builders cannot alter GitHub. Run builders and prober concurrently; terminate the full process group on timeout and mark not finished.
- Execution steps:
  1. Resolve Git root and selected Stories with compiled-checker rules; Stories need at least one runnable `cli` or `http` step, else print `Blind build needs a Story with a CLI entry (or HTTP target): STORY: REASON` lines and exit `2`.
  2. Write `.pdd/blind-build/ID/manifest.json`: `{id, commit, dirty, stories, files: [{path, sha256, bytes}], excluded: ["user_stories/", "tests/", "selected scenarios", "code", "chat"], isolation: "folder"}`.
  3. Create `TMP/pdd-blind-ID/build-N/` (and `probe/` with 2 builds), copy packet into each, start agents logging to `.pdd/blind-build/ID/build-N.log` and `probe.log`.
  4. For each finished build, run `executeCodeTestReport` with `implementationRoot` set to the build folder (skip unfinished builds).
  5. With 2 finished builds, run collected inputs over `cli` (`runCliStep`) or `http` (managed `createHttpSession` closed in `finally`) and compare via `compareBuilds`.
  6. Write `.pdd/blind-build/ID/report.json` and `.pdd/blind-build/latest.json` (same `.pdd` symlink guards and `.pdd/.gitignore` seeding as compiled checker), keep build folders for review, and print report.

### Agent briefs and probe questions

- Every brief lists each entry prompt with `implementation.command` and its input schema, warning that every written input must match that schema strictly using only listed fields because inadmissible inputs are dropped (preventing spurious fields like `stdin`).
- **Builder brief:** Names the folder, restricts reads to that folder (no tests, other code, or Git history), and requires each entry command to run from that folder.
- Builders write `pdd-decisions.json` as an array of `{topic, prompt_says, choice, example}` (`prompt_says` quotes prompt words or `"silent"`, and `example` is `{entry_path, operation, input}` including small choices like formats, signs, leading zeros, rounding, and error order).
- **Prober brief:** Names the folder; forbids writing code or reading outside; requires sentence-by-sentence review via the 7 questions below; writes `pdd-probes.json` array of `{topic, readings, inputs}` (`inputs` are `{entry_path, operation, input, outcomes}` separating readings without picking a winner).
- **Seven domain-general probe questions** (catching structural readings beyond instinct, such as which total is divided rather than only how per-person cents round):
  1. Which value is meant: before or after an earlier step changed it (rounding, trimming, sorting, normalizing, filtering)?
  2. Same value, different form: equivalent inputs treated alike (case, extra spaces, `2` vs `2.0`, relative vs absolute paths, empty string vs missing)?
  3. Edges: at a limit, just past it, empty, one item, very large.
  4. Overlapping rules: when two rules apply, which wins (e.g. error order)?
  5. Unmentioned cases: one argument too many or too few, repeated items, unusual characters.
  6. Parts that must agree: parts adding up to a whole, count matching a list—could a reading make them disagree?
  7. Order and format: line/item order, spaces, final newline, letter case.
- `pdd` does not synthesize inputs. A probe input separates readings when `outcomes` has one entry per reading and not all are equal; count them per probe as `separating_inputs`.

### Build comparison, harness failures, and item grouping

- Compare only 2 finished builds (otherwise skip comparison and report why). Collect inputs from runnable case steps, decision examples, and probe inputs; drop and record schema-inadmissible inputs without running them.
- Compare full transport results (`exit_code`, `stdout`, `stderr` for `cli`; `status`, normalized headers excluding volatile `date`, exact-`BigInt` `body` for `http`), replacing each build's own folder path (given and resolved) with `BUILD`, using `parseScenarioJson`/`stringifyScenarioJson` and `exactValue` so integers above `2^53 - 1` never round.
- **Never count harness/transport/infra errors as agreement:** Classify `not_run`, `transport_error`, or harness/infra codes (`door-*`, `transport-*`, `unbound-port`, `unknown-sim-port`, `fixture-lookup-miss`, `missing-fixture-case`, `spawn-error`) via `isHarnessOrInfraFailure` as **inconclusive**—never `agreed`, even on identical errors.
- Record inconclusive inputs under `comparison.inconclusive`, leave `differs: null` on related decisions/probes, and exit `1` whenever `comparison.inconclusive` is non-empty.

First matching group wins:

| Order | Condition | Group |
|---|---|---|
| 1 | Inputs gave different results on the two builds | Builds disagree |
| 2 | Probe with `0` separating inputs (agreement proves nothing; person must decide) | Reported, no input separates the readings |
| 3 | Inputs compared and agreed | Reported, builds agree |
| 4 | Otherwise (1 build, unfinished build, or no input to run) | Reported, not compared |

### Checkpoints, timeouts, and resume

- Every brief requires updating `pdd-progress.json` after each step: `{status ("working"|"done"|"stuck"), done, doing, stuck_on}` (`stuck_on` names the blocker or is `null`).
- Time limit is `--timeout MIN` (`1` to `120`, default `30`) per agent run. Unfinished runs (timeout, nonzero exit, or `"stuck"`) record `checkpoint: {progress, log_tail, reason}` with last `pdd-progress.json` (or `null` + reason) and last 20 log lines.
- Text output prints `build-N not finished (REASON): doing DOING; stuck on STUCK_ON`, plus `last log line: LINE` when no progress file exists, and the folder.
- `pdd test --blind-build --resume ID [--timeout MIN]` restarts fresh agents only in unfinished build/probe folders with the same brief, checkpoint, and `continue from this checkpoint` (keeping finished builds and blind folders), then reruns steps 4–6.
- Unknown/invalid `ID` (including `.` and `..`), invalid saved state, missing folders, or changed packet (any manifest `sha256` differs from current prompts) prints the reason and exits `2`.

### Report schema, text formatting, and exit codes

| Field | Shape |
|---|---|
| Metadata | `target: "blind-build"`, `id`, `commit`, `dirty`, `agent_runs`, `agent`, `isolation: "folder"`, `manifest` |
| `builds` | `[{build, folder, finished, checkpoint, cases, stories}]` (`checkpoint: null` if finished; unfinished has `cases: null`, `stories: []`; finished has `cases: {passed, total}`) |
| `comparison` | `null` with 1 build or unfinished build (plus `comparison_skipped: "build-N not finished"`); else `{inputs, agreed, differences, inconclusive, dropped}` |
| Items | `differences`: `{source ("case"|"decision"|"probe"), topic, entry_path, operation, input, results}`; `inconclusive`: `{source, topic, entry_path, operation, input, reason, results}`; `dropped`: `{source, topic, input, reason}` |
| `decisions` / `probes` | Per-build decisions with `differs` (`true`/`false`/`null`); prober list with `differs` and `separating_inputs` |

- Text summary: `Blind build: 12/12 cases · 2 builds agree on 40/42 inputs · 5 decisions, 3 probes` (1 build: `12/12 cases · 1 build · 5 decisions`; 2 builds: `12/12, 11/12`, substituting `not finished` and `builds not compared` when unfinished).
- Then print differences (with topic when known), grouped decisions/probes, `Dropped N inputs, never run: REASON (COUNT); …` if any, not-run steps, and manifest/report paths. Cut long text values at `300` chars; JSON stays whole.

| Condition | Exit code |
|---|---|
| Every case step of every build passed, commit known, and with 2 builds zero differences and zero inconclusive failures (not-run never counts as passed) | `0` |
| Any failed/not-run case, difference, inconclusive failure, unfinished builder, or unknown commit | `1` |
| Selection error, invalid options, unknown agent, no runnable CLI/HTTP Stories, or invalid `--resume` | `2` |

## Operations

Owned module: `src/core/blind-build.mjs`. Options: `root`, `words`, `builds` (`1` default or `2`), `agent`, `timeout` (default `30` min), `resume`, `json`. `ports`: `stdout`, `stderr`, `spawn` (default `spawnSync`), `runAgent({agent, cwd, input, env, log})` (async `{code}`), `agents` (default `loadAgentDefinitions`), `tmpdir` (default `os.tmpdir()`), `env` (default `process.env`), `now`, `id`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runBlindBuild` | `{ root, words, builds, agent, timeout, resume, json }`, `ports` (async) | Exit code (`0`, `1`, or `2`) | `captureSource`, `checkInput`, `executeCodeTestReport`, `runCliStep`, `createHttpSession`, `writeLocalReport`, `agentCommand`, `jobEnvironment`, `loadAgentDefinitions`, `parseScenarioJson`, `stringifyScenarioJson`, `compareBuilds` | None |
| `isHarnessOrInfraFailure` | `result` | Boolean | `isTransportOrHarnessError` | None |
| `compareBuilds` | `builds`, `collected`, `ports` | `{ inputs, agreed, differences, inconclusive, dropped }` | `exactValue`, `parseScenarioJson`, `stringifyScenarioJson`, `isHarnessOrInfraFailure`, `runCliStep`, `createHttpSession` | None |
