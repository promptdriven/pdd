# Blind build

Tests whether prompts alone are clear enough to build a working module by handing fresh agents only the prompt packet, running Story cases on each build, and with `--builds 2` comparing both builds across case, decision, and probe inputs (`pdd test --blind-build`).

A prompt can look clear to its author while hiding unspoken assumptions that only pass because an agent saw the code or test cases. Building in isolation from prompts alone exposes ambiguity early, and counting harness crashes as inconclusive stops broken runs from looking like agreement.

**In short**
- Starts only when a person explicitly runs `pdd test --blind-build` (with 1 or 2 builds, or `--resume ID`).
- Limits: fresh builders and probers work in temp folders with zero access to `user_stories/`, `tests/`, scenarios, existing code, Git history, or chat.
- When it says no: missing Git, unknown agent, invalid `--resume`, or a changed prompt packet exits `2`; failing cases, disagreements, unfinished builds, or harness errors exit `1`.

![Inputs, outputs and dependencies of cli/blind-build](blind-build.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `is_harness_or_infra_failure` | `{ result }` | `{ inconclusive: bool }` | — | `code-transports.is_transport_or_harness_error` |
| `compare_builds` | `{ builds, collected_inputs }` | `{ inputs: int, agreed: int, differences, inconclusive, dropped }` | — | `code-transports.run_cli_step`, `code-transports.create_http_session` |
| `run_blind_build` | `{ root: text, words: text[], builds: int, agent?, timeout_min: int, resume?, json: bool }` | `{ exit_code: int }` | `git_required`, `unknown_agent`, `invalid_resume`, `packet_changed` | `compiled-test.execute_code_test_report`, `agent-adapters.run_step_agent_process`, `agent-config.load_agent_definitions`, `source.capture`, `fs.write` |

## External ports

- `source.capture`
- `fs.write`

## Dependencies

- [Compiled Story checks](compiled-test.prompt.md)
- [Language-agnostic code transports](code-transports.prompt.md)
- [Own-agent adapters](agent-adapters.prompt.md)
- [Named local agents](agent-config.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One blind build with Omar

Omar runs `pdd test --blind-build --builds 2 orders`. PDD packs only `prompts/orders.prompt.md` and its declared dependencies into two fresh temp build folders and one read-only probe folder, stripping GitHub tokens from the child environments. Two fresh builders write independent implementations and `pdd-decisions.json`, while a fresh prober writes `pdd-probes.json` without any expected values. PDD runs the Story cases on both builds, validates the decision and probe inputs against the entry schemas, and runs them across both builds over `cli` or `http`. Every case passes and both builds return matching answers on every input, so the run exits `0`.

## Isolation, three roles, and exit rules

**Builders and probers receive only the prompt packet—never `user_stories/`, `tests/`, selected scenarios, existing code, Git history, or chat.**

A blind build uses three strict roles:

- Builder (1 or 2, fresh): implements the module from the packet alone inside `TMP/pdd-blind-ID/build-N/` and writes `pdd-decisions.json` listing open choices and example inputs.
- Prober (only with 2 builds, fresh, read-only): works inside `TMP/pdd-blind-ID/probe/` and writes `pdd-probes.json` listing ambiguous prompt readings and separating inputs, never writing expected values.
- PDD (0 AI calls): runs Story cases on each finished build, checks collected inputs against entry schemas, runs valid inputs across both builds, and writes manifests, logs, checkpoints, and reports under `.pdd/blind-build/`.

Briefs ask agents to maintain `pdd-progress.json` (`working`, `done`, or `stuck`). Unfinished runs capture `checkpoint: { progress, log_tail, reason }` in `.pdd/blind-build/ID/report.json` and `latest.json`. Exit `0` happens only when every case step of every build passed and, for 2 builds, every compared input agreed with zero differences and zero inconclusive harness errors. Exit `1` happens on test failures, build disagreements, unfinished builds, or inconclusive errors. Exit `2` happens on invalid arguments, unknown or missing agent binaries, or selection errors.

For example: both builds pass all Story cases, but one probe input makes build 1 return `42` and build 2 return `43`; PDD lists the item under `Builds disagree` and exits `1`.

## Checking errors, comparing builds, and running the workflow

The build packet carries prompt and dependency files and the configuration needed to interpret them. Ownership comes from owner lines in individual files.

### `is_harness_or_infra_failure`

Checks whether a step or probe result came from a harness or transport failure rather than the built module itself.

**Any transport or harness failure (`not_run`, `transport_error`, `door-*`, `transport-*`, `unbound-port`, `spawn-error`) marks the result `inconclusive: true` so two broken runs are never counted as agreement.**

For example: both builds fail to bind a local port and return `spawn-error`; `is_harness_or_infra_failure` marks both `inconclusive: true` instead of treating two identical errors as agreement.

### `compare_builds`

Validates collected decision and probe inputs against entry schemas, drops invalid inputs, runs every valid input across both builds over `cli` or `http`, and classifies every outcome.

**Temp build folder paths are normalized to `BUILD`, exact integer equality decides agreement, and any inconclusive harness error forces exit `1`.**

Reported items appear in four groups in fixed order:

1. `Builds disagree`
2. `Reported, no input separates the readings`
3. `Reported, builds agree`
4. `Reported, not compared`

For example: a prober emits one input missing a required field and one valid input; the bad input moves to `dropped`, while the valid input runs on both builds and lands in `Builds disagree` or `Reported, builds agree`.

### `run_blind_build`

Creates the prompt-only packet with preserved repo-relative paths, records `isolation: "folder"` in `.pdd/blind-build/ID/manifest.json` with symlink guards, strips GitHub tokens from child builder environments after optional Cloud seat acquisition, runs builders and prober, grades cases, compares builds, and saves reports.

**Resuming with `--resume ID` continues only unfinished build or probe folders and fails closed if any prompt in the packet changed.**

For example: Omar edits `prompts/orders.prompt.md` after a timeout and runs `pdd test --blind-build --resume 20260401-120000-ab12`; because the packet SHA-256 no longer matches, it says no with `packet_changed` and exit `2`.

It says no when:

- `root` is not inside a Git repository → `git_required`
- the chosen `--agent` is unknown or its binary is missing → `unknown_agent`
- `--resume ID` is malformed or its saved folders are missing → `invalid_resume`
- any packet prompt SHA-256 changed since the run started → `packet_changed`
