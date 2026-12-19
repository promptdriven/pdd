# Scenario-only split Story checks

Validates `--scenario-only` CLI invocations and reconciles split-Story check outcomes for `pdd test` and `pdd lint --remote`.

A single companion file only checks part of a split Story. Without strict flag validation and outcome reconciliation, a passing companion could be mistaken for a complete Story pass, pollute pass caches and verification records, or silently hide omitted sibling criteria on unflagged runs.

**In short**
- Starts when a person passes `--scenario-only` to `pdd test` or `pdd lint --remote`, or when a hosted split-Story check or saved readback finishes.
- Limits: zero filesystem or network I/O; invalid `--scenario-only` invocations exit `2` before network; `--scenario-only`, partial, readback, and remote-lint results never populate pass caches or verification records.
- When it says no: bad invocations return `allowed: false` with exit `2` and one error code; unflagged split-Story runs preserve exit `5` instead of turning green.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/scenario-only-check](../../.pdd/cards/cli/scenario-only-check.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_scenario_only_invocation` | `{ command: "test" \| "lint", remote?: bool, scenario_only: bool, scenario_only_value?: text, targets?: { raw: text, is_directory: bool }[], flags?: text[] }` | `{ allowed: bool, exit_code: int, forward_scenario_only: bool, error_code?: text }` | — | — |
| `reconcile_split_story_outcome` | `{ command: "test" \| "lint_remote", scenario_only: bool, readback?: bool, all_siblings_run: bool, omitted_criteria: text[], scenario_checks_total: int, scenario_checks_passed: int, scenario_checks_failed: int, client_exit_code: int, client_error_code?: text }` | `{ exit_code: int, scenario_passed: bool, story_passed: bool, partial_story: bool, scenario_only: bool, omitted_criteria: text[], populate_pass_cache: bool, eligible_for_verification_record: bool, guidance: text or null }` | — | — |

</details>

## Running one companion file cleanly

Maya splits `user_stories/echo.md` across `tests/echo.json` (`return-red`) and `tests/echo.blue.json` (`return-blue`). First she runs `pdd test tests/echo.json` without flags. Because `return-blue` lives in an unselected sibling file, the hosted check stops with exit `5` and asks her to run the full Story or pass `--scenario-only`. Next she runs `pdd test tests/echo.json --scenario-only --fresh`. The validator accepts the explicit file target and forwards `--scenario-only`. Her in-scope check passes with exit `0`, showing `partial_story: true`, `story_passed: false`, and `omitted_criteria: ["return-blue"]`, while leaving pass caches and verification records untouched. **A passing companion file never certifies a full Story pass.**

## Validating scenario-only invocations

### `validate_scenario_only_invocation`

**Validate `--scenario-only` as a bare boolean flag for explicit non-directory targets on `pdd test` or `pdd lint --remote` before touching the network.**

```mermaid
flowchart TD
  A["Caller invokes command"] --> B{"Scenario-only flag set?"}
  B -- No --> P["Allow without forwarding"]
  B -- Yes --> C{"Bare flag on hosted test or remote lint?"}
  C -- No --> R["Reject before network"]
  C -- Yes --> D{"Explicit file targets only?"}
  D -- No --> R
  D -- Yes --> E{"Any conflicting flag?"}
  E -- Yes --> R
  E -- No --> F["Allow and forward flag"]
```

When `scenario_only` is `false` and `scenario_only_value` is absent or `null`, return `{ allowed: true, exit_code: 0, forward_scenario_only: false }` and omit `error_code`.

Otherwise check the following rules from top to bottom and stop at the first match. Every rejection returns `allowed: false`, `exit_code: 2`, `forward_scenario_only: false`, and the matching `error_code`.

| # | Condition | Answer |
|---|---|---|
| 1 | `scenario_only_value` is present and not `null` (including `""`) | `error_code: "unexpected_value"` |
| 2 | `command` is `"lint"` and `remote` is not `true` | `error_code: "remote_required"` |
| 3 | `command` is neither `"test"` nor `"lint"` | `error_code: "unsupported_command"` |
| 4 | `targets` is absent or empty | `error_code: "missing_target"` |
| 5 | Any target has `is_directory: true`, trimmed `raw` equal to `""`, `"."`, or `".."`, or `raw` ending with `"/"` or `"\\"` | `error_code: "directory_target"` |
| 6 | Any entry in `flags` (comparing the flag name before any `=`) is in the conflicting flag set | `error_code: "conflicting_flag"` |
| 7 | None of the above | `{ allowed: true, exit_code: 0, forward_scenario_only: true }` (omit `error_code`) |

The conflicting flag set contains these 23 flags: `--affected`, `--full`, `--dry-run`, `--files`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--request`, `--explain-bindings`, `--local`, `--lf`, `--step`, `--journeys`, `--journey`, `--parts`, `--samples`, `--screen`, `--drawing`, `--look`, `--live`, `--live-local`, and `--target`.

Compatible flags such as `--json`, `--details`, `--verbose`, `--fresh`, `--timeout`, `--batch-timeout`, `--maintenance-timeout`, `--fail-fast`, `--max-calls`, `--max-total-calls`, `--no-open`, `--no-repo-metadata`, `--no-restart-replacement`, and `--remote` on `lint` are accepted alongside `--scenario-only`. Offline `pdd lint` without `--remote` already reads sibling files for full Story coverage, so rule 2 rejects `--scenario-only` before running offline lint.

For example: passing `command: "lint"`, `remote: false`, `scenario_only: true`, and target `tests/echo.json` stops at rule 2 with `allowed: false`, `exit_code: 2`, `forward_scenario_only: false`, and `error_code: "remote_required"`.

## Reconciling split-Story outcomes

### `reconcile_split_story_outcome`

**Preserve strict exit `5` on unflagged split-Story runs, allow exit `0` only for passing `--scenario-only` or full-sibling runs, and restrict pass-cache and verification-record eligibility to live unflagged full-sibling `pdd test` passes.**

Set three fields identically across every outcome:

- `scenario_only`: exact boolean from input.
- `omitted_criteria`: exact copy of the input `omitted_criteria` list in Story order (empty list `[]` when omitted).
- `partial_story`: `true` when `all_siblings_run` is `false` or `omitted_criteria` is non-empty; `false` when `all_siblings_run` is `true` and `omitted_criteria` is empty.

Treat a missing `readback` field as `false`. Evaluate the following rules from top to bottom and stop at the first match:

| # | Condition | `exit_code` | `scenario_passed` | `story_passed` | `populate_pass_cache` | `eligible_for_verification_record` | `guidance` |
|---|---|---|---|---|---|---|---|
| 1 | `scenario_checks_failed` is greater than `0`, or (`command` is `"test"` and (`scenario_checks_total` is `0` or less, or `scenario_checks_passed` is less than `scenario_checks_total`)) | `client_exit_code` if nonzero, else `1` | `false` | `false` | `false` | `false` | `null` |
| 2 | `client_exit_code` is nonzero, except when `client_exit_code` is `5` and `scenario_only` is `false` and `partial_story` is `true` and `client_error_code` is absent, `null`, or `"criteria-not-checked"` | `client_exit_code` | `false` | `false` | `false` | `false` | `null` |
| 3 | `scenario_only` is `false` and `partial_story` is `true` | `5` | `false` | `false` | `false` | `false` | `"Run the full Story or pass --scenario-only to run this file alone."` |
| 4 | `scenario_only` is `true` | `0` | `true` | `false` | `false` | `false` | `null` |
| 5 | `readback` is `true` or `command` is `"lint_remote"` | `0` | `true` | `true` | `false` | `false` | `null` |
| 6 | Otherwise (`command` is `"test"`, `scenario_only` is `false`, `partial_story` is `false`, `readback` is `false`, `client_exit_code` is `0`, and all checks passed) | `0` | `true` | `true` | `true` | `true` | `null` |

Rule 1 ensures an in-scope failure or empty check batch in `pdd test` always fails even when `--scenario-only` is set. Remote lint (`command: "lint_remote"`) runs `0` checks, so `scenario_checks_total: 0` succeeds there when `scenario_checks_failed` is `0`.

Rule 2 keeps any refusal, unresolved outcome, auth failure, or runtime error at its nonzero `client_exit_code` and never claims a pass.

Rule 3 enforces the strict unflagged default on both `pdd test` and `pdd lint --remote`: missing sibling coverage preserves exit `5` instead of silently turning green.

Rule 4 handles both live `--scenario-only` passes and saved `--read` readbacks (`readback: true`) of a `--scenario-only` batch, preserving `omitted_criteria` in Story order and blocking pass caches and verification records even when `omitted_criteria` is empty and `all_siblings_run` is `true`.

Rule 5 keeps full-sibling `--read` readbacks and full-sibling `pdd lint --remote` runs ineligible for pass-cache population and verification records because readbacks replay saved batches and remote lint runs `0` checks.

For example: Maya runs `pdd test tests/echo.json --scenario-only` where `return-red` passes (`1` of `1` checks), `all_siblings_run` is `false`, `omitted_criteria` is `["return-blue"]`, and `client_exit_code` is `0`; rule 4 returns `exit_code: 0`, `scenario_passed: true`, `story_passed: false`, `partial_story: true`, `scenario_only: true`, `omitted_criteria: ["return-blue"]`, `populate_pass_cache: false`, `eligible_for_verification_record: false`, and `guidance: null`.
