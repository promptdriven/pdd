# Scenario-only split Story checks

Validates `--scenario-only` CLI invocations and reconciles split-Story check outcomes for `pdd test` and `pdd lint --remote`.

A single companion file only checks part of a split Story. Without strict flag validation and outcome reconciliation, a passing companion could be mistaken for a complete Story pass, pollute pass caches and verification records, or silently hide omitted sibling criteria on unflagged runs.

**In short**
- Starts when a person passes `--scenario-only` to `pdd test` or `pdd lint --remote`, or when a hosted split-Story check or saved readback finishes.
- Limits: zero filesystem or network I/O; invalid `--scenario-only` invocations exit `2` before network; `--scenario-only`, partial, readback, and remote-lint results never populate pass caches or verification records.
- When it says no: both operations return structured status and exit fields rather than throwing errors; bad invocations return `allowed: false` with exit `2` and one error code, while unflagged split-Story runs preserve exit `5` instead of turning green.

![Inputs, outputs and dependencies of cli/scenario-only-check](../../.pdd/cards/cli/scenario-only-check.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `validate_scenario_only_invocation` | `{ command: "test" \| "lint", remote?: bool, scenario_only: bool, scenario_only_value?: text, targets?: { raw: text, is_directory: bool }[], flags?: text[] }` | `{ allowed: bool, exit_code: int, forward_scenario_only: bool, error_code?: text }` | — | — |
| `reconcile_split_story_outcome` | `{ command: "test" \| "lint_remote", scenario_only: bool, readback?: bool, all_siblings_run: bool, omitted_criteria: text[], scenario_checks_total: int, scenario_checks_passed: int, scenario_checks_failed: int, client_exit_code: int, client_error_code?: text }` | `{ exit_code: int, scenario_passed: bool, story_passed: bool, partial_story: bool, scenario_only: bool, omitted_criteria: text[], populate_pass_cache: bool, eligible_for_verification_record: bool, summary: text, guidance: text or null }` | — | — |

</details>

## Running one companion file cleanly

Maya splits `user_stories/echo.md` across `tests/echo.json` (`return-red`) and `tests/echo.blue.json` (`return-blue`). First she runs `pdd test tests/echo.json` without flags. Because `return-blue` lives in an unselected sibling file, the hosted check stops with exit `5` and asks her to run the full Story or pass `--scenario-only`. Next she runs `pdd test tests/echo.json --scenario-only --fresh`. The validator accepts the explicit target and forwards `--scenario-only`. Her in-scope check passes with exit `0`, showing `partial_story: true`, `story_passed: false`, and `omitted_criteria: ["return-blue"]`, while leaving pass caches and verification records untouched. **A passing companion file never certifies a full Story pass.**

## Validating scenario-only invocations

### `validate_scenario_only_invocation`

**Validate `--scenario-only` as a bare boolean flag for explicit scenario or Story target(s) (never directories) on `pdd test` or `pdd lint --remote` before touching the network.**

```mermaid
flowchart TD
  A["Caller invokes command"] --> B{"Scenario-only flag set?"}
  B -- No --> P["Allow without forwarding"]
  B -- Yes --> C{"Bare flag on hosted test or remote lint?"}
  C -- No --> R["Reject before network"]
  C -- Yes --> D{"Any incompatible flag?"}
  D -- Yes --> R
  D -- No --> E{"Explicit file targets only?"}
  E -- No --> R
  E -- Yes --> F["Allow and forward flag"]
```

The flowchart above is a high-level overview of the full top-to-bottom decision table below. `targets` contains positional operands only; flag values such as `--read BATCH`, `--step ID`, or `--base REF` are excluded from `targets`.

When `scenario_only` is `false` and `scenario_only_value` is absent or `null`, return `{ allowed: true, exit_code: 0, forward_scenario_only: false }` and omit `error_code`.

Otherwise check the following rules from top to bottom and stop at the first match. Every rejection returns `allowed: false`, `exit_code: 2`, `forward_scenario_only: false`, and the matching `error_code` (never throwing an error).

| # | Condition | Answer |
|---|---|---|
| 1 | `scenario_only_value` is present and not `null` (including `""`) | `error_code: "unexpected_value"` |
| 2 | `command` is `"lint"` and `remote` is not `true` | `error_code: "remote_required"` |
| 3 | Any entry in `flags` (comparing the flag name before any `=`) is in the incompatible flag set for `command` | `error_code: "conflicting_flag"` |
| 4 | `targets` is absent or empty | `error_code: "missing_target"` |
| 5 | Any target has `is_directory: true`, or its trimmed `raw` is `""`, `"."`, or `".."`, or its trimmed `raw` ends with `"/"` or `"\\"` | `error_code: "directory_target"` |
| 6 | None of the above | `{ allowed: true, exit_code: 0, forward_scenario_only: true }` (omit `error_code`) |

Non-empty non-directory scenario or Story target(s) are accepted; directory operands (`is_directory: true`, or trimmed `raw` equal to `""`, `.`, `..`, or ending with `/` or `\`) are always rejected with `directory_target` and exit `2`.

Incompatible flag sets (matching the flag name before any `=`, matching the hosted client's `--scenario-only` flag guard plus local CLI-only flags on the `test` and `lint` routes):

- Incompatible on both `test` and `lint --remote`: `--affected`, `--stale`, `--full`, `--dry-run`, `--files`, `--read`, `--retry`, `--reconcile`, `--reconcile-stale`, `--request`, `--explain-bindings`, `--local`, `--lf`, `--step`, `--journeys`, `--journey`, `--parts`, `--samples`, `--screen`, `--drawing`, `--look`, `--live`, `--command-manifest`, `--allow-live-writes`, `--unsafe-no-sandbox`, `--dangerously-skip-permissions`, `--real`, `--sandbox`, `--agent-sandbox`, and `--target`.
- Also incompatible on `test`: `--offline`, `--blind-build`, `--jit`, and `--retry-unresolved`.
- Also incompatible on `lint --remote`: `--ai`, `--diff`, `--base`, `--no-git`, `--fix`, `--fail-on-warning`, and `--max-warnings` (while `lint --graph` is rejected earlier as a removed command pointing to `pdd status --graph`).

`--read` and `--scenario-only` are mutually exclusive on the CLI and fail at rule 3 with exit `2` even when positional `targets` is empty (such as `pdd test --read BATCH --scenario-only`), because `pdd test --read BATCH` reconstructs `scenario_only`, `omitted_criteria`, and saved check counts directly from the saved batch receipt (`readback: true`) rather than taking `--scenario-only` on the `--read` command line.

Any other flag accepted by the `test` or `lint --remote` catalog route that is not in the incompatible set — including `--no-jit`, `--fresh`, `--cache-clear`, `--json`, `--details`, `--verbose`, `--timeout`, `--batch-timeout`, `--maintenance-timeout`, `--fail-fast`, `--max-calls`, `--max-total-calls`, `--no-open`, `--no-repo-metadata`, `--no-restart-replacement`, and `--remote` on `lint` — is allowed and forwarded unchanged. Offline `pdd lint` without `--remote` already reads sibling files for full Story coverage, so rule 2 rejects `--scenario-only` before running offline lint.

For example: passing `command: "lint"`, `remote: false`, `scenario_only: true`, and target `tests/echo.json` stops at rule 2 with `allowed: false`, `exit_code: 2`, `forward_scenario_only: false`, and `error_code: "remote_required"`.

## Reconciling split-Story outcomes

### `reconcile_split_story_outcome`

**Preserve strict exit `5` on unflagged split-Story runs, allow exit `0` only for passing `--scenario-only` or full-sibling runs, and restrict pass-cache and verification-record eligibility to live unflagged full-sibling `pdd test` passes.**

This operation returns structured exit and status fields rather than throwing errors, passing through `client_error_code`-driven refusals and runtime errors as nonzero `exit_code`. When `command: "lint"` and `remote: true` pass validation, `run_runtime_command` reconciles the result with `command: "lint_remote"`.

Set three fields identically across every outcome:

- `scenario_only`: exact boolean from input.
- `omitted_criteria`: exact copy of the input `omitted_criteria` list in Story order (empty list `[]` when omitted).
- `partial_story`: derived as `true` when `all_siblings_run` is `false` or `omitted_criteria` is non-empty, and `false` when `all_siblings_run` is `true` and `omitted_criteria` is empty.

Treat a missing `readback` field as `false`. When `readback` is `true`, the check counts (`scenario_checks_total`, `scenario_checks_passed`, `scenario_checks_failed`), `all_siblings_run`, `omitted_criteria`, and `scenario_only` come directly from the saved batch receipt, so a saved passing `test` batch carries its original non-zero check total under Rule 1 while a saved `lint_remote` batch keeps the `lint_remote` zero-check exemption.

Evaluate the following 5 rules from top to bottom and stop at the first match:

| # | Condition | `exit_code` | `scenario_passed` | `story_passed` | `populate_pass_cache` | `eligible_for_verification_record` | `guidance` |
|---|---|---|---|---|---|---|---|
| 1 | `scenario_checks_failed` is greater than `0`, or (`command` is `"test"` and `client_exit_code` is `0` and `client_error_code` is absent or `null` and (`scenario_checks_total` is `0` or less, or `scenario_checks_passed` is less than `scenario_checks_total`)) | `client_exit_code` if nonzero, else `1` | `false` | `false` | `false` | `false` | `null` |
| 2 | `scenario_only` is `false` and `partial_story` is `true` and `client_exit_code` is `0` or `5` and `client_error_code` is absent, `null`, or `"criteria-not-checked"` | `5` | `true` if `command` is `"lint_remote"` or (`scenario_checks_total` is greater than `0` and `scenario_checks_passed` equals `scenario_checks_total`), else `false` | `false` | `false` | `false` | `"Run the full Story or pass --scenario-only to run this file alone."` |
| 3 | `client_exit_code` is nonzero, or `client_error_code` is present and non-null | `client_exit_code` if nonzero, else `1` | `false` | `false` | `false` | `false` | `null` |
| 4 | `scenario_only` is `true` | `0` | `true` | `false` when `partial_story` is `true`, else `true` | `false` | `false` | `null` |
| 5 | Otherwise (`scenario_only` is `false` and `partial_story` is `false`) | `0` | `true` | `true` | `true` when `command` is `"test"` and `readback` is `false`, else `false` | `true` when `command` is `"test"` and `readback` is `false`, else `false` | `null` |

Set `summary` according to the matched rule and whether `omitted_criteria` is non-empty:

- Rule 1: `"Scenario checks failed."`
- Rule 2 with non-empty `omitted_criteria`: `"Incomplete Story (omitted: <omitted_criteria joined by ', '>); run the full Story or pass --scenario-only."`
- Rule 2 with `all_siblings_run: false` and empty `omitted_criteria`: `"Incomplete Story (unselected sibling scenarios not run); run the full Story or pass --scenario-only."`
- Rule 3: `"Check did not complete."`
- Rule 4 with non-empty `omitted_criteria`: `"Scenario passed (Story partial; omitted: <omitted_criteria joined by ', '>)"`
- Rule 4 with `all_siblings_run: false` and empty `omitted_criteria`: `"Scenario passed (Story partial; unselected sibling scenarios not run)"`
- Rule 4 with `partial_story: false` (`all_siblings_run: true` and empty `omitted_criteria`): `"Story passed (scenario-only mode; cache and verification records skipped)"`
- Rule 5: `"Story passed."`

Rule 1 ensures an in-scope check failure or an empty passing `pdd test` batch always fails (forcing exit `1` when `client_exit_code` is `0`) — taking precedence over Rule 2 even on an unflagged partial run, while letting pre-execution `0`-check refusals and `criteria-not-checked` exits fall through to Rules 2 and 3. Remote lint (`command: "lint_remote"`) runs `0` checks, so `scenario_checks_total: 0` succeeds there when `scenario_checks_failed` is `0`.

Rule 2 enforces the strict unflagged default on both `pdd test` and `pdd lint --remote`: missing sibling coverage preserves exit `5` with omitted criteria and guidance instead of silently turning green, even when `scenario_checks_total` is `0` or when `all_siblings_run` is `false` with an empty `omitted_criteria` list.

Rule 3 keeps any client refusal (such as exit `4`), unresolved outcome, auth failure (`client_error_code: "auth_missing"`), runtime error, or unexpected non-zero error — including a `--scenario-only` run where the client still returned exit `5` (`criteria-not-checked`), indicating the flag was not honored — at its nonzero `client_exit_code` (or exit `1` if a non-null `client_error_code` accompanied `client_exit_code: 0`) and never claims a pass.

Rule 4 handles both live `--scenario-only` passes and saved `--read` readbacks (`readback: true`) of a `--scenario-only` batch, preserving `omitted_criteria` in Story order, handling unselected siblings with an empty omitted list without printing an empty list, setting `story_passed` to `false` when `partial_story` is `true` and `true` when `partial_story` is `false`, and always blocking pass caches and verification records even when `omitted_criteria` is empty and `all_siblings_run` is `true`.

Rule 5 grants pass-cache and verification-record eligibility solely to live unflagged full-sibling `pdd test` passes, while keeping full-sibling `--read` readbacks and full-sibling `pdd lint --remote` runs ineligible because readbacks replay saved batches and remote lint runs `0` checks.

For example: Maya runs `pdd test tests/echo.json --scenario-only` where `return-red` passes (`1` of `1` checks), `all_siblings_run` is `false`, `omitted_criteria` is `["return-blue"]`, and `client_exit_code` is `0`; rule 4 returns `exit_code: 0`, `scenario_passed: true`, `story_passed: false`, `partial_story: true`, `scenario_only: true`, `omitted_criteria: ["return-blue"]`, `populate_pass_cache: false`, `eligible_for_verification_record: false`, `summary: "Scenario passed (Story partial; omitted: return-blue)"`, and `guidance: null`.
