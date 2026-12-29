# Decide whether lint passes

Decides the exit status from the reported offline lint counts and the warning limit.

Teams can keep warnings visible in everyday runs and fail a build when the count exceeds its limit.

**In short**
- Starts after offline lint counts its reported errors and warnings.
- Allows any number of warnings by default or a nonnegative limit supplied by the caller.
- A failed check returns `ok: false` and `exit_code: 1`.

![Inputs, outputs and dependencies of cli/lint-exit-status](../../.pdd/cards/cli/lint-exit-status.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `lint_exit_status` | `{ errors: int, warnings: int, advisory_warnings?: int, fail_on_warning?: bool, max_warnings?: int }` | `{ ok: bool, exit_code: int }` | — | — |

</details>

## Linting with a warning limit

Maya sees two offline warnings and zero errors. Her usual `pdd lint` exits `0` because she sets no limit. She runs `pdd lint --max-warnings 2` and the result still passes. She sets the limit to `1` in CI and the same result now fails.

## Deciding the result

### `lint_exit_status`

**An exact match to the warning limit passes when there are zero errors.**

Count ordinary `Warning` findings in `warnings`. Non-blocking `Info` findings and advisories (such as rules configured to `info` or missing/stale prompt card summaries, emitted in `infos[]` by offline lint) and migration reminders for numbered Story criteria (`advisory_warnings`) never affect warning counts or the warning limit. With `0` errors, `0` ordinary warnings and `1` `Info` or advisory finding, strict lint exits `0`. Given nonnegative counts of errors and ordinary warnings, return `ok: false` and `exit_code: 1` when there is at least one error or the warning count exceeds the limit. Return `ok: true` and `exit_code: 0` otherwise.

When `fail_on_warning` is true, the limit is `0` even if the caller supplied a higher `max_warnings`. Otherwise use the supplied nonnegative `max_warnings`. When that field is absent, warnings are unlimited. With zero errors and zero warnings, strict lint passes.
