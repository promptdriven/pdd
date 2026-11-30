# Uncited prompt clauses

Own `src/core/uncited-clauses.mjs`. After `pdd test` (including `pdd test --read`, `pdd test --read BATCH`, and `pdd test --retry BATCH`), list the prompt clauses that no step in the batch cited, so the author sees which prompt rules no Story step exercised and where steps are missing (#3738).

## Domain decisions

- **Source.** The clause table is the batch's uploaded `clauses` (`batch.json`), the same table `#3665` validates failed-check citations against. Never parse prompt Markdown with regexes; compute uncited clauses strictly by set subtraction of cited clause IDs against the batch's clause table. Collect executed steps from `report.samples[].steps[]`, falling back to `report.steps[]` only when `report.samples` carries no steps. A step's citations are its `clauses` array when present; otherwise, if the step has checks and every check carries a `clauses` array, the concatenation of those check arrays; otherwise `null`. Ignore IDs not in the table.
- **Counted rows.** Count only rows sent in this batch (non-empty `request_ids`; the latest ID's saved answer) where at least one executed step exists and every executed step carries citations. A reused pass is not sent (`not sent in this batch`); a missing or unreadable saved answer is `answer unavailable`; a sent row where no step carries citations is `no step citations`; a sent row where only some executed steps carry citations is `incomplete step citations`. List uncounted rows under `not_counted` with their reason, never as if they cited nothing.
- **Older and fail-only servers.** When the batch has no clause table, when no row is counted, or when no passing (non-failed) executed step across the counted rows carries citations (for example a legacy `#3665` server that cites only failed steps, or none), return `null` so `pdd test` output stays unchanged and omits `uncited_clauses` and `clause_citations`. A step is passing when it has no `error`, its `verdict` (when present) is `'passed'`, all of its `checks` (when present) have `passed === true`, and (when it has neither `verdict` nor `checks`) the answer state is not `'failed'`, `'refused'`, or `'unknown'`.
- **Scope.** Count the clauses whose `path` is in a counted row's `binding_plan` closure. When a counted row has no closure, count the whole table. When the scoped clause list is empty (for example a zero-clause prompt inside a multi-prompt batch), return `null`.
- **Honest label.** A citation is the interpreter's own account, so every summary line ends with `(per the interpreter)`. The list is a hint for writing Story steps, not a gate: it never changes the exit code.
- **Plain wording.** Each line is a short, complete English sentence a reader understands without knowing pdd's internals.

## Interface

- `uncitedClauses(batch, answerFor)` → `null` or `{ total, cited, uncited: [{ id, path, line, text }], not_counted: [{ test, reason }] }`. `answerFor(requestId)` returns the saved answer or `null`. Pure: no file access.
- `uncitedClauseLines(result, { details })` → text lines:
  - Some uncited, no `details`: `K of N prompt clauses are not covered by any step (per the interpreter). Run with --details to list them.`
  - Some uncited, `details`: `K of N prompt clauses are not covered by any step (per the interpreter):`, then each clause as `  path:line  text`.
  - None uncited: `All N prompt clauses are covered by at least one step (per the interpreter).`
  - When rows were not counted, a last line: `Not counted: TEST (REASON), ….` Append ` Run with --fresh to count them.` (`it` for one test) only when at least one `not_counted` row has reason `'not sent in this batch'`.

## Output (in `runCheck`, `src/runtime-seam.mjs`)

- Text: after the runtime's own output, only when `runtimeRunCheck` did not fail on usage/auth/ownership errors (`code !== 2 && code !== 5`), rendered an actual batch summary line (`<promptTestsLabel>:` or `<promptTestsLabel> (`, not empty or coverage-only error output), and saved no top-level error `message` in `summary.json`, for the batch named on stderr (`pdd test --read BATCH`), explicit `--read BATCH`, bare `--read` (resolved via the repository's saved `last_batch`), or `--retry BATCH` (never falling back to `last_batch` on single-UUID `--read UUID` or non-batch modes). Always verify `batch.root` matches the current repository root (`realishPath`) and the saved batch has Check intent before reading clauses.
- JSON: the summary gains `uncited_clauses` and `clause_citations: { total, cited, not_counted }` only when `code !== 2 && code !== 5`, the payload carries rendered `rows` (`rows.length > 0`) with no top-level error `message`, and the saved batch belongs to the current repository root with Check intent. Without a result, the JSON is written unchanged.

## Dependencies

None.
