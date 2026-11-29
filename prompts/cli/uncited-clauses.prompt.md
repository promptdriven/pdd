# Uncited prompt clauses

Own `src/core/uncited-clauses.mjs`. After `pdd test` (or `pdd test --read BATCH`), list the prompt clauses that no step in the batch cited, so the author sees which prompt rules no Story step exercised and where steps are missing (#3738).

## Domain decisions

- **Source.** The clause table is the batch's uploaded `clauses` (`batch.json`), the same table #3665 validates failed-check citations against. A step's citations are the step's `clauses` array in the saved answer (`report.samples[].steps[]` and `report.steps[]`), falling back to its checks' `clauses` when the step has none. Ids not in the table are ignored.
- **Counted rows.** Count only rows sent in this batch (a non-empty `request_ids`; the latest id's saved answer) whose steps carry citations. A reused pass is not sent, so it has no citations here; list it under `not_counted` with its reason, never as if it cited nothing.
- **Scope.** Count the clauses whose path is in a counted row's `binding_plan` closure. When a counted row has no closure, count the whole table.
- **Honest label.** A citation is the interpreter's own account, so every summary line ends with "(per the interpreter)". The list is a hint for writing Story steps, not a gate: it never changes the exit code.
- **Plain wording.** Each line is a short, complete English sentence a reader understands without knowing pdd's internals.
- **Older servers.** When the batch has no clause table, or no counted row carries citations, return `null` so `pdd test` output stays exactly as before.

## Interface

- `uncitedClauses(batch, answerFor)` → `null` or `{ total, cited, uncited: [{id, path, line, text}], not_counted: [{test, reason}] }`. `answerFor(requestId)` returns the saved answer or `null`. Pure: no file access.
- `uncitedClauseLines(result, { details })` → text lines:
  - Some uncited, no `details`: `K of N prompt clauses are not covered by any step (per the interpreter). Run with --details to list them.`
  - Some uncited, `details`: `K of N prompt clauses are not covered by any step (per the interpreter):`, then each clause as `  path:line  text`.
  - None uncited: `All N prompt clauses are covered by at least one step (per the interpreter).`
  - When rows were not counted, a last line: `Not counted: TEST (REASON), …. Run with --fresh to count them.` (`it` for one test).

## Output (in `runCheck`, `src/runtime-seam.mjs`)

- Text: after the runtime's own output, for the batch named on stderr (`pdd test --read BATCH`) or by `--read BATCH`.
- JSON: the summary gains `uncited_clauses` and `clause_citations: { total, cited, not_counted }`. Without a result, the JSON is written unchanged.
