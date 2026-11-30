# Prompt tests PR words

Defines the canonical PDD paste-line label and legacy-compatible reader pattern for PR bodies, workflow gates, saved run summaries, and read-only review. Pure module with no I/O or imports.

## Dependencies

None.

## Domain decisions

- New output writes `PROMPT_TESTS_LABEL` at the start of Story and overall paste lines (`Prompt tests (<story>): …` and `Prompt tests: …`) and never writes `Runtime check`.
- Workflow and review readers use `PROMPT_TESTS_WORDS` so current `Prompt tests` lines and historical `Runtime check` lines in older PR bodies, saved run summaries, and saved `--json` results parse identically.

## Operations

Owned module: `src/prompt-tests-words.mjs`.

- `PROMPT_TESTS_LABEL = 'Prompt tests'`
- `PROMPT_TESTS_WORDS = '(?:Prompt tests|Runtime check)'`

## Caller navigation

Workflow runner and Workflow view import these constants to parse and normalize PR evidence lines; [PDD to Runtime seam](runtime-seam.prompt.md) re-exports them and supplies `PROMPT_TESTS_LABEL` as `promptTestsLabel` to `@promptdriven/runtime-client`.

<details><summary>Runtime interface</summary>

```json
{"kind":"native-only","status":"approved","prose_sha256":"6fc6229e5b6298a4381b4c302415fa2db6dfe84a4e8e65aaf04fa5837bd6ce35","reason":"Exports pure JavaScript string constants for PDD PR evidence labels and regular-expression patterns with no callable Runtime entry."}
```
</details>
