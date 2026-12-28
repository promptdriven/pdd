# Summarize missing or stale prompt cards as one non-blocking Info line locally

As a developer or slice worker authoring prompts locally, I want read-only `pdd lint` to collapse missing and stale prompt card drift into one non-blocking `Info` summary line excluded from `--fail-on-warning`, preserve full per-file details in `--json`, and suppress card drift for scoped slice workers that cannot edit `.pdd/cards/`, so that local drafting stays clean without hiding card drift before CI.

## Acceptance criteria

1. **one-line-info-summary-excluded-from-fail-on-warning** When a repository has `2` prompts with missing or stale `.pdd/cards/*.prompt.svg` cards and zero other defects, local `pdd lint --fail-on-warning` exits `0`, emits `0` warnings, and prints one `Info` summary line `Info: 2 prompt cards are missing/stale. Run pdd lint --fix. CI checks this.` without printing per-file `[prompt-card-missing]` or `[prompt-card-stale]` lines.
2. **preserve-per-file-json-details** Under `--json`, `findings` retains every per-file `prompt-card-missing` and `prompt-card-stale` item with `severity: "info"`, exact `path`, and `line`, while `warnings` is empty, `ok` is `true`, and `exit_code` is `0` even with `max_warnings: 0`.
3. **suppress-for-scoped-slice-workers** When a scoped slice worker runs `pdd lint` targeting a slice prompt (or `--diff`) in a multi-slice repository whose `product/plan.md ## Runs` declares an `Owns` column (freezing `.pdd/`), card drift is suppressed completely with `0` card findings and `0` `Info` lines.

## Rules to check

- `.pdd/cards/` stays strictly single-writer (`pdd draw` / `pdd lint --fix`); ordinary `pdd lint` never writes card files.
- Card `Info` findings must never increment `warnings` or fail `--fail-on-warning` unless explicitly promoted in `pdd.json`.

```pdd-boundary
prompts/cli/repo-hygiene-lint.prompt.md
prompts/cli/lint-exit-status.prompt.md
prompts/cli/slice-plan.prompt.md
```
