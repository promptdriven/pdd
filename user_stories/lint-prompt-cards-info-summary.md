# Auto-fix prompt cards locally with read-only opt-out, CI enforcement, and slice-worker safety

As a developer authoring prompts locally or running CI and parallel slice workers, I want plain local `pdd lint` to automatically fix missing/stale prompt cards and safe deterministic hygiene (`trailing-newline`, unambiguous link case) while `--no-fix`, CI, and scoped slice workers stay strictly read-only (with a 1-line non-blocking `Info` summary under `--no-fix`, blocking errors in CI, and silent suppression for slice workers), so that cards stay fresh locally with zero friction while CI and multi-worker boundaries stay strict.

## Acceptance criteria

1. **auto-fix-cards-by-default-locally** When a local repository has a drawable prompt missing its `.pdd/cards/*.prompt.svg` card, missing a trailing newline, and containing an unambiguous link-case mismatch (and a UI prompt missing `product/design.md`), plain local `pdd lint` automatically syncs the card (`prompt-card-sync`), adds the trailing newline (`trailing-newline`), fixes the unambiguous link case (`link-case-fix`), leaves `ui-design-link` untouched without explicit `--fix`, records `fixes_applied` cleanly in `--json`, and exits `0`.
2. **one-line-info-summary-excluded-from-fail-on-warning** When a repository has `2` prompts with missing or stale `.pdd/cards/*.prompt.svg` cards and zero other defects, read-only local `pdd lint --no-fix --fail-on-warning` performs `0` writes, exits `0`, emits `0` warnings, and prints one `Info` summary line `Info: 2 prompt cards are missing/stale. Run pdd lint --fix. CI checks this.` without printing per-file `[prompt-card-missing]` or `[prompt-card-stale]` lines.
3. **preserve-per-file-json-details** Under `--no-fix --json`, `findings` retains every per-file `prompt-card-missing` and `prompt-card-stale` item with `severity: "info"`, exact `path`, and `line`, while `warnings` is empty, `ok` is `true`, and `exit_code` is `0` even with `max_warnings: 0`.
4. **ci-read-only-and-blocking** In CI (`CI=true` / `GITHUB_ACTIONS=true`), `pdd lint` performs `0` writes and fails (`ok: false`, `exit_code: 1`) with `severity: "error"` findings on missing or stale prompt cards.
5. **suppress-for-scoped-slice-workers** When a scoped slice worker runs `pdd lint` targeting a slice prompt (or with `PDD_SLICE_WORKER=1`) in a multi-slice repository whose `product/plan.md ## Runs` declares an `Owns` column (freezing `.pdd/`), it performs `0` writes and suppresses card drift completely with `0` card findings and `0` `Info` lines.

## Rules to check

- `.pdd/cards/` stays strictly read-only in `--no-fix`, CI, scoped slice workers, and sparse checkouts; plain local `pdd lint` applies only deterministic zero-semantic-risk fixes (`prompt-card-sync`, `trailing-newline`, unambiguous link path/case normalization) and keeps `ui-design-link` behind explicit `--fix`.
- Card `Info` findings under `--no-fix` must never increment `warnings` or fail `--fail-on-warning` unless explicitly promoted in `pdd.json`.

```pdd-boundary
prompts/cli/repo-hygiene-lint.prompt.md
prompts/cli/lint-exit-status.prompt.md
prompts/cli/slice-plan.prompt.md
```
