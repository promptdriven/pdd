# Target one companion scenario

As a developer running `pdd test` in the terminal, I want to target one scenario in a split Story and see whether its companions cover the remaining criteria, so that I can run a smaller check without missing an uncovered criterion.

## Acceptance criteria

1. `pdd test tests/split.a.json` and `pdd test --target code tests/split.a.json` on a Story split across sibling scenarios `tests/split.a.json` and `tests/split.b.json` execute only `tests/split.a.json` against its owning Story and prompt closure, exit with code 0 when its checks pass, and still fail closed when any Story criterion is uncovered across all sibling scenarios.

## What must not change

- `pdd test --files tests/split.a.json` previews the selection without running the scenario.
- `pdd test --affected --files` (and with `--json`) previews the affected Stories and scenario files, exits with code 0, and makes 0 AI calls.
- `pdd test --retry-unresolved 20261125-100000-ab12` re-runs no scenario: it prints a usage error to stderr naming `pdd test --reconcile`, `pdd test --retry`, and `pdd test --lf`, exits with code 2, and makes 0 AI calls, while that saved batch still keeps its passed scenarios apart from the `partial`, `unknown`, `not_run`, and `failed` ones.
- Invalid option combinations (`pdd test --retry-unresolved not-a-batch`, `pdd test --lf --fresh`, or `pdd test --lf --cache-clear`) print a usage error to stderr, exit with code 2, and perform 0 AI or reconciliation calls.
- Existing `pdd test --retry BATCH` semantics (retrying only confirmed unstarted checks with unchanged source) remain intact.
- Existing `pdd test --reconcile` and `pdd test --reconcile-stale` commands remain intact.
- Full-Story runs (`pdd test STORY`, `pdd test`) keep complete Story criterion requirements and never mark an incomplete Story as passed.

## Rules to check

- Single-scenario targeting never executes unselected sibling scenarios and never writes a full-Story pass entry into the complete-pass cache.
- `pdd test --retry-unresolved` never starts a check batch. Forbidden: re-running any Story, including ones that already passed, or making an AI call.
- A saved batch never counts a `partial`, `unknown`, `not_run`, or `failed` scenario as passed.

```pdd-boundary
prompts/cli/test-ergonomics.prompt.md
```
