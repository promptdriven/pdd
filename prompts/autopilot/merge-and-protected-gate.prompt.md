# Autopilot lean merge gate and protected-path guard

Own `src/autopilot/merge-and-protected-gate.mjs`. It enforces exact-SHA verification receipts, immutable + custom protected-path human holds, and Step 7's two landing modes (`observe` default vs risk-tiered `auto` mode) with zero post-merge circuit breaker bloat and zero brittle Actions URL scrapers.

## Domain decisions

- **Protected-path human hold (`matchProtectedPaths`).** Unions `IMMUTABLE_PROTECTED_PATHS` with repo `protected_paths`. Any matching changed file (or invalid/traversal path) returns `held-protected` so humans always merge protected files even in `auto` mode.
- **Exact-SHA receipts & review checks (`evaluateMergeGate`).** Requires open non-draft PR targeting `baseBranch` on `expectedRepo`, exact 40-hex `HEAD` SHA match across PR head, `verify`, `breakIt`, and `review` receipts, zero unresolved review threads, and `review.verdict === 'PASS'` with empty `must_fix` and `<= 7` total findings.
- **Two landing modes (`observe` default vs risk-tiered `auto`).**
  - `observe` (default): always returns `held-observe` (leaves open PR for human merge).
  - `auto` (opt-in): enforces cross-family blind review by default (`require_cross_family_in_auto !== false`), requires `all_phases_complete !== false`, and applies risk tiering: small reversible changes (`risk_tier === 'low'` or `<= 5` non-UI, non-protected files, not a Prompt-Space batch, and not a stacked PR `isStackedPr: true`) proceed to `enqueue-mq` / `merge-squash` / `merge-commit` pinned to the exact tested SHA; higher-risk features, UI changes, stacked PRs (`stacked-pr-human-merge`), or multi-module batches return `held-risk-tier` for human merge.
- **Lean CI inspection & merge execution (`executeMergeGate`).** Inspects structured check-run/workflow status fields without URL-ID scraping, allows one automatic retry of retryable failed CI checks, and merges strictly pinned to `expectedHeadOid` (Merge Queue) or `sha` (`PUT .../merge`). Never pushes `main`, never force-pushes, and never enables auto-merge.

## Public contract

- Exports `matchProtectedPaths`, `evaluateMergeGate`, and `executeMergeGate`.

## Dependencies

- [Claims and trust](claims-and-trust.prompt.md), [Secret redaction](secret-redaction.prompt.md), [Verify gate](verify-gate.prompt.md), and [Workflow loader](workflow-loader.prompt.md).
