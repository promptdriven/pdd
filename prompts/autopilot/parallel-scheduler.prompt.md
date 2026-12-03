# Autopilot parallel scheduler, machine headroom, and intake filtering

Own `src/autopilot/parallel-scheduler.mjs`. It resolves machine resource limits from `~/.config/pdd/machine.json` (never relaxed by repo config), evaluates live OS RAM/disk/CPU/daily-budget headroom, prunes stale worktrees, checks file collision fences cleanly (zero hardcoded language-directory stem regexes), and selects eligible issues with configurable waiting buffer (`buffer_minutes`, default `0`) and optional open-PR cap (`max_open_prs`, default unlimited).

## Domain decisions

- **Machine-first resource precedence (`resolveResourceLimits`, `resolveLimitsForRepo`).** Loads `~/.config/pdd/machine.json` (`laptop` = `fast_local` vs `server` = `full_local`; `vm` accepted as legacy alias for `server`). Repo `WORKFLOW.md` / `pdd.json` may narrow concurrency or thresholds, never exceed machine safety caps. CLI flags apply for the current invocation.
- **Live OS headroom & daily USD budget guard (`evaluateMachineHeadroom`).** Checks live free RAM, free disk (auto-pruning stale worktrees when disk is below floor), CPU load, OS memory pressure, quota backoff, and daily USD spend (`dailySpendUsd >= dailyBudgetUsd` halts new spawns cleanly).
- **Zero regex walls (`extractOpenPrIssues`, `hasFileConflict`).** Determines issues linked to open PRs from structured GitHub GraphQL `closingIssuesReferences` (and explicit `closing_issues` arrays) without brittle PR-body prose regexes. `hasFileConflict` compares normalized repo-relative paths directly (respecting AI-provided file collision fences) without guessing `src/`/`lib/`/`app/` stem regexes; unknown scope while another worker is active still fails closed to prevent collisions.
- **Step 2 waiting window & open-PR cap (`selectTickCandidates`, `executeTickBatch`).** Filters out `pdd:working`, already-linked open PR issues, excluded labels, unchanged `out_of_scope` skips, and issues newer than `buffer_minutes` (default `0`, immediate triage). Honors optional `max_open_prs` (default `null` = unlimited). Never halts new work simply because open Autopilot PRs exist. When `executeTickBatch` triages `>= 2` eligible issues and `readyItems` is empty, it still checks `shepherdOpenPr()` and returns `triaged-batch` without falling through to double-process issues.

## Public contract

- Exports `RESOURCE_PROFILES`, `defaultWorktreeRoot`, `extractExplicitCliResources`, `resolveResourceLimits`, `resolveLimitsForRepo`, `pruneStaleWorktrees`, `evaluateMachineHeadroom`, `makeHeadroomEvaluator`, `computeStatusCapacity`, `readActiveWorkers`, `registerActiveWorker`, `unregisterActiveWorker`, `extractTouchedFiles`, `hasFileConflict`, `runParallelPool`, `extractOpenPrIssues`, `selectTickCandidates`, and `executeTickBatch`.

## Dependencies

- [Machine config](machine-config.prompt.md) and [Secret redaction](secret-redaction.prompt.md).
