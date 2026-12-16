# Summarize hosted usage and enforce budget circuit-breakers

As a developer running hosted Prompt Interpreter batches across worktrees, I want a local `pdd usage` summary, opt-out repository metadata, and budget circuit-breakers, so that I can diagnose token spend and halt runaway batches early.

## Acceptance criteria

1. **summarize-batches** `pdd usage` rolls up local batch summaries across linked worktrees, reporting pass rate, cache-hit percentage, weighted tokens, estimated micro-dollar cost, and p50/p95 latency.
2. **rank-cost-drivers** `pdd usage` ranks Stories descending by weighted tokens so the highest cost-driver suite appears first.
3. **count-budget-exceeded** `pdd usage` counts rows refused with `budget_exceeded` as their own `budget_exceeded` outcome separate from generic refusals.
4. **normalize-repo-metadata** Hosted requests normalize `git@github.com:acme/shop.git` to `repo_slug` `"acme/shop"` and a stable `proj-` `project_id` with zero local-path leakage.
5. **opt-out-repo-metadata** When repo metadata opt-out is enabled, `resolve_repo_metadata` returns `enabled: false` with `null` `repo_slug` and `null` `project_id`.
6. **trip-budget-breaker** Reaching `--max-tokens` (`50000`), `--max-cost` (`$0.50`), or `--max-consecutive-retries` (`3`) trips the circuit-breaker with outcome `budget_exceeded`.

## Rules to check

- Local filesystem paths and usernames must never appear in `repo_slug` or `project_id`.
- Invalid budget flags or `project_id` values must fail with a refusal code before any network call.
- Default `pdd test` and `pdd run` terminal output must remain uncluttered by token, cost, or PDDC telemetry lines; CLI usage summaries (`pdd usage`, `pdd metrics --runtime`) stay strictly opt-in, while visual cost and usage graphs belong on the website.
