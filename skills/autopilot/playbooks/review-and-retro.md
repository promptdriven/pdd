# Blind review, missed-places verification, retro, and metrics

## 1. Cross-family Blind Read-Only Review

Spawn a fresh strictly read-only reviewer from a **different model family** than the builder (for example an Anthropic model reviewing an OpenAI/Google build, or an OpenAI/Google model reviewing an Anthropic build). Hand it only `origin/<base>:REVIEW.md`, `origin/<base>:PRD.md`, the issue text, `git diff origin/<base>...<head_sha>`, and verification outputs — zero builder chat history.

The reviewer MUST independently check:
1. All `P0` / `P1` rules in `origin/<base>:REVIEW.md` and `undeclared_surface` against the decision's `surface_delta`.
2. **Full-Flow Live Coverage & Missed-Places Audit:** grep the repository for every sibling caller, entry point, CLI/API/UI surface, config parser, error path, and restart/migration path affected by the change. Confirm `zero_missed_places: true` and `live_flows_verified: true` (real end-to-end user flow exercised, not mocked-only intermediate tests).
3. **Iteration rule:** If ANY affected surface or required live flow is uncovered (`zero_missed_places: false` or `live_flows_verified: false` or any `P0`/`P1`), return `REQUEST_CHANGES`. The worker MUST fix every gap, re-run live proof, and re-submit for blind review until `SHIP` with `0` P0, `0` P1, `0` missed places, and `100%` live flow coverage (up to `max_repair_rounds`, then park cleanly).

## 2. Stale issues, retro, and daily miss-triage

- **Stale issues:** When a PR merges, `pdd autopilot watch` re-decides referenced issues. In `observe`, post evidence and suggest closing; never close automatically in `observe` or `--draft-only`.
- **Daily miss-triage:** Audit skipped/escalated issues against live `origin/<base>:PRD.md` and `.pdd/autopilot/triage.md`, reporting false negatives, stale blockers, and real human forks.
- **Metrics & cleanup:** Run `pdd metrics --window 7d` for throughput and revert rates. Reclaim retired clean pushed worktrees after every push via `pdd autopilot preflight`.
