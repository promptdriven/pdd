---
mode: observe            # observe | auto (auto requires BOTH base WORKFLOW.md and personal profile mode: auto)
code_space: on_demand    # on_demand | auto (auto advances ready units after Prompt Space passes under AGENTS.md standing request)
draft_pr_only: false     # true forces Draft PRs only and blocks auto-merge
product_plan_max_tokens: 6000
max_concurrent: auto     # auto or explicit integer 1-16 (enforced in Rust)
max_turns: 40
timeout_minutes: 60
max_cost_usd: 15
max_repair_rounds: 2     # owner repairs between reviews (0-5)
trusted_users: []
stage_approvers: []      # human GitHub logins allowed to reply A/B/C on [DECIDE] cards
env: {}                  # optional literal, non-secret NAME: value map for worker commands
protected_paths:         # always held for a person, even in auto mode (enforced by pdd autopilot check-policy)
  - WORKFLOW.md
  - REVIEW.md
  - PRD.md
  - .pdd/autopilot/**
  - .github/workflows/**
metrics:
  timezone: UTC
  day_start: "00:00"
  days: 7
---

# Autopilot workflow

Trusted only from `origin/<base>` — never read from a PR or working tree. Changes to this file or `PRD.md` require a human merge.

## How work flows here

1. Run `pdd autopilot watch --once` (attended) or `pdd autopilot watch --install` (24/7 OS supervisor). Read `PRD.md` (warn `> 4,000` / refuse `> 5,000` tokens), `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` strictly from `origin/<base>`.
2. Recompute open issues and PRs every tick with full GitHub pagination and ETag `304` caching (`0` AI calls when idle). Finish open PRs before picking new issues; build bugs before enhancements.
3. Validate every `pdd.autopilot.triage.v2` decision against exact verbatim `PRD.md` quotes. Adapt aligned goals with bloated surfaces silently (`adapted: true`); emit a 3-option `[DECIDE]` `A/B/C` card only on a true PRD conflict.
4. Enforce Prompt Space first (Receipt v2 `prompt_space`) and Serhan's mandatory Full-Flow Live Coverage & Missed-Places Audit (`missed_places: 0`, `full_flow_live: true`, 4-part PR body).
5. Cross-family blind review verifies `0` P0, `0` P1, `zero_missed_places: true`, and `live_flows_verified: true`. `ship-check` blocks any protected path, `undeclared_surface`, or `draft_pr_only` auto-merge.
