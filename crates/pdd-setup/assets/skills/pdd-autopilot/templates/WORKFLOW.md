---
mode: observe            # observe: a person merges. auto: Autopilot lands after a clean review swarm.
# code_space: auto       # auto (default) | on_demand | always. Only the pdd-autopilot skill reads it: uncomment it only where the headless pdd autopilot command does not run, because that loader rejects the key.
allow_same_family_in_observe: false
base: main
label: pdd:autopilot
require_label: false
exclude_labels: []
# include_assigned: false  # skill only: false (default) skips issues already assigned to a person
max_concurrent: 2        # ceiling on parallel workers: a number, or auto in skill-only runs (the headless loader reads 1-16)
max_triage_per_tick: 10
max_turns: 40
timeout_minutes: 30
max_cost_usd: 15
max_repair_rounds: 2     # owner repairs between reviews: 2 means at most 3 review rounds
verify_command: ""
# live_proof_cmd: ""     # skill only: the command that proves a change live, run on the BEFORE and AFTER trees. Empty means detect the surface from the diff.
# live_proof_repos: []   # skill only: public OWNER/REPO sample repositories that a live proof, such as a skill trial, runs in
merge_strategy: squash   # merge-queue only when the repository has a merge queue enabled
trusted_users: []
protected_paths:         # always held for a person, even in auto mode
  - WORKFLOW.md
  - REVIEW.md
  - .pdd/autopilot/**
  - .github/workflows/**
hooks:
  after_create: ""
  before_remove: ""
metrics:
  timezone: UTC
  day_start: "00:00"
  days: 7
# routing:
#   cross_repo:
#     hosted-service: OWNER/OTHER-REPO   # issue label -> repository that owns that code
#   notify:
#     env: PDD_AUTOPILOT_WEBHOOK      # name of the variable that holds the webhook, never the URL
# providers: read only by the headless `pdd autopilot` command. Skill runs use ~/.config/pdd-autopilot/profile.md.
providers:
  default: agy
  reviewer: ""
  codex:
    family: openai
    cmd: ["codex", "exec", "--json", "--dangerously-bypass-approvals-and-sandbox", "-"]
    read_only_cmd: ["codex", "exec", "--sandbox", "read-only", "--ephemeral", "--color", "never", "-"]
    prompt_via: stdin
  claude:
    family: anthropic
    cmd: ["claude", "-p", "--output-format", "stream-json", "--verbose", "--permission-mode", "bypassPermissions"]
    read_only_cmd: ["claude", "-p", "--safe-mode", "--permission-mode", "plan", "--tools", "Read,Glob,Grep", "--output-format", "json", "--no-session-persistence"]
    prompt_via: stdin
  agy:
    family: google
    cmd: ["agy", "--input-format", "text", "--output-format", "stream-json", "--dangerously-skip-permissions"]
    read_only_cmd: ["agy", "--input-format", "text", "--output-format", "stream-json", "--mode", "plan", "--sandbox"]
    prompt_via: stdin
  gemini:
    family: google
    cmd: ["gemini", "-p", "", "--output-format", "stream-json", "--approval-mode", "yolo"]
    read_only_cmd: ["gemini", "-p", "", "--output-format", "json", "--approval-mode", "plan", "--sandbox"]
    prompt_via: stdin
---

# Autopilot workflow

This file is trusted only from `origin/<base>`. Autopilot never reads it from a pull request or a working tree. Changes to it need a person's merge.

## How work flows here

1. Triage each new issue read-only. Repository rules live in `.pdd/autopilot/triage.md`.
2. Pick `ready` issues into units with disjoint file fences.
3. One owner per unit builds in its own worktree on branch `pdd/issue-<N>-<slug>` and opens one PR.
4. The Lead runs the review swarm at the exact head commit with the contract in `REVIEW.md`.
5. `observe`: the PR waits merge-ready. `auto`: the Lead lands it pinned to the reviewed head.

## Repository notes

- Test command: `<your full test command>`
- Live surface to exercise: `<CLI, server, or page>`
- Who answers `needs-person` questions: `<team or role, not a personal address>`
