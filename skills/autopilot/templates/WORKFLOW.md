---
mode: observe            # observe: a person merges. auto: Autopilot lands after a clean cross-family review swarm.
code_space: on_demand    # on_demand (default: pause in Prompt Space for human approval on feature/prompt changes) | auto | always
allow_same_family_in_observe: false
base: main
label: pdd:autopilot
require_label: false
exclude_labels: []
max_concurrent: auto     # auto (up to 16, bounded by disjoint lanes & host headroom) or 1-16
max_triage_per_tick: 10
max_turns: 40
timeout_minutes: 30
max_cost_usd: 15
max_repair_rounds: 2     # owner repairs between reviews: 2 means at most 3 review rounds
verify_command: ""
merge_strategy: squash   # use merge-queue only when enabled on the repository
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

Trusted only from `origin/<base>` — never read from a PR or working tree. Changes to this file require a human merge.

## How work flows here

1. Triage open issues read-only using `.pdd/autopilot/triage.md`.
2. Pick `ready` issues into units with disjoint file fences.
3. One owner per unit builds in `../wt-<repo>-issue-<N>` on `pdd/issue-<N>-<slug>` and opens one PR.
4. The Lead runs the base-pinned review swarm at the exact `<head_sha>` against `REVIEW.md`.
5. `observe`: PR waits merge-ready for a person. `auto`: Lead merges pinned to the reviewed `<head_sha>`.

## Repository notes

- Test command: `<your full test command>`
- Live surface to exercise: `<CLI, server, or UI screen>`
- Who answers `needs-person` questions: `<team or role>`
