---
mode: observe            # observe: human merges via [SHIP] inbox card. auto: ships only when all 3 gates + CI pass.
code_space: on_demand    # on_demand (default: pause in Prompt Space on features/prompt edits) | auto | always
allow_same_family_in_observe: false
base: main
label: pdd:autopilot
require_label: false
exclude_labels: []
max_concurrent: auto     # auto: continuous rolling flow bounded by host headroom (no artificial batch cap); or explicit 1-16
max_triage_per_tick: 10
max_turns: 40
timeout_minutes: 30
max_cost_usd: 15
max_repair_rounds: 2     # owner repairs between reviews: 2 means at most 3 review rounds
verify_command: ""
merge_strategy: squash   # use merge-queue only when enabled on the repository
trusted_users: []
protected_paths:         # always held for a person, even in auto mode (enforced by pdd autopilot check-policy)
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

1. Load Product Brain from `origin/<base>`: `product/plan.md` (or `ARCHITECTURE.md` / `README.md`), `.pdd/autopilot/triage.md`, and `.pdd/autopilot/decisions.md`.
2. Triage open issues read-only, flag semantic `[SMELL]` root-cause bursts without blocking healthy lanes, and launch ready units continuously in isolated worktrees.
3. Each Owner challenges the UX/API against `decisions.md`, reproduces the bug live BEFORE coding, proves the fix AFTER on the real surface, and writes a `pdd.autopilot.receipt.v1` JSON receipt.
4. A separate cross-family blind Reviewer audits `<head_sha>` against `REVIEW.md` and `pdd autopilot verify-receipt` + `pdd autopilot ship-check` enforce merge readiness.
5. `observe`: `ship-check` refuses auto-merge and posts a `[SHIP]` Founder Inbox card. `auto`: Lead merges pinned to `<head_sha>` only when BOTH trusted `origin/<base>:WORKFLOW.md` and the personal profile set `mode: auto`, the issue is not operator-marked, and `ship-check --ci-green` exits `0` (exit `0` is necessary, not sufficient alone).

## Starter `.pdd/autopilot/decisions.md` format

Commit `.pdd/autopilot/decisions.md` on `<base>` to give Autopilot your repository's product taste:

```markdown
# Product decisions for <repo>

## Surface budget and product taste
1. Prefer extending existing commands/flags over adding new top-level verbs.
2. Delete dead code instead of keeping unused compatibility shims.

## Verification and safety bar
3. Prove every PR on the real compiled binary or live surface (BEFORE -> AFTER).
4. Never touch live deploys, releases, IAM, or billing config without explicit human approval.
```

## Repository notes

- Test command: `<your full test command>`
- Live surface to exercise: `<CLI, server, or UI screen>`
- Who answers `[DESIGN]` / `[ESCALATE]` cards: `<team or role>`
