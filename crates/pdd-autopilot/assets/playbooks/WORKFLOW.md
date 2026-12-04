---
mode: observe
allow_same_family_in_observe: true
require_cross_family_in_auto: true
base: main
label: pdd:autopilot
require_label: false
exclude_labels: []
max_concurrent: 2
max_triage_per_tick: 10
max_turns: 25
timeout_minutes: 30
max_cost_usd: 15
max_repair_rounds: 3
buffer_minutes: 0
max_open_prs: null
appears_twice_action: ask_human
prompt_space_handoff: auto-continue
pr_style: 2-pr
max_batch_size: null
closed_history_days: 120
verify_command: ""
merge_strategy: merge-queue
trusted_users: []
protected_paths:
  - ".github/workflows/**"
  - "CODEOWNERS"
  - "WORKFLOW.md"
  - ".pdd/autopilot/**"
  - "pdd.json"
hooks:
  after_create: ""
  before_remove: ""
metrics:
  timezone: ""
  day_start: ""
  window: ""
deeper_context:
  sibling_repos: []
  read_only_docs: []
  read_only_logs: []
  mcp_servers: []
providers:
  default: claude
  reviewer: ""
  codex:
    family: openai
    cmd: ["codex", "exec", "--dangerously-bypass-approvals-and-sandbox", "--json", "-"]
    read_only_cmd: ["codex", "exec", "--sandbox", "read-only", "--ephemeral", "--json", "-"]
    prompt_via: stdin
    account_pool: codex
  claude:
    family: anthropic
    cmd: ["claude", "-p", "--output-format", "stream-json", "--verbose", "--permission-mode", "bypassPermissions"]
    read_only_cmd: ["claude", "-p", "--permission-mode", "plan", "--tools", "Read,Glob,Grep", "--output-format", "json", "--no-session-persistence"]
    prompt_via: stdin
    account_pool: claude
  agy:
    family: google
    cmd: ["agy", "--input-format", "text", "--output-format", "stream-json", "--dangerously-skip-permissions"]
    read_only_cmd: ["agy", "--input-format", "text", "--output-format", "stream-json", "--mode", "plan", "--sandbox"]
    prompt_via: stdin
    account_pool: agy
  gemini:
    family: google
    cmd: ["gemini", "-p", "", "--output-format", "stream-json", "--approval-mode", "yolo"]
    read_only_cmd: ["gemini", "-p", "", "--output-format", "json", "--approval-mode", "plan", "--sandbox"]
    prompt_via: stdin
    account_pool: gemini
---

# PDD Autopilot Workflow

Zero repo config is required to start. Machine limits (`~/.config/pdd/machine.json`) are configured once via `pdd autopilot setup` and never relaxed by repo config. Autopilot reads `WORKFLOW.md` and `.pdd/autopilot/*.md` strictly from trusted `origin/<base>`.

## Stage Map

| Step | Playbook | Purpose |
|---|---|---|
| Step 2A | `TOPIC-SHARDER.md` | Fast cheap topic sharding for large backlogs (`>30` issues) |
| Step 2B | `BACKLOG-PLANNER.md` / `ISSUE-CLASSIFIER.md` | Universal PR-ability triage into 6 buckets (`ready`, `needs_beef`, `group_together`, `duplicate`, `conflict`, `out_of_scope`) + file collision fences |
| Step 3 | `ISSUE-BEEFER.md` | Deep read-only investigation (code, PDD specs, 90–180d closed history), "Appears Twice" root-cause check, 1-comment plain-English bounce-back -> `brief.md` |
| Step 4A | `PROMPT-SPACE.md` | PDD Prompt-Space batch first (specs/prompts only; verified by `pdd lint`, `pdd test`, and Step 6 Blind Reviewer) -> `PR 1` |
| Step 4B | `SOLVE.md` | Code Space once (stacked `PR 2` or `1-pr`), plus automatic `k = 0` & non-PDD fast paths |
| Step 5 | `BREAK-IT.md` | Agnostic live E2E surface testing, Playwright screenshots, repro-twice, deliberate-break + cousin probes -> `verify-proof.md` |
| Step 6 | `REVIEW.md` | Fresh ephemeral blind review (<=7 quoted findings), multi-phase completeness (`all_phases_complete`), risk tier -> `review.json` |
| Step 7 | `LAND.md` | Non-blocking open PR shepherding when trusted humans leave review comments or CI fails |
| Audit | `INVESTIGATE.md` | Forensic analysis of JSONL run ledger and `~/.cache/pdd/runs/` bundles |
