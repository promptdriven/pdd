---
mode: observe
allow_same_family_in_observe: false
base: main
label: pdd:autopilot
require_label: false
exclude_labels: []
max_concurrent: 2
max_triage_per_tick: 10
max_turns: 40
timeout_minutes: 30
max_cost_usd: 15
max_repair_rounds: 2
verify_command: ""
merge_strategy: merge-queue
trusted_users: []
protected_paths:
  - .github/workflows/**
  - .github/actions/**
  - CODEOWNERS
  - .github/CODEOWNERS
  - docs/CODEOWNERS
  - WORKFLOW.md
  - .pdd/autopilot/**
  - pdd.json
  - package.json
  - pyproject.toml
  - Cargo.toml
  - go.mod
  - Gemfile
  - pom.xml
  - build.gradle
  - build.gradle.kts
  - Makefile
hooks:
  after_create: ""
  before_remove: ""
providers:
  default: agy
  reviewer: ""
  codex:
    family: openai
    cmd: ["codex", "exec", "--json", "--dangerously-bypass-approvals-and-sandbox", "-"]
    read_only_cmd: ["codex", "exec", "--sandbox", "read-only", "--ephemeral", "--color", "never", "-"]
    prompt_via: stdin
    account_pool: codex
  claude:
    family: anthropic
    cmd: ["claude", "-p", "--output-format", "stream-json", "--verbose", "--permission-mode", "bypassPermissions"]
    read_only_cmd: ["claude", "-p", "--safe-mode", "--permission-mode", "plan", "--tools", "Read,Glob,Grep", "--output-format", "json", "--no-session-persistence"]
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

This file controls how Autopilot runs on this repository. Edit the YAML settings above or override any playbook in `.pdd/autopilot/<NAME>.md`. Autopilot always loads `WORKFLOW.md` and `.pdd/autopilot/*.md` strictly from trusted `origin/<base>`, never from an unmerged pull request or dirty working tree.

## Stage Map

| State | Playbook | Purpose |
|---|---|---|
| Backlog batch | `BACKLOG-PLANNER.md` | Cluster open issues, spot repeat-pattern classes & file overlap, set `blocked-by` and `bundle-with` |
| New issue | `ISSUE-CLASSIFIER.md` | Fast read-only triage (`class`: `ready`, `needs-beef`, `needs-person`, `out-of-scope`, `duplicate`, `already-fixed`, `cross-repo`; `mode`: `bug`, `feature`, `small-change`) |
| Thin issue | `ISSUE-BEEFER.md` | Read-only codebase & git-history inspection to write general root-cause specs and acceptance criteria |
| Ready issue | `SOLVE.md` | Rule-of-Two general fix (2 candidates, Fix Hierarchy), update owning prompt/Story when repo uses PDD, add cousin regression tests |
| Built PR | Kernel `verify-gate` | External verification gate: repo tests, structural checks, and `pdd prove` (when configured) outside the builder |
| Verified PR | `BREAK-IT.md` | Clean-context adversarial break-test + Generalization Probe on the exact committed `HEAD` SHA |
| Tested PR | `REVIEW.md` | Blind cross-family read-only review rejecting band-aids, workaround comments, test weakening, and contract drift |
| Open PR | `LAND.md` | Rebase conflicts, reply to trusted review threads, fix real CI failures |
| Incident | `INVESTIGATE.md` | Read JSONL logs after a circuit-breaker trip or stuck run and propose a guard |

## Safety Rules

- Default merge mode is `observe`: build, verify, break-test, and review, then leave the PR ready for a human to merge.
- In `auto` mode, `merge_strategy: merge-queue` enqueues into GitHub Merge Queue with `expectedHeadOid` when enabled, falling back to repo-allowed `squash` or `merge` pinned with `--match-head-commit <sha>` when Merge Queue is off, and only when deterministic checks, `BREAK-IT.md`, and `REVIEW.md` all pass on the exact `HEAD` SHA.
- Cross-family reviewer lock: in `auto` mode, `REVIEW.md` requires a provider with a different `family` than the builder. `allow_same_family_in_observe` defaults to `false`; setting `true` allows a separate clean-context read-only session of the same provider in `observe` mode only, never in `auto` mode.
- Edits touching any path in `protected_paths` (always unioned with immutable policy paths) hold for human merge, even in `auto` mode.
- Never start an issue that has an open `blocked-by` parent in GitHub.
- Trust boundary: read playbooks strictly from `origin/<base>`, strip untrusted external or fork comments before prompt assembly, and redact all outbound GitHub comments, PR bodies, workpads, alerts, and JSONL logs.
- `agy` read-only flag safety: never combine `--disable-slash-commands` with `--mode plan`.

## Custom Providers

Any CLI agent plugs in declaratively under `providers:` without modifying kernel code. For tools that read prompts from disk instead of stdin, set `prompt_via: file` and include `{prompt_file}` in both `cmd` and `read_only_cmd`:

```yaml
providers:
  my-agent:
    family: custom-acme
    cmd: ["my-agent", "--non-interactive", "--prompt-file", "{prompt_file}"]
    read_only_cmd: ["my-agent", "--read-only", "--prompt-file", "{prompt_file}"]
    prompt_via: file
    model: ""
    account_pool: none
```

## Persistent Workpad Comment

Keep one comment per issue starting with `## PDD Autopilot Workpad` and update it in place:

```markdown
## PDD Autopilot Workpad

- **Stage:** `<stage>`
- **Mode:** `<observe|auto>`
- **Bundle:** `<parent #N + children #M or none>`
- **Blocked-By:** `<#N, ... or none>`
- **Protected-Hold:** `<matched paths or none>`
- **PR:** `<url or none>`
- **HEAD:** `<short-sha or none>`
- **Checks:** `<summary>`
- **Next:** `<next step or human action>`
```
