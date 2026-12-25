---
mode: observe
code_space: auto
product_plan_max_tokens: 6000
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
max_repair_rounds: 2     # owner repairs between reviews: at most 3 review rounds
verify_command: ""
merge_strategy: merge-queue
trusted_users: []
stage_approvers: []
env: {}
protected_paths:
  - WORKFLOW.md
  - REVIEW.md
  - .pdd/autopilot/**
  - .github/**
  - pdd.json
  - package.json
  - package-lock.json
  - Cargo.toml
  - Cargo.lock
  - rust-toolchain.toml
  - python/pyproject.toml
  - scripts/publish-release.mjs
  - scripts/sync-pypi-version.mjs
  - skills/autopilot/**
  - crates/pdd-runtime/src/client/auth.rs
hooks:
  after_create: ""
  before_remove: ""
metrics:
  timezone: America/Los_Angeles
  day_start: "09:00"
  days: 4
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

# Autopilot workflow for promptdriven/pdd

Autopilot reads this file only from `origin/main`. Invoke `/autopilot` (`$autopilot` in Codex) in your coding agent; playbooks live in `skills/autopilot/`.

## Mode

- `mode: observe` — Autopilot opens verified, reviewed pull requests. A maintainer merges every one.
- `code_space: auto` lets settled behavior move into Code Space after Prompt Space and any approval required by `AGENTS.md`. A feature with a product, UX, or breaking contract decision opens a proved Stage 1 PR and resumes on the same PR after the repository owner approves the checked revision.
- Changes to protected paths always require a person for merge or deployment.
- Add literal non-secret worker environment values under `env:` as needed. Reclaim retired worktrees before checking available disk and starting each worker.

## How to verify a change here

- Product rules: `PRD.md` (primary product authority, within `4,000` warn / `5,000` hard tokens), `AGENTS.md`, `CONTRIBUTING.md`, and `product/plan.md` (module map & runs, within `product_plan_max_tokens`). New features align with `PRD.md` and `product/plan.md` -> Prompt Space -> Code Space.
- Find the owning prompt in this order:
  1. `pdd owner <path>`.
  2. A `// Prompt:` header at the top of the file.
  3. `rg -l "<file name>|<module name>|<command name>" prompts/`. Every owning prompt lives under `prompts/cli/` (or another `prompts/` folder) and describes its command or subsystem.

  `no owner` from `pdd owner` alone never makes a file unowned.
- Focused checks on the laptop: `cargo test --locked -p <crate>` and `npm run test:tooling`.
- Full suite: `npm test`. It is offline and needs no account or model call.
- Docs: `cargo test -p pdd-cli --test docs`.
- Live surface: reproduce BEFORE -> prove AFTER on the real built `pdd` binary.
- Safety gates: `pdd autopilot check-policy`, `pdd autopilot verify-receipt --receipt <path>`, and `pdd autopilot ship-check --receipt <path>`.

## Review

The blind review contract is `REVIEW.md` at the base commit. Its output extends the default shape in the `review-and-retro` playbook. The review swarm runs at most `max_repair_rounds + 1` rounds (3 here). Primary product truth lives in `PRD.md` (outranking noisy issue prose), repository triage rules live in `.pdd/autopilot/triage.md`, and module plans live in `product/plan.md`.

## Public hygiene

This is a public repository. Pull requests, comments, and logs name no private repository, internal host, account, token, or personal address.
