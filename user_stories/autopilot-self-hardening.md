# Self-hardening Autopilot promotion and 2-day shadow graduation

As a repository maintainer running Autopilot, I want repeated flaky runbook steps promoted into Prompt-Space-first deterministic checks that soak for 48 hours under `mode: observe` before graduating to `mode: auto`, so that routine release and validation steps stop being forgotten without weakening safety guardrails.

## Acceptance criteria

1. **promote-repeated-deterministic-steps** When `post-release-updates` is logged as missed across 2 distinct cycles (`cyc-1` and `cyc-2`), `verify-vm-config` is missed once, and `triage-novel-bug` has `deterministic: false`, `classify_retro_candidates` promotes only `post-release-updates` to `autopilot-2` (`requires_prompt_space_first: true`, `pr_mode: "draft"`), keeps `verify-vm-config` in `watching`, and keeps `triage-novel-bug` in `kept_in_coordinator`.
2. **reject-bad-retro-inputs** `classify_retro_candidates` fails with `invalid_threshold` when `min_occurrences` is `0` and with `invalid_retro_entry` when an entry has a blank `step_id`.
3. **allow-clean-prompt-space-proposal** `plan_promotion_proposal` accepts a Prompt-Space-first proposal (`prompts/release-updates.prompt.md`, `user_stories/release-updates.md`, `tests/release-updates.json`) starting in `mode: observe` with `ok: true`, `stage: "autopilot-2"`, `draft_pr: true`, and `shadow_hours_required: 48`.
4. **block-unsafe-promotion-proposals** `plan_promotion_proposal` refuses skipping Prompt Space (`prompt_space_required`), starting directly in `mode: auto` (`observe_mode_required`), and modifying `WORKFLOW.md` or `.github/workflows/ci.yml` (`protected_path_blocked`).
5. **enforce-48h-shadow-bar** `evaluate_shadow_graduation` blocks graduation at `47` elapsed shadow hours (`shadow_window_incomplete`), blocks when `regressions` is `1` or `protected_path_surprises` is `1` or `human_approved` is `false`, and keeps `eligible_for_auto: false` in `autopilot-2`.
6. **graduate-clean-shadow-to-autopilot-3** After `48` clean hours under `mode: observe` with `3` shadow cycles, `0` regressions, `0` protected-path surprises, `0` `ship-check` failures, and `human_approved: true`, `evaluate_shadow_graduation` returns `eligible_for_auto: true`, `stage: "autopilot-3"`, and `blocking_reasons: []`.

## Rules to check

- Non-deterministic judgment tasks never get promoted into rigid repository scripts. Forbidden: placing a `deterministic: false` step into `candidates`.
- No promoted check may skip Prompt Space, edit protected policy files, or graduate before 48 clean shadow hours under `mode: observe` with human approval. Forbidden: `eligible_for_auto: true` when any regression, protected-path surprise, or `ship-check` failure occurred.
