# Self-hardening Autopilot

Evolves a repository's Autopilot workflow across three stages by turning repeated flaky runbook steps into Prompt-Space-first deterministic repository checks that soak in `observe` mode before graduating to `auto`.

Pure LLM runbooks eventually drop recurring operational steps such as posting release updates, validating environment settings, or running required checks. Promoting only repeated deterministic failures while keeping a strict 48-hour shadow bar stops flaky steps from repeating without letting rigid scripts hijack human judgment or auto-merge prematurely.

**In short**
- Starts after each Autopilot cycle when retrospective receipts are reviewed, when a promotion Draft PR is planned, or when a shadow check is evaluated for graduation.
- Limits: default promotion threshold is `2` distinct missed cycles (bounded `1..20`), shadow soak requires at least `48` hours and `2` completed cycles with `0` regressions, `0` protected-path surprises, `0` `ship-check` failures, and explicit human approval.
- When it says no: non-deterministic judgment steps stay with the coordinator, unsafe proposals fail closed with one code (`prompt_space_required`, `observe_mode_required`, `protected_path_blocked`, `invalid_proposed_paths`), and ungraduated checks stay in `autopilot-2` with every blocking reason listed.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/autopilot-hardening](../../.pdd/cards/cli/autopilot-hardening.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_retro_candidates` | `{ entries: { cycle_id: text, step_id: text, kind: text, missed_or_flaky: bool, deterministic: bool, summary?: text }[], min_occurrences?: int }` | `{ candidates: { step_id: text, kind: text, missed_cycles: int, target_stage: "autopilot-2", requires_prompt_space_first: bool, pr_mode: "draft" }[], watching: text[], kept_in_coordinator: text[] }` | `invalid_threshold`, `invalid_retro_entry` | — |
| `plan_promotion_proposal` | `{ step_id: text, kind: text, proposed_paths: text[], protected_paths?: text[], includes_prompt_and_story: bool, initial_mode: text }` | `{ ok: bool, stage?: "autopilot-2", draft_pr?: bool, enforcement_mode?: "observe", shadow_hours_required?: int, proposed_paths?: text[], error?: text }` | — | — |
| `evaluate_shadow_graduation` | `{ check_id: text, mode: text, started_at_hours: int, now_hours: int, shadow_cycles: int, regressions: int, protected_path_surprises: int, ship_check_failures: int, human_approved: bool }` | `{ eligible_for_auto: bool, stage: "autopilot-2" \| "autopilot-3", blocking_reasons: text[] }` | — | — |

</details>

## From runbook to deterministic core with Priya

Priya runs Autopilot in stage 1 (`autopilot-1`) using her repository's runbooks and `.pdd/autopilot/` policy. Across cycles `cyc-1` and `cyc-2`, the agent forgets the deterministic `post-release-updates` step twice, while `triage-novel-bug` remains a non-deterministic judgment call. At retrospective time, `classify_retro_candidates` flags `post-release-updates` for promotion to stage 2 (`autopilot-2`) and keeps `triage-novel-bug` in the thin LLM coordinator. Next, `plan_promotion_proposal` verifies that the new check starts Prompt-Space-first as a Draft PR in `mode: observe` without touching protected policy files. After `48` hours and `3` clean shadow cycles with zero regressions, zero protected-path surprises, zero `ship-check` failures, and Priya's approval, `evaluate_shadow_graduation` promotes the check to stage 3 (`autopilot-3`), making it eligible for `mode: auto`.

## Identifying repeated deterministic failures

### `classify_retro_candidates`

Reviews logged retrospective entries from recent Autopilot cycles and separates repeated deterministic failures from one-off misses and LLM judgment tasks.

**Only deterministic steps that fail or are missed in at least `min_occurrences` distinct cycles qualify for promotion to repo-specific code; judgment tasks always remain in the coordinator.**

```mermaid
flowchart TD
  A["Read retro entry"] --> B{"Deterministic step?"}
  B -- No --> C["Keep in LLM coordinator"]
  B -- Yes --> D{"Missed cycles at threshold?"}
  D -- No --> E["Keep watching in stage 1"]
  D -- Yes --> F["Promote to stage 2 Draft PR"]
```

It validates inputs before grouping:

- If `min_occurrences` is omitted or `null`, use `2`. If `min_occurrences` is not an integer in `1..20`, say no → `invalid_threshold`.
- If any entry has a blank `cycle_id` or blank `step_id` after trimming, say no → `invalid_retro_entry`.

Grouping rules per unique trimmed `step_id`:

- If any entry for that `step_id` has `deterministic: false`, classify it strictly into `kept_in_coordinator` (sorted ascending, unique) and never into `candidates` or `watching`.
- Otherwise (`deterministic: true`), count the number of distinct `cycle_id` values where `missed_or_flaky` is `true` (duplicate logs inside the same `cycle_id` count once).
- When `missed_cycles >= min_occurrences`, add `{ step_id, kind, missed_cycles, target_stage: "autopilot-2", requires_prompt_space_first: true, pr_mode: "draft" }` to `candidates` (using the step's trimmed `kind`), sorted by `missed_cycles` descending and then `step_id` ascending.
- When `missed_cycles < min_occurrences`, add `step_id` to `watching` (sorted ascending, unique).

For example: `post-release-updates` logged as missed twice in `cyc-1` and once in `cyc-2` has `2` distinct missed cycles (meeting default `min_occurrences: 2`), so it enters `candidates` with `missed_cycles: 2`, while a step missed only in `cyc-1` stays in `watching`.

## Guarding promotion Draft PRs

### `plan_promotion_proposal`

Validates a stage-2 promotion proposal before Autopilot opens a Draft PR adding a repo-specific deterministic check.

**Every promoted check must be authored Prompt-Space-first, start in shadow `mode: observe`, and never modify protected Autopilot or CI policy files.**

Always protect `WORKFLOW.md`, `REVIEW.md`, anything under `.pdd/autopilot/`, and anything under `.github/workflows/`, in addition to any caller-supplied `protected_paths`. Normalize each proposed path by trimming whitespace and stripping a leading `./`.

Check these conditions from top to bottom and return `{ ok: false, error }` at the first failure:

| # | Condition | Result |
|---|---|---|
| 1 | `includes_prompt_and_story` is not `true` | `{ ok: false, error: "prompt_space_required" }` |
| 2 | `initial_mode` is not `"observe"` | `{ ok: false, error: "observe_mode_required" }` |
| 3 | `proposed_paths` is empty, or any path is blank, absolute (`/` or Windows drive), contains `\`, or contains a `..` segment | `{ ok: false, error: "invalid_proposed_paths" }` |
| 4 | Any normalized proposed path equals `WORKFLOW.md`, `REVIEW.md`, starts with `.pdd/autopilot/`, starts with `.github/workflows/`, or matches any entry in `protected_paths` (exact path or directory prefix ending in `/` or `/**`) | `{ ok: false, error: "protected_path_blocked" }` |
| 5 | All checks pass | `{ ok: true, stage: "autopilot-2", draft_pr: true, enforcement_mode: "observe", shadow_hours_required: 48, proposed_paths: <normalized paths> }` |

For example: proposing `["prompts/release-updates.prompt.md", "user_stories/release-updates.md", "tests/release-updates.json"]` with `includes_prompt_and_story: true` and `initial_mode: "observe"` succeeds with `draft_pr: true` and `shadow_hours_required: 48`, while setting `initial_mode: "auto"` fails with `observe_mode_required`.

## Enforcing the 2-day shadow graduation bar

### `evaluate_shadow_graduation`

Decides whether a stage-2 deterministic check running in `mode: observe` has cleared the 2-day shadow `ship-check` bar to graduate to stage 3 (`autopilot-3`) and enable `mode: auto`.

**A check graduates to `autopilot-3` only after at least `48` clean shadow hours, at least `2` shadow cycles, zero regressions, zero protected-path surprises, zero `ship-check` failures, and explicit human approval.**

Collect every failing rule below in order into `blocking_reasons`:

1. `mode` is not `"observe"` → `"not_in_observe_shadow"`
2. `now_hours - started_at_hours < 48` (or `now_hours < started_at_hours`) → `"shadow_window_incomplete"`
3. `shadow_cycles < 2` → `"insufficient_shadow_cycles"`
4. `regressions != 0` → `"shadow_regressions_present"`
5. `protected_path_surprises != 0` → `"protected_path_surprise"`
6. `ship_check_failures != 0` → `"ship_check_failed"`
7. `human_approved` is not `true` → `"human_approval_required"`

When `blocking_reasons` is empty, return `{ eligible_for_auto: true, stage: "autopilot-3", blocking_reasons: [] }`. When any blocking reason is present, return `{ eligible_for_auto: false, stage: "autopilot-2", blocking_reasons }`.

For example: a check at `47` elapsed hours with `0` regressions stays in `stage: "autopilot-2"` with `eligible_for_auto: false` and `blocking_reasons: ["shadow_window_incomplete"]`; at `48` hours with `shadow_cycles: 2`, all zero failure counts, and `human_approved: true`, it graduates to `stage: "autopilot-3"` with `eligible_for_auto: true`.
