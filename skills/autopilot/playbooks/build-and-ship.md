# Build, live-audit, verify, and ship

Run isolated fresh workers under kernel `flock` leases via `pdd autopilot watch`, enforce Prompt Space first, execute a mandatory **Full-Flow Live Coverage & Missed-Places Audit**, and ship only through `pdd autopilot verify-receipt` and `pdd autopilot ship-check`.

## 1. Leases, worktrees, and preflight

1. Before spawning any worker, `pdd autopilot watch` writes and `fsync`s `pdd.autopilot.lease.v1` and launches `pdd autopilot preflight --worktree-dir <dir> --lease-file <lease.lock> --exit-record <exit.json> --deadline-seconds <sec> -- <cmd>` in its own detached process group.
2. Reclaim retired clean pushed worktrees before every launch and right after confirmed push; stop launches only at `2 GB` available or less (`emergency_disk_low`), and throttle concurrency to `1` under high load.
3. On crash (`SIGKILL` or reboot), the kernel releases `flock` with no exit record so the next tick resumes in the kept worktree (up to attempt `3`, then parks with one card).
4. Enforce trusted `origin/<base>:WORKFLOW.md` limits in code: `max_concurrent`, `draft_pr_only`, `max_turns`, `max_cost_usd`, `max_repair_rounds`, `timeout_minutes`, and `code_space`.

## 2. Prompt Space first & Code Space standing request

- **Prompt Space commit:** For behavior changes or enhancements, update owning `.prompt.md`, contracts, Stories, and scenario JSONs FIRST. Run `pdd draw --check`, `pdd lint --fix`, and live `pdd test <STORY>`. Commit Prompt Space cleanly with zero implementation code files and record `{ sha, lint: "passed", test_record }`.
- **Code Space transition:**
  - `code_space: on_demand` → open a proved Prompt Space PR (`Refs #<N>`) and wait for human review.
  - `code_space: auto` (with `AGENTS.md` Standing Request) → proceed to Code Space on the same PR after Prompt Space passes lint and hosted tests; `verify-receipt` verifies `prompt_space.sha` is an ancestor of `head_sha` with zero code files in `<base>..<prompt_space.sha>`.
  - Unchanged-contract bugs proceed directly via Red → Green TDD (`pdd prove contrast`).

## 3. Mandatory Full-Flow Live Coverage & Missed-Places Audit (Gate)

Every Autopilot PR MUST pass this audit before it can be marked ready or presented to a human:

1. **What the issue was:** Exact defect/requirement plus a complete inventory of EVERY affected user surface, caller, entry point, config path, and edge case in the repository (never just one isolated function).
2. **How it was solved:** Concise, plain-English summary of the root fix across all affected places.
3. **How it was live-tested end-to-end:** Exact real user flow executed start-to-finish on the real built CLI / DB / browser / server (`mocked_only: false`) — never mocked-only unit tests of an intermediate layer.
4. **Full Coverage & Missed-Places Audit:** Explicitly verify EVERY affected surface, caller, positive/negative/error path, light/dark or mode variant, migration/upgrade, and restart/persistence path. If ANY affected surface or live flow is uncovered, **keep iterating until 100% covered** (`missed_places: 0`, `full_flow_live: true`). Only genuine physical-hardware or credentialed-prod edges may remain under `unproved_edges` / `Not proved:` with exact reason.

## 4. Receipt v2 (`pdd.autopilot.receipt.v2`) & 4-part PR body

Write `$STATE/receipts/issue-<N>.receipt.json` with:
- `schema: "pdd.autopilot.receipt.v2"`, exact 40-char `head_sha`
- `prompt_space: { sha, lint: "passed", test_record }` (required when `code_space_auto: true`)
- `repro_before`, `live_after` (`mocked_only: false`, real exit-0 commands + observed output)
- `coverage_audit`: `{ issue_summary, solution_summary, affected_surfaces: [{ surface, exercised_live, evidence }], missed_places: 0, full_flow_live: true, unproved_edges? }`
- `blind_review`: cross-family independent `SHIP`, `p0: 0`, `p1: 0`, `reviewed_sha == head_sha`, `zero_missed_places: true`, `live_flows_verified: true`

Validate with `pdd autopilot verify-receipt --receipt <path>` and `pdd autopilot ship-check --receipt <path> [--ci-green] [--draft-only]`. Format EVERY PR body in the exact 4-part structure:

```markdown
## What the issue was
<Exact defect/requirement + full inventory of every affected surface, caller, and entry point>

## How it was solved
<Root fix across all affected places in plain English>

## How it was live-tested
<Exact end-to-end commands run on the real built surface and observed outputs>

## Full Coverage & Missed-Places Audit
| Surface / Entry Point / Edge Case | Exercised Live | Evidence |
|---|---|---|
| ... | Yes | ... |
- Blind Reviewer (`<model-family>`): `SHIP` · `0` P0 / `0` P1 · `zero_missed_places: true` · `live_flows_verified: true`
- Not proved: `<none, or genuine physical-hardware / credentialed-prod edge with exact reason>`
```

In `observe` or `draft_pr_only` mode, open/update a **Draft PR** (`gh pr create --draft`) and emit a `[SHIP]` inbox card — never auto-merge.
