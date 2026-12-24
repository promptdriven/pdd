# Autopilot reconciliation, decisions, and proof receipts

Owner: cli

## Records

### LeaseRecord
Writer: prompts/cli/autopilot-watch.prompt.md. Live or finished unit lease persisted on disk and guarded by an OS file lock.

| Field | Type | Meaning |
|---|---|---|
| `schema` | text | Always `"pdd.autopilot.lease.v1"`. |
| `unit` | text | Unit identifier (issue number as string or `"pr-<N>"`). |
| `issues` | int[] | GitHub issue numbers claimed by this unit. |
| `phase` | text | `"decide"`, `"build"`, `"repair"`, `"review"`, or `"ship"`. |
| `attempt` | int | 1-based attempt counter (`1..=3`). |
| `decision_key` | text | Deterministic decision key matching the unit at claim time. |
| `branch` | text | Deterministic branch name (`"pdd/issue-<N>"`). |
| `worktree` | text | Absolute path to the isolated worktree directory. |
| `started_at` | text | ISO-8601 UTC start timestamp. |
| `deadline` | text | ISO-8601 UTC hard kill deadline. |
| `exit_record` | text | Absolute path to the atomic exit-record JSON file. |
| `locked` | bool | Whether the OS `flock` lock on the lease file is currently held by a live worker. |
| `has_exit_record` | bool | Whether `exit_record` exists on disk. |

### DecisionRecord
Writer: prompts/cli/autopilot-decision.prompt.md. Code-verified issue triage decision citing `PRD.md` on the base branch.

| Field | Type | Meaning |
|---|---|---|
| `schema` | text | Always `"pdd.autopilot.triage.v2"`. |
| `issue` | int | GitHub issue number. |
| `decision_key` | text | Key computed without `base_short_sha`, `updated_at`, or Autopilot comments. |
| `verdict` | text | One of `"waiting"`, `"settled"`, `"cross-repo"`, `"ready"`, `"needs-person"`. |
| `kind` | text or null | `"bug"`, `"enhancement"`, `"ops"`, or `null`. |
| `adapted` | bool | `true` when an aligned goal is built in a simpler PRD-compliant form without asking. |
| `contract_unchanged` | bool (optional) | `true` for bugs whose contract does not change (may proceed when hosted interpreter is down). |
| `cites` | `{ file: text, clause: text, quote: text }[]` | Exact verbatim quotes from `origin/<base>:PRD.md` or `.pdd/autopilot/triage.md`. |
| `evidence` | `{ path: text, finding: text }[]` | Repository paths, commits, or PR references supporting the decision. |
| `repro` | text or null (optional) | Reproduction command and observed failure for `kind: "bug"`. |
| `goal` | text | Plain-English user goal of the issue. |
| `plan` | text | Concrete build or resolution plan. |
| `surface_delta` | text[] | Declared new user-visible commands, flags, file formats, or config keys (`[]` if none). |
| `wait_on` | text[] | Blocking PRs, issues, or assignees when `verdict` is `"waiting"`. |
| `target` | text or null | Target repository alias when `verdict` is `"cross-repo"`. |
| `parts` | object[] | Optional split sub-decisions when an issue spans repos or concerns. |
| `ask` | `{ wants: text, conflict: text, options: { A: text, B: text, C: text }, recommended: text, rationale: text }` or null | Required 3-option choice card payload when `verdict` is `"needs-person"` and `kind` is not `"ops"`. |

### WatchSnapshot
Writer: prompts/cli/autopilot-watch-host.prompt.md. Paginated GitHub repository observation read once per tick (or reused from cache on HTTP `304`).

| Field | Type | Meaning |
|---|---|---|
| `base_ref` | text | Trusted remote default branch (for example `"origin/main"`). |
| `prd_blob_sha` | text | Git blob SHA of `PRD.md` on `base_ref` (or `""` if absent). |
| `triage_blob_sha` | text | Git blob SHA of `.pdd/autopilot/triage.md` on `base_ref` (or `""` if absent). |
| `issues` | `{ number: int, decision_key: text, has_open_pr?: bool, build_authorized?: bool, assignee?: text, wait_on?: text[], card_posted?: bool, routed_posted?: bool, settled_posted?: bool }[]` | Every open issue in the repository (fully paginated, never truncated). |
| `pull_requests` | `{ number: int, issue?: int, branch: text, head_sha: text, draft: bool, ci_state: text, mergeable: bool, reviewed_sha?: text, repair_rounds?: int, protected_modified?: bool, receipt_valid?: bool }[]` | Every open Autopilot pull request with its current check-run state. |

### WatchPolicy
Writer: prompts/cli/autopilot-gates.prompt.md. Trusted base-branch and profile policy limits enforced in Rust.

| Field | Type | Meaning |
|---|---|---|
| `ok` | bool | `true` only when `check_policy` passed with zero violations. |
| `mode` | text | Effective mode: `"observe"` or `"auto"`. |
| `code_space` | text | `"on_demand"` or `"auto"`. |
| `max_concurrent` | int | Effective concurrency cap (`1..=16`, throttled to `1` on a busy host). |
| `draft_pr_only` | bool | When `true`, builds open Draft PRs only and `ship` never auto-merges. |
| `max_repair_rounds` | int | Maximum repair attempts per PR (`0..=5`, default `2`). |
| `max_turns` | int (optional) | Hard per-worker turn limit passed to headless agent runners. |
| `max_cost_usd` | number (optional) | Hard per-worker cost ceiling enforced by the runner. |
| `timeout_minutes` | int (optional) | Hard per-worker wall-clock deadline in minutes. |

### TickPlan
Writer: prompts/cli/autopilot-watch.prompt.md. Deterministic reconciliation plan returned by `plan_tick`.

| Field | Type | Meaning |
|---|---|---|
| `actions` | `{ kind: text, unit: text, issue?: int, pr?: int, attempt?: int, draft_only?: bool, reason: text }[]` | Bounded list of actions to launch in this tick, ordered finish-first. |
| `waiting` | `{ unit: text, issue?: int, pr?: int, state: text, reason: text }[]` | Every open issue or PR not scheduled in `actions`, with its exact reason (`"running"`, `"queued"`, `"waiting"`, `"settled"`, `"needs-person"`, `"cross-repo"`, `"parked"`, `"paused-hosted"`). |
| `summary` | `{ total_open_issues: int, acting: int, waiting: int, running: int, settled: int, parked: int }` | Exact accounting invariant: every open issue lands in exactly one state. |
| `breaker_card` | text or null (optional) | Single host-wide alert card emitted when hosted interpreter access returns `access_ineligible`. |

### ReceiptV2
Writer: prompts/cli/autopilot-gates.prompt.md. Exact-commit proof receipt (`pdd.autopilot.receipt.v2`) enforcing Prompt Space first and Full-Flow Live Coverage & Missed-Places Audit.

| Field | Type | Meaning |
|---|---|---|
| `schema` | text | `"pdd.autopilot.receipt.v2"` (or legacy `"pdd.autopilot.receipt.v1"`). |
| `head_sha` | text | Exact `7..40` hex commit SHA (`40` hex in CLI runs). |
| `code_space_auto` | bool (optional) | `true` when moving an enhancement to Code Space under the `AGENTS.md` standing request. |
| `prompt_space` | `{ sha: text, lint: text, test_record: text }` (optional) | Required when `code_space_auto` is `true` (or when present): Prompt Space ancestor commit, `"passed"` lint status, and live hosted test record id. |
| `repro_before` | object | Real reproduction before fix (`reproduced`, `new_feature`, or `credential_escalation`). |
| `live_after` | `{ mocked_only: bool, commands: { command: text, exit_code: int, observed_output: text }[] }` | Real end-to-end passing commands with `mocked_only: false`. |
| `coverage_audit` | `{ issue_summary: text, solution_summary: text, affected_surfaces: { surface: text, exercised_live: bool, evidence: text }[], missed_places: int, full_flow_live: bool, unproved_edges?: { edge: text, reason: text }[] }` | Required in v2: proves 0 missed places and real end-to-end flow coverage across every affected surface. |
| `blind_review` | `{ verdict: text, p0: int, p1: int, reviewed_sha: text, builder_session: text, reviewer_session: text, builder_family: text, reviewer_family: text, zero_missed_places?: bool, live_flows_verified?: bool }` | Independent cross-family blind review verifying zero P0/P1, zero missed places, and live flow verification in v2. |
