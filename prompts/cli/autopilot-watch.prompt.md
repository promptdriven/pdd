# Autopilot level-triggered watch planner

Recomputes every pending Autopilot action from the live repository snapshot, kernel-locked lease files, and current decisions without storing seen-issue cursors.

Edge-triggered watch loops silently swallow issues when a prompt truncates a list, a worker dies inside a oneshot cgroup, or `main` advances mid-triage. Level-triggered planning puts every open issue into exactly one state on every tick, finishes open pull requests before picking new issues, and makes idle ticks free.

**In short**
- Starts on every `pdd autopilot watch` tick after observing GitHub and probing lease file locks.
- Limits: active work never exceeds `min(slots, policy.max_concurrent)`, crashed leases retry up to attempt `3` then park, and `compute_decision_key` ignores `base_short_sha`, `updated_at`, and Autopilot comments.
- When it says no: invalid policy returns empty `actions`, hosted `access_ineligible` pauses hosted work and emits one breaker card, and zero issues are ever omitted from `actions` plus `waiting`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/autopilot-watch](../../.pdd/cards/cli/autopilot-watch.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_tick` | `{ snapshot: WatchSnapshot, leases: LeaseRecord[], decisions: DecisionRecord[], policy: WatchPolicy, slots: int, host_state?: { hosted_access_ineligible?: bool, breaker_card_posted?: bool } }` | [TickPlan](../../contracts/autopilot.md#tickplan) | — | — |
| `settle_lease` | `{ lease: LeaseRecord }` | `{ state: text, next_attempt?: int, should_park: bool }` | — | — |
| `compute_decision_key` | `{ title: text, body: text, state: text, labels: text[], trusted_comments: text[], dependency_states: object, prd_blob_sha: text, triage_blob_sha: text, prompt_version: text, base_short_sha?: text, updated_at?: text, autopilot_comments?: text[] }` | `{ canonical_input: text, ignored_volatile_fields: text[] }` | — | — |

## Dependencies

- [LeaseRecord](../../contracts/autopilot.md#leaserecord)
- [DecisionRecord](../../contracts/autopilot.md#decisionrecord)
- [WatchSnapshot](../../contracts/autopilot.md#watchsnapshot)
- [WatchPolicy](../../contracts/autopilot.md#watchpolicy)
- [TickPlan](../../contracts/autopilot.md#tickplan)

</details>

## Keeping every issue accounted for

Sam leaves `pdd autopilot watch` running on a repository with 7 open issues and 2 free worker slots. On the first tick, `plan_tick` schedules `decide` actions for the 2 oldest undecided issues and records the remaining 5 in `waiting` with `state: "queued"` so `summary.total_open_issues` equals `7`. Later, a worker building issue `#4272` on attempt `1` loses power before writing its exit record. On the next tick, `settle_lease` sees an unlocked lease file without an exit record and returns `state: "crashed"` with `next_attempt: 2`, so `plan_tick` emits a `resume` action for `#4272` with `attempt: 2`. When a green reviewed pull request and a brand-new issue compete for the single remaining slot, `plan_tick` schedules the pull request first. **Every open issue lands in exactly one state on every tick, and open pull requests always outrank new issue work.**

### `settle_lease`

**Inspects a lease file lock and exit record to classify a worker as running, exited, crashed, or parked.**

- When `lease.locked` is `true`, the worker process is still alive: return `{ state: "running", should_park: false }` and omit `next_attempt`.
- When `lease.locked` is `false` and `lease.has_exit_record` is `true`, the worker exited cleanly: return `{ state: "exited", should_park: false }` and omit `next_attempt`.
- When `lease.locked` is `false`, `lease.has_exit_record` is `false`, and `lease.attempt` is less than `3`, the worker crashed with retries remaining: return `{ state: "crashed", next_attempt: lease.attempt + 1, should_park: false }`.
- When `lease.locked` is `false`, `lease.has_exit_record` is `false`, and `lease.attempt` is `3` or greater, retries are exhausted: return `{ state: "parked", should_park: true }` and omit `next_attempt`.

For example: an unlocked lease at `attempt: 1` with `has_exit_record: false` returns `{ state: "crashed", next_attempt: 2, should_park: false }`, whereas `attempt: 3` returns `{ state: "parked", should_park: true }`.

### `compute_decision_key`

**Builds the deterministic canonical triage key input from durable issue and policy content while excluding volatile fields that cause triage livelocks.**

Include only `title`, `body`, `state`, sorted `labels`, `trusted_comments`, sorted `dependency_states`, `prd_blob_sha`, `triage_blob_sha`, and `prompt_version` in `canonical_input` (serialized deterministically as compact JSON with object keys sorted alphabetically and no extra whitespace). Ignore `base_short_sha`, `updated_at`, and `autopilot_comments` completely so commits landing on `main` or Autopilot's own status comments never invalidate cached issue decisions. Always return `ignored_volatile_fields: ["base_short_sha", "updated_at", "autopilot_comments"]`.

**Two calls that differ only in `base_short_sha`, `updated_at`, or `autopilot_comments` always produce the exact same `canonical_input`.** For example: advancing `base_short_sha` from `"aaa1111"` to `"bbb2222"` leaves `canonical_input` byte-for-byte identical.

### `plan_tick`

**Recomputes the bounded, finish-first action list and complete waiting inventory from the current snapshot, leases, decisions, policy, and host breaker state.**

```mermaid
flowchart TD
  A["Read snapshot, leases, policy"] --> B{"Policy valid?"}
  B -- No --> N1["Dispatch nothing"]
  B -- Yes --> C["Settle active and crashed leases"]
  C --> D["Score open PRs finish-first"]
  D --> E["Score ready and undecided issues"]
  E --> F{"Hosted breaker active?"}
  F -- Yes --> G["Pause hosted work and emit one card"]
  F -- No --> H["Fill free slots in strict priority order"]
  G --> H
```

1. **Fail closed on invalid policy:** When `policy.ok` is `false`, return `actions: []`, place every open issue in `waiting` with `state: "waiting"` and `reason: "invalid_policy"`, and set `breaker_card: null`.
2. **Effective slot budget:** Compute `running_count` as the count of leases where `settle_lease` returns `"running"`. Compute `cap` as `min(max(slots, 0), max(policy.max_concurrent, 0))` and `free_slots` as `max(cap - running_count, 0)`. Never schedule an action for any issue or pull request whose lease is currently `"running"`; list running issues in `waiting` with `state: "running"` and `reason: "live_lease"`.
3. **Hosted-interpreter breaker:** When `host_state.hosted_access_ineligible` is `true`, pause every unit that requires the hosted Prompt Interpreter (all `decide` actions, all enhancement builds/repairs, and any bug build whose decision does not set `contract_unchanged: true`), placing paused open issues in `waiting` with `state: "paused-hosted"` and `reason: "hosted_access_ineligible"`. Unchanged-contract bugs (`verdict: "ready"`, `kind: "bug"`, `contract_unchanged: true`) remain eligible. Set `breaker_card` to a single non-empty alert message naming `access_ineligible` when `host_state.breaker_card_posted` is not `true`, and `null` if already posted. When `hosted_access_ineligible` is `false` or absent, set `breaker_card: null`.
4. **Finish-first priority order** (candidates are sorted in this exact strict order before taking at most `free_slots` into `actions`; remaining eligible candidates go into `waiting` with `state: "queued"` and `reason: "slot_limit"`):
   - **Priority 1 (`ship`):** Open pull requests with `ci_state: "green"`, `mergeable: true`, `reviewed_sha` equal to `head_sha`, `receipt_valid: true`, and `protected_modified` not `true`. When `policy.draft_pr_only` is `true` or `policy.mode` is `"observe"`, set `draft_only: true` and `reason: "ship_card_only"` (never auto-merge); when `policy.mode` is `"auto"` and `policy.draft_pr_only` is `false`, set `draft_only: false` and `reason: "green_reviewed_pr"`.
   - **Priority 2 (`repair`):** Open pull requests where `ci_state` is `"red"` or `mergeable` is `false` or `receipt_valid` is `false` (including failed coverage audit), and `repair_rounds` is less than `policy.max_repair_rounds`. (Pull requests at or above `max_repair_rounds` park with `state: "parked"`.)
   - **Priority 3 (`review`):** Open pull requests with `ci_state: "green"`, `mergeable: true`, and `reviewed_sha` missing or unequal to `head_sha`.
   - **Priority 4 (`resume`):** Leases settled as `"crashed"` (`next_attempt <= 3`), producing `{ kind: "resume", unit, issue, attempt: next_attempt, draft_only: policy.draft_pr_only, reason: "crashed_lease" }`, ordered by ascending `issue` number (unless `issue.build_authorized` is `false`, in which case record `waiting` with `reason: "awaiting_maintainer_approval"` without spending a slot). Leases settled as `"parked"` (`attempt >= 3`) whose non-empty `lease.decision_key` still matches `issue.decision_key` (or whose `lease.decision_key` is empty) produce no action and record the issue in `waiting` with `state: "parked"` and `reason: "max_attempts_exhausted"`; a parked lease whose non-empty `decision_key` differs from `issue.decision_key` expires so updated issues re-enter planning.
   - **Priority 5 (`build`):** Open issues with a matching current decision (`decision.decision_key == issue.decision_key`) having `verdict: "ready"`, `build_authorized` not `false`, no open pull request (`has_open_pr != true`), no active assignee, and no running/crashed/active-parked lease. Sort **bugs (`kind: "bug"`) strictly before enhancements (`kind: "enhancement"`)**, breaking ties by ascending `issue` number. Set `draft_only: policy.draft_pr_only` on every `build` action. Ready issues with `build_authorized: false` never consume a slot and go straight to `waiting` with `state: "waiting"` and `reason: "awaiting_maintainer_approval"`.
   - **Priority 6 (`decide`):** Open issues with no decision matching `issue.decision_key`, no open pull request (`has_open_pr != true`), no active assignee, empty `wait_on`, and no running/crashed/active-parked lease. Sort by ascending `issue` number. Never apply a per-tick triage cap that drops issues: unassigned slots leave extra issues in `waiting` with `state: "queued"`.
5. **Non-actionable open issues:** Every open issue not scheduled and not running/crashed/parked/paused-hosted MUST appear in `waiting`:
   - `has_open_pr: true`, non-empty `assignee`, non-empty `wait_on`, or decision `verdict: "waiting"` → `state: "waiting"`
   - decision `verdict: "settled"` → `state: "settled"`
   - decision `verdict: "cross-repo"` → `state: "cross-repo"`
   - decision `verdict: "needs-person"` → `state: "needs-person"`
6. **Accounting invariant:** Populate `summary` with exact counts over `snapshot.issues`: `total_open_issues` equals `snapshot.issues.length`, and `acting + waiting + running + settled + parked` equals `total_open_issues` (where `acting` counts open issues with an action in `actions`, `running` counts `state == "running"`, `settled` counts `state == "settled"`, `parked` counts `state == "parked"`, and `waiting` counts all remaining waiting states `"queued"`, `"waiting"`, `"needs-person"`, `"cross-repo"`, `"paused-hosted"`). When every open issue is settled and no open pull request needs action, `actions` is `[]`.

**With 7 new issues and 2 free slots, `plan_tick` always returns 2 `decide` actions for the oldest issues and lists the other 5 in `waiting` with `summary.total_open_issues: 7`.**
