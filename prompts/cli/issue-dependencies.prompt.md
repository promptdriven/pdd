# Shared native issue dependency model

Project normalized GitHub issue snapshots into deterministic dependency graphs, current-review selections, freshness verdicts, link facts, and eligibility decisions using supplied observations only. Keep all identity, trust, cycle, and readiness logic pure with zero AI, filesystem, network, clock, scheduler, or browser ports while preserving existing workflow, trust, and allocation owners.

## Dependencies

None. Pure module over normalized dependency snapshots (empty `continuation` and `review` mean absent identity).

## Domain decisions

### Native facts and identity

- `issueKey(value)` returns the canonical `https://github.com/OWNER/REPO/issues/N` URL for a GitHub issue URL in any owner/repository letter case, else `null`. Canonicalize repository spelling for equality while retaining full repository and positive issue number.
- `nodeId` is the decimal string of raw REST issue `id`—the stable REST write identity, distinct from issue `number` and GraphQL `node_id` (never infer it from either). An inaccessible placeholder uses an empty `nodeId` and cannot be written; GraphQL identity is not needed.
- Edges point from dependent to blocker. Only `snapshot.edges` creates graph edges; saved proposals never do. Deduplicate native edges, retain input issue order, and add missing linked nodes as unknown placeholders.
- A native edge with no qualifying saved reason shows `GitHub dependency; no saved reason`.
- A person's native "blocked by" link applies immediately from GitHub without AI review.
- PDD never removes a link: a link named by a complete head that is absent in native state was removed by a person, making that head stale with `Human dependency change`. The person's change wins and a new review must not re-add it (see [Link facts](#link-facts)).

### Partial observation coverage

- A partial snapshot establishes clear dependencies for a subject only with explicit current `coverage` and body-free `warnings`; legacy partial snapshots never imply coverage, and missing, duplicate, or malformed coverage holds.
- `coverage` requires boolean `scope` (establishing the complete current root index and candidate revisions) and unique issue rows with all required fields: `key`, booleans `issue`, `authority`, `comments`, `blockedBy`, `blocking`, `timeline`, `context`, `execution`, `reviewImpact`, and body-free `missing` reasons.
- The subject and its full transitive blocker closure require current `issue`, `authority`, `comments`, `blockedBy`, `blocking`, `timeline`, relevant required `context`, and `execution`.
- Apply freshness to the selected head: only an input or named-prerequisite revision deficit requires `reviewImpact: true`; unavailable evidence is unknown, never proof that a missing record affects the subject.
- An unavailable required locator of the selected head emits the body-free reason `Required context unavailable` and holds that subject. Preserve global `complete: false` and warnings while applying all review, candidate, impact, trust, condition, execution, and ownership rules.

### Current review, heads, and freshness

```mermaid
flowchart TD
  A["All records for this issue"] --> B{"Unresolved edit or trust loss?"}
  B -->|Yes| U["Unverified with no fallback"]
  B -->|No| C["Find unsuperseded analysis heads"]
  C --> D{"How many current heads?"}
  D -->|Zero| N["Unchecked or stale"]
  D -->|Multiple| X["Conflict"]
  D -->|One| E{"Inputs, links, and prerequisites current?"}
  E -->|No| S["Stale"]
  E -->|Yes| F{"Head outcome"}
  F -->|Question| Q["Question"]
  F -->|Pending| P["Pending"]
  F -->|Complete| R["Current"]
```

- **Records and inputs:** the adapter supplies v1 parsed records with actual comment `id`, repository-bound `authority` (`trusted`, `outsider`, or `unverified`), `intact` (unaltered structured bytes since creation), `analysis`, superseded `base` comment IDs, and optional `continuation` ID (`""` means none). IDs are opaque, never time ordering.
- `snapshot.inputs` maps durable locators to actual content revisions: canonical issue URL, native comment URL (`.../issues/N#issuecomment-ID`), or source/plan URL `https://github.com/OWNER/REPO/blob/HEAD/PATH` (encoded path; `HEAD` is selected repo current source, not a commit pin).
  - Absent or unreadable items have no current row and cannot match; never substitute an entire commit or caller-supplied revision.
- The same key/revision rows bind evidence, review inputs, and revalidation (no second context store). Review inputs name the subject, examined requirement comments, relevant source/plan revisions, and the subject's link row ([Link facts](#link-facts)).
  - Candidate coverage supplies examined revisions of named prerequisites, not a staleness list. Adapter excludes unchanged PDD bookkeeping; empty `dependencies` on a completed review is an explicit checked result.
- **Head resolution:**
  - Ignore copied markers from known untrusted outsiders as authority.
  - A previously accepted record with unknown/revoked authority, an edited structured record, or an unreadable newer trusted record leaves `unverified` (adapter supplies unverified/non-intact records with issue/base identity rather than omitting them).
  - An intact trusted record supersedes only named known `base` heads for this issue. A fresh root has empty `base`; two roots or two children of one base conflict.
  - A `continuation` must name an existing `pending` record with identical `analysis`, `base`, `issue`, `inputs`, `candidates`, and `dependencies`. A valid confirmed continuation supersedes only that pending record and is the only way to finish that intent; invalid continuations stay unresolved, never alternative completions.
  - A resolution names every competing head in `base`. A newer question or pending head suppresses its base complete result. Arrival time never breaks ties. Cycles, missing bases, and unsupported records stay `unverified`.
  - An unresolved observation is one not explicitly resolved by a current intact trusted head naming it in `base`; superseded old revisions or authority loss do not invalidate that replacement.
- **Display-only saved reason:** when authoritative selection yields no current reason for a native edge, apply the same head/continuation rules to intact non-outsider observations (excluding known outsiders; treating unknown authority only as sufficient to inspect structure).
  - All substantive `inputs` of the selected observation must match current revisions (candidate coverage or impact gaps do not hide it). If exactly one structurally valid unsuperseded head qualifies and names that native edge, show its reason prefixed `Unverified saved reason: ` and its evidence.
  - Edited, invalid, competing, superseded, or input-changed observations supply no reason. This display grants zero authority, eligibility, or write permission.
- **Freshness:** a review is stale only when something it depends on changes: a required input (subject, examined requirement comments, source/plan rows, link row), the examined candidate revision of a named prerequisite, or a named link removed by a person.
  - Human link changes to or from an issue stale it; a PDD link written for another issue's review does not (`B blocked by A` from B's review never stales A).
  - A question head is also stale when its issue has a trusted requirement comment row in `snapshot.inputs` that the head did not examine (a person's answer triggers re-review).
  - A new issue, an edit to an unused/unnamed issue, an unrelated source commit, or unchanged PDD bookkeeping never stales a review. Compare substantive revisions by identity and value, never `updated_at` or a whole repo commit; unknown or changed required rows are stale.
- **Impact records:** a completed, intact, trusted impact record hosted in the head's root repository extends its named `reviews` IDs across examined changed input revisions while those inputs remain current and the issue is not in `affected`. An applicable current impact naming the issue in `affected` makes that head stale.
  - Unfinished, stale, foreign-repo, or untrusted impact records grant nothing. For each exact prior head and changed input revision, applicable positive impact wins over negative coverage in either input order; a known edited or unverified competing impact leaves coverage unresolved; known outsiders grant nothing.
  - Impact authority is explicit when available; legacy `trusted: true` means `trusted`, and `false` without a known outsider means `unverified`. No arrival-order tie break applies.
  - A current trusted replacement examining disputed revisions resolves the dispute (old-head impacts cannot stale the replacement); disputed old heads report stale/ineligible. Affected work queues reanalysis; unaffected work reuses completed reviews on an empty local cache.

### Link facts

- `dependencyLinks({ snapshot, issue, dependencies })` returns `{ row, removed }` for one issue, or error `invalid-snapshot` on a malformed snapshot or issue.
- A PDD link is a native link "D blocked by X" named by a trusted, intact review of D with `pending` or `confirmed` effects.
- `row` is `{ key, revision }`: `key` is the canonical issue URL plus `#dependencies`; `revision` is the sorted JSON list of person-made links of the issue:
  - each native `blocked-by URL` excluding issues in `dependencies`;
  - each native `blocking URL` that is not a PDD link;
  - `blocking-removed URL` for each PDD link to the issue named by a confirmed review that is absent now (PDD never removes a link, so a person removed it).
- Freshness strips entries that are PDD links now from a head's saved link row before comparing with the current row computed for the head's own dependencies (so the head's own effects and other issues' PDD links never stale it). A head with no saved link row has no link baseline: among link changes, only a removed named link stales it.
- `removed` lists each blocker named by a trusted, intact, confirmed review of the issue that is not linked now.

### Dependency states, execution, and eligibility

- `reviewState` follows the head flow (`unchecked`, `stale`, `question`, `pending`, `unverified`, `conflict`, `current`). No accepted record gives `unchecked`; an applicable changed record, or a `pending` head whose effects are not `pending`, gives `stale`. `review` is the selected head ID or `""` when unresolved.
- `dependencyState`: incomplete reads or unknown linked facts give `unknown`; native cycles (including cross-repo cycles; never remove a human edge to break a cycle) give `cycle` for affected nodes; unresolved blockers give `waiting`; no blockers give `clear`. Never overwrite `reviewState` or `execution`.
- Persist unresolved install/deploy/product requirements as `questions` on a question review (an explicit trusted replacement resolves them; restarts do not erase them). A subject's own supplied conditions prevent eligibility.
- Prerequisite checks retain supplied conditions and unresolved saved questions (including those whose authority cannot be verified). A blocker is satisfied only when its native state is `completed` with no unresolved condition (a completed blocker needs no invented review).
  - Open blockers (even after PR merge), `not_planned`, unknown/inaccessible issues, and missing conditions wait.
- **Assignees, claims, and execution:**
  - `assignees`, when present, is the complete current GitHub Assignees list (`[]` = unassigned). Missing/malformed assignees are unknown and block new automatic selection; nonempty `assignees` or `pdd:working` claim blocks new automatic selection.
  - A hold starting with `Expired claim` is an informational note (shown in reasons, does not hold execution or selection). An open PR or a saved active/completed workflow alone is neither an ownership hold nor live run evidence. Ownership holds apply to new automatic selection, not as a global manual-workflow gate.
  - `execution` is `running` only from current live run/claim evidence supplied as running; otherwise holds give `held`; otherwise preserve `idle`/`unknown`. Optional `executionClaim` and `runIds` retain provenance without relaxing model eligibility.
  - For the shared automatic start check only, after verifying coordinator, machine, claim identity, and capacity, the intake owner may project a copy with a matching `executionClaim` as unclaimed when fresh, complete occupancy confirms no occupied slot (`runIds` is provenance, not occupancy).
  - Clear only claim/running holds and execution in that copy while retaining `executionClaim`, `runIds`, and all assignee, authority, review, dependency, coverage, and other holds; never mutate the actual claim.
- **`eligible`:** true ONLY when native state is `open`, review is current and completed, dependencies are `clear`, subject is trusted, `execution` is `idle`, supplied holds are empty, relevant observation coverage is complete, and (for new automatic selection) `assignees` is known empty with no `pdd:working` claim.
  - Eligibility is a dependency handoff only—never proof of account room, approval, backlog activation, or start permission.
- **Subject terminal states & incomplete coverage reasons:** a `completed` subject emits `Issue completed`; a `not_planned` subject emits `Issue not planned`; neither is eligible.
  - For incomplete subjects or transitive blocker closures, name each unavailable issue, authority, comments, relationship direction, timeline, context, or execution resource with its canonical issue key; report unavailable root index separately.
  - For freshness deficits needing unavailable impact discovery, name that resource and any known source issue. Construct body-free reasons only from validated keys and coverage flags—never echo arbitrary warning, missing, body, or comment text.
- **Node facts & stable reason codes:** each node retains `nativeState`, `facts`, and unique encounter-ordered reason codes (never treating a missing fact as ready):
  - Fact record `{ kind, text, issue, source, inputs }`: `kind` is `question` or `condition`, with exact text, owning issue, canonical source URL, and examined key/revision rows. Question sources use actual owning issue/comment URLs (including unresolved heads).
  - Keep supplied conditions even without a review; optional `conditionSources` supplies `{ text, source, inputs }` (absent provenance uses issue URL and subject revision without inventing deployment evidence).
  - Retain unresolved prerequisite facts on both dependent and own node; trusted replacement drops resolved questions. Cache and viewer consume facts directly.
  - Stable reason codes: `Unchecked`, `Stale review`, `Review question`, `Pending effects`, `Unverified review`, `Conflicting reviews`, `Incomplete sync`, `Open prerequisite`, `Unknown prerequisite`, `Prerequisite not planned`, `Required condition`, `Dependency cycle`, `Untrusted issue`.
  - Also include supplied holds and the native, human-change, coverage, and terminal labels above.

### Change validation

`validateDependencyChange({ snapshot, dependent, blocker })` returns `{ allowed, reason }` in strict precedence order:

| Precedence | Condition | `allowed` | `reason` |
|---|---|---|---|
| 1 | Dependent equals blocker (self edge) | `false` | `self` |
| 2 | Native edge already exists | `false` | `duplicate` |
| 3 | Either endpoint missing/unknown or prerequisite reachability incomplete (partial snapshot requires complete explicit coverage of both endpoints and their prerequisite closures) | `false` | `unknown` |
| 4 | Edge closes any reachable same-repo or cross-repo cycle | `false` | `cycle` |
| 5 | Otherwise | `true` | `ok` |

Validation promises no atomic transaction across machines; post-write projection must expose any concurrent cycle and stop affected starts.

## Operations

Module: `src/core/graph/dag.mjs` (compatibility facade `src/issue-dependencies.mjs`)

| Operation | Input | Output | Errors |
|---|---|---|---|
| `projectIssueGraph` | `{ snapshot }` | Projected graph (`nodes`, `edges`, `complete`, `warnings`, per-node `reviewState`, `review`, `dependencyState`, `execution`, `eligible`, `nativeState`, `reasons`, `facts`) | None |
| `validateDependencyChange` | `{ snapshot, dependent, blocker }` | `{ allowed, reason }` (`self`, `duplicate`, `unknown`, `cycle`, `ok`) | None |
| `dependencyLinks` | `{ snapshot, issue, dependencies }` | `{ row: { key, revision }, removed }` | `invalid-snapshot` |
| `issueKey` | `value` (string) | Canonical `https://github.com/OWNER/REPO/issues/N` or `null` | None |
