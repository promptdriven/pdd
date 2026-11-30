# Durable GitHub dependency observations and effects

Transport canonical GitHub issue dependency observations, manage conditional reads and durable local snapshots, and append immutable review and impact records before applying native blocker writes. Delegate all current-review selection, freshness, and readiness decisions to the pure dependency model while making zero AI calls, zero workflow starts, and zero modifications to existing issue bodies or human comments.

## Dependencies

- [Suite queue](test-suite-queue.prompt.md): native worktree progress observations and unavailable custody.
- [GitHub calls](github-calls.prompt.md): call ledger, ETag cache, full-last-page rule, and floor guard.
- [Pure dependency model](issue-dependencies.prompt.md): `projectIssueGraph`, `validateDependencyChange`, `dependencyLinks`, `issueKey`, and canonical observation schema (`src/core/graph/dag.mjs`).
- Layer-0 `src/shared/github-repo.mjs`: repository origin parsing and same-repo comparison.

## Domain decisions

### Default native ports, settings, and local occupancy

- `createDependencyReadPorts({ cwd }, supplied)` builds native GitHub, authority, context, evidence, clock, owners, and settings ports; any caller-supplied port overrides the default, and all outside access goes through injected ports.
- Native `authority`: trusts the repository owner, collaborators with write permission (`push`, `maintain`, or `admin`), and any explicit `trust` list in `pdd.json` when present for the selected checkout.
- Native `settings` (restricting only new automatic starts; manual workflows without automatic context remain usable while stopped):
  - `enabled: false` maps to mode `off`; missing or malformed state or `enabled` flag is unavailable and fails closed; configured `off` stays `off`.
  - For `enabled: true`, preserve configured mode, activation, and cap; expose `capacityRuns` from saved `checkCapacity.runs` when present while retaining explicit `runs` separately (malformed snapshots fail closed; launcher owns calculation/refresh, intake owns occupancy enforcement).
  - Return `healthPaused: true` when saved health has `paused: true`; missing legacy health means no health hold.
- Local occupancy: preserve active `waiting`, `stuck`, and `question` run identity and allocation.
  - Ignore dead legacy `paused` run records under `<commonDir>/pdd/runs` once no active suite check holds the worktree (still recording their `runId` as seen so leftover `worktree-assignments` do not report `starting`), and never emit legacy `waiting: "runtime"` holds from those retired records.
  - A registered current worker with native `done` and positively valid, equal saved and observed session identities has completed its turn: return its run state with `occupied: false` without implying chat exit, run completion, or claim release.
  - Working, unconfirmed, mismatched, or unknown observations remain occupied; a stale saved `starting` state alone never overrides a positive current `done` observation; confirmed absence with ended/failed evidence keeps existing lifecycle treatment.

### Native snapshot reads and context

- Resolve an omitted repository via the repository resolver; explicit canonical `OWNER/REPO` works outside a checkout (empty `cwd` allowed). Read capture time via `clock.now({})` returning `{ iso }`.
- Read all pages of root open issues, their `blockedBy`/`blocking`, comments, and relevant native timeline history, plus recursively all linked prerequisite issues (even closed or cross-repo).
  - Also read pending intent prerequisites as cycle-validation context (proposals add no graph edge; expand each proposed blocker's reachable native prerequisites). Deduplicate by full identity and stable issue ID.
- Never equate a failed page, 404 private blocker, or unchanged open-list ETag with an empty edge list; read known relationships independently on every catch-up. A partial read returns `complete: false` and `warnings` while preserving known observations and supplying unknown placeholders for inaccessible links.
- Default native batch optimization for unclaimed root issues: read issue fields (including complete current GitHub Assignees, lossless native IDs, labels, complete comments, `blockedBy`, `blocking`, and cross-referenced open PR history) directly from GitHub.
  - Without a [saved snapshot](#saved-dependency-snapshot), reuse batched reads only within that snapshot; with one, matching change facts are current for review data only (never for a [safety read](#safety-reads)).
  - Validate every nested connection for completeness; if batching, any required field, or pagination is incomplete, fall back to REST for the affected root (failed required read marks snapshot incomplete).
  - Claimed issues retain full claim-history and owner reads; recursively linked and cross-repo issues retain full closure reads. Execution and its coverage apply to root-repo issues only (cross-repo issues are prerequisites whose native state decides).
  - Always recheck authority, required source inputs, occupancy, settings, and cap at their boundaries; caller-supplied GitHub ports keep their contract.
- Raw service ports (defaulting to `gh` argv calls against native dependency REST endpoints, never shell strings):
  - `github.page({ repository, kind, issue, cursor, purpose? })`: `kind` is `issues`, `comments`, `blockedBy`, `blocking`, or `timeline`; `issue` is `0` for repo issues; initial `cursor` is `""`; returns `{ items, next }` (`""` ends pagination) or `{ error, status }`.
  - `github.issue({ repository, issue, purpose? })`: returns raw GitHub issue JSON or `{ error, status }`.
  - Transport actual native GitHub Assignees as `assignees` on each normalized issue (missing/malformed/incomplete list is unknown, never `[]`). A PR reference or saved workflow alone must not become an execution hold or `running` execution for new selection; retain verified `executionClaim`/`runIds` provenance for own-claim start check and recovery.
- `context.read({ cwd, repository, inputs? })`: returns relevant requirement/source revision observations (`inputs`) and issue semantic conditions/execution holds.
  - Derive stable content revisions from substantive title/body and currently trusted requirement comments, excluding unchanged PDD markers, claims, sync, and review bookkeeping (never `updated_at` or whole-repo commits).
  - After parsing saved records, reread the union of their durable non-issue locators via `context.read({ cwd, repository, inputs })` (omitting `inputs` when empty; review link rows come from the pure model, not context reads).
  - Default source reads use actual bytes in a verified matching checkout, else the repository's default-branch content API (verified checkout/repo resolution may be reused within one context read; each file is still read fresh, and later context reads re-resolve).
  - Native comment rows read bodies from the [read session](#saved-dependency-snapshot) complete comment pages (absent means deleted/missing; only comments of unread issues take an extra GET).
  - Native context reads supplied inputs once at snapshot end with saved review rows; a caller-supplied context port keeps its first read with inputs.
  - Unavailable local-only plans or required sources stay missing (stale/pending); empty-cache recovery follows saved input locators, never a local cache or old packet.
- `evidence.read` (used by intake): uses the same locators and full-byte content revisions, reading only locators referenced by trusted requirements (including tracked repo paths matched in requirement text) or prior review inputs, bounding each source excerpt to 64 KiB, and matching a current snapshot input row for every examined item.
- Condition source facts and `executionClaim`/`runIds` come from the same native requirement/claim/run observations (unknown provenance is never a claim-only hold that pre-start may discard). The native coordinator supplies semantic conditions; this adapter never infers install/deploy from a PR merge.

### Conditional reads

- Native REST reads use `gh api --include`. With a `githubCache` port (`{ get(endpoint), set(endpoint, entry) }`, the [ETag cache](github-calls.prompt.md#etag-cache)), each GET with a saved entry sends `If-None-Match: ETAG`.
- A `304` reply (even though `gh` exits 1 while printing headers) is a live GitHub answer that does not count against quota: return the saved body and `next` link. A `200` reply with an ETag updates the cache; other non-2xx replies fail as before.
- Never send a saved ETag for a [full last page](github-calls.prompt.md#full-last-page) (`githubFullLastPage(endpoint, items, next)`) or an unparseable cached body: read it in full so a growing page of 100 comments or timeline events never misses item 101 across claim checks, history reads, or record-append scans.
- Launcher tick supplies its cache; other native callers (`pdd dependencies`, workflow start/continuation checks, `pdd graph`) default to the repository's ETag file when an Autopilot [call ledger](github-calls.prompt.md#ledger) exists in the state root.
  - Save the ETag file after each top-level read, owners read, record save, and evidence read; other repos and caller-supplied GitHub ports are unchanged.
- Floor guard: native reads for a repo with an Autopilot ledger initialize the [floor guard](github-calls.prompt.md#floor-guard) from native settings and machine ledgers when no `githubFloor` is supplied, sharing it across one read session and derived ports (including auto-start observations and direct snapshot reads; explicit guard overrides).
  - Every native GET and batch GraphQL read asks the guard first unless it is a [safety read](#safety-reads); a blocked read fails like an unavailable read (incomplete snapshot). Every reply feeds `observe`; writes never ask the guard.
- `commandGithubFloor({ cwd, repository }, ports)` returns the supplied `githubFloor`, else the guard from checkout `pdd.json` `autopilot.github` (default `1000`) and machine ledgers when Autopilot runs for the repo on this machine, else `null` (other repos or supplied GitHub ports).
- Call `purpose` tagging for the [call ledger](github-calls.prompt.md#ledger): owners claim reads (issue, timeline, comments of a claimed issue) and heartbeat reads/writes pass `purpose: 'claims'`; batch GraphQL passes `repository`.
  - Saved-snapshot issue-index and link-identity reads explicitly pass `purpose: 'dependencies'` (even with an injected runner); native transport defaults omitted `purpose` to `'dependencies'`; default native runner counts all calls via `nativeGithubCounter`.

### Saved dependency snapshot

- **Read session:** `createDependencyReadPorts` creates one per-process `dependencyReads` session for native ports (preserving any supplied one across forwarded ports).
  - It holds this process's issue list and issue reads, per-repo saved snapshots, complete comment bodies (`noteComments`, replacing prior comments on reread and clearing on invalidation), last-snapshot claims (`owners`), per-repo trust lookups, and a safety counter for readbacks.
- **Store:** `dependencySnapshotStore({ root, repository, fs })` persists `ROOT/github/H.snapshot.json` (same `H` as the [call ledger](github-calls.prompt.md#ledger), dir `0700`, file `0600`) atomically via temp file and rename under an exclusive per-repo file lock (brief retry when busy; refuse save without overwriting if lock unavailable).
  - Schema v1: `{ v: 1, repository, refreshedAt, list: { readAt, since, rows }, issues, invalid, pendingList? }` (`pendingList`: `{ at, rows }` from an incomplete incremental index read—never advances `list.readAt`/`list.since` or complete coverage). Wrong version or repo is ignored.
  - `rows` maps open issue numbers (excluding PRs) to rows including `nativeLinkVersion` (SHA-256 of JSON list of sorted unique full issue URLs in blocked-by then blocking order); `invalid` maps issue number to write time.
  - `issues` maps issue number to `{ version, observedAt, kinds: { comments, blockedBy, blocking, timeline }, raw?, partialTimeline? }`.
  - Merge on `save`: newer `refreshedAt` wins; on tie, newer list read wins (this save breaks ties), each issue keeps its newer observation, and observations older than `invalid` are dropped.
  - Keep the greatest `invalid` time per issue across both files (including across full-refresh periods) so a stale process never restores invalidated data. Evict oldest issue reads above 64 MiB or 10,000 issues; skip saving a list alone above 64 MiB.
  - Companion completion file: `completion` (`read`, `save`, `clear`) at `ROOT/github/H.completion.json` (`0600`). Lost/failed saves cost reads only. Defaults to the repo's store when an Autopilot ledger exists under `autopilotStateRoot` (else `$HOME/.local/state/pdd/autopilot`); `snapshotStore: null` disables it.
- **Change facts:** `issueRowVersion(row)` returns JSON `[updated_at, comments, state, issue_dependencies_summary]`, or `null` when `updated_at` is invalid (`null` is never reused).
  - Compare `nativeLinkVersion` (sorted full identities per direction separately) on every incremental catch-up, including known closed prerequisites, via batched GraphQL (zero counts in both directions on current open index need no query).
  - Fall back to complete REST link pages when batched connections are incomplete or unavailable (failure marks list incomplete); any identity change invalidates saved details even if counts and timestamps match.
  - Continue conditionally reading open index pages for row metadata outside `since`; deleted/transferred rows leave only at the 24-hour full refresh. Unchanged comments and history need no reread.
- **Issue list refresh:**

| Saved snapshot state | List read behavior |
|---|---|
| None, older than 24 h, or in the future | Full refresh: `state=open&per_page=100` all pages; `refreshedAt = now`; reuse zero saved issue reads |
| Current | Incremental: `state=all&sort=updated&direction=desc&since=W&per_page=100` all pages applied to saved rows (open replaces row, non-open leaves list, changed closed issue loses saved read) |
| Current, caller requests `savedList`, and this process wrote nothing | Reuse saved rows with zero list calls |

- `W` is the newest `updated_at` seen minus 5 minutes, never moving backward; all list reads use the ETag cache.
  - An incomplete list yields partial roots (incomplete scope) without advancing the watermark; with a prior complete list in the same full-refresh period, save those rows as `pendingList` and keep finished issue reads (next read starts from them with the old watermark; a complete list clears `pendingList`).
- **Issue reads, writes, and claims:** an issue read is current if read by this process after the list, or if its saved read matches current change facts, was observed after `refreshedAt`, and predates no write of this process or saved `invalid` time.
  - Closed same-repo issues outside the list reuse saved reads only between full refreshes; cross-repo issues are always read live.
  - Batch GraphQL covers only non-current open roots; snapshot end saves complete lists and full issue reads (partial issue reads are never saved).
  - Writes (comment append or new link) invalidate the issue before and after the write (live reread, drop from session list, record `invalid` time).
  - Claim scans inside a snapshot run through the session (recomputing claim expiry against current time) and populate session `owners` so tick and prepare avoid a second all-issue scan; a failed scan stays incomplete without falling back to a live all-issue scan. Batch history has PR refs only, so claim checks never use it from the store.

### Safety reads

Safety reads ALWAYS ask GitHub (a `304` is a live answer; skipping via `since`, change facts, or the snapshot store is forbidden) and NEVER consult the floor guard:

- Default `owners.read` outside a snapshot (claim checks before start, push, approve, park, open, yield, merge, and completion owner checks).
  - For multiple subjects, a live GraphQL label batch (groups of at most 25) may clear subjects with no `pdd:working` label only when each URL matches and its labels connection is complete and well-formed; any claimed, missing, malformed, paginated, or failed row falls back to the live per-issue winner check.
- The subject of `checkDependencyStart` (`live` read of issue, claim, labels, and links, bypassing floor guard and review-data batch).
- Heartbeat reads and readbacks for an own claim.
- Trust lookups (repository and collaborator reads, once per repository per process).
- Pre-write history and comment reads (including live pre-write history in `applyDependencyChanges`) and post-write readbacks of every comment append and new link.

### Repository-bound authority

- `authority.read({ repository, author })` returns `trusted`, `outsider`, or `unverified` from repository-bound GitHub owner and write-collaborator lookups, evaluated separately per record's actual repository and subject.
- Never apply checkout A's local `pdd.json` extra trust names to explicit repository B. Outside a matching checkout, trust only that repository's GitHub owner and write collaborators (`push`, `maintain`, `admin`); all other authors are `outsider`.
- Unresolved checkouts, failed/incomplete lookups, or unreadable local settings return `unverified` (never `trusted`); no login, setup, clone, or AI is allowed. Never treat a PDD marker as authority; preserve malformed/unsupported/edited trusted records as unresolved observations and derive `intact` from actual comment creation/edit evidence.

### Append-only reviews, impacts, and effect recovery

```mermaid
flowchart TD
  A["Saved pending intent"] --> B["Read current intent, inputs, and native graph"]
  B --> C{"Still accepted and fresh?"}
  C -->|No or unknown| P["Stay pending and keep present effects"]
  C -->|Yes| D{"Intended edge already present?"}
  D -->|Yes| O["Observe present edge"]
  D -->|No| H{"History safe and addition valid?"}
  H -->|Unknown| P
  H -->|Human removal or cycle| Q["Append question review without writing"]
  H -->|Valid| W["Add native blocker and read back"]
  W -->|Unclear reply| P
  W -->|Observed| O
  O --> N{"More intended additions?"}
  N -->|Yes| B
  N -->|No| F["Append confirmed continuation"]
```

- **Review & impact comments:**
  - `saveDependencyReview` appends a readable summary and plain edge reasons plus one disclosed JSON block marked `<!-- pdd-dependency-review:v1 -->` with envelope `{ schema_version: "pdd.dependency-review.v1", review: REVIEW }`.
  - Actual comment ID, authority, and `intact` come strictly from GitHub on read, never caller attestations. Reject foreign issue/review identity; `issue` is the canonical dependent issue URL.
  - Save `dependencies: []` for a checked empty result; questions make no edge additions; proposals with additions save `outcome: "pending"`, `effects: "pending"`, and full immutable analysis first (append failure returns pending/error with zero native writes).
  - `github.appendComment` returns a verified comment ID only after readback confirms that native ID and identical parsed versioned record; unresolved append/readback returns pending/error without blindly appending a duplicate intent (reconcile `analysis`/`base` from comments).
  - `saveDependencyImpact` uses the same append-only discipline with marker `pdd-dependency-impact:v1` and envelope `{ schema_version: "pdd.dependency-impact.v1", impact: IMPACT }` (omitting read metadata `id`/`trusted`/`intact`; normalized snapshots attach `host` from the actual GitHub comment location, never saved JSON).
- **Applying effects (`applyDependencyChanges`):**
  - Recovery reads snapshots via injected `snapshots.read({ cwd, repository, inputs })` (defaulting to `readDependencySnapshot`, `cwd` defaulting to `""`). Initial read omits `inputs` and discovers locators from saved comments; later reads pass nonempty non-issue rows (re-discovered after restart even on empty cache or missing checkout).
  - Read initial snapshot once, then reread current records, substantive input revisions, and reachable native graph before EACH absent edge write or retry via the pure model. Stop remaining additions on a superseded, edited, stale, or conflicting intent; keep present edges (never delete) and skip duplicates.
  - Human removal & cycle refusal: check before the first write (writing nothing if refused) and before each write. Refuse an absent blocker in model `removed` link facts, or if adding it closes a cycle; a human add-then-remove refuses only that link.
  - Also refuse when native history has `blocked_by_removed` naming that blocker (or an unknown blocker, refusing all absent additions; `blocking` removals affect other issues and refuse nothing).
  - On refusal, append one question review (`base` = intent ID; `analysis`, `issue`, `candidates`, and non-link inputs from intent; current link row; `dependencies: []`, `effects: "none"`, plain question naming refused links) using the admission guard.
  - Return `{ state: "question", added, warnings, questions, reviewId }` with warning `Human dependency change` or `Dependency cycle` (uncertain appends or unknown history reads stay pending for retry). Never remove edges automatically.
  - `github.addBlocker({ repository, issue, blockerId })` targets dependent repo/issue and serializes `blockerId` (decimal raw REST `id`, cross-repo included) as JSON integer `issue_id` without precision loss, rejecting invalid identities and never using issue number or GraphQL `node_id`.
  - Read back after each effect and before confirmation; a timeout with an observed native edge completes without duplicate add.
  - Automatic scan admission guard: invoke immediately before each native mutation and confirmation append (after slow validation), holding it across each single mutation request and releasing before readback; denied/unavailable guard leaves intent pending (already admitted effects may finish; manual calls without guard keep existing behavior).
  - Append confirmed complete continuation referencing its pending comment ID only after every intended effect is observed and the intent remains fresh. Concurrent post-write cycles remain visible and stop affected starts.

### Partial snapshot coverage and sort-context loading

- Fresh partial snapshots emit the pure model's explicit `coverage` and body-free `warnings`. A complete root index with usable native identities and title/body revisions establishes `scope` (retaining candidate revisions even when detail fails, with detail coverage `false`).
  - Continue reading comments and authority for every listed root even if a separate detail read fails.
- `reviewImpact` records only that an issue's current issue, authority, and comments were read (not that a review is unaffected). For each saved review revision deficit, require `reviewImpact` coverage on the changed row plus a trusted, intact, complete impact record naming the current revision and review ID.
  - Unread rows outside changed rows and the subject's prerequisite/input closure do not veto that review (their own nodes stay incomplete), while missing comment pages on changed rows or direct/transitive prerequisites block the affected subject.
- Scope `context` and `execution` failures per subject so unrelated locator failures do not defeat an unaffected subject. Mark each coverage bit `true` only after a complete successful read; never infer coverage for a legacy packet.
- Select sort-context loading from the original supplied ports before native adapter construction. A snapshot wrapper retains every native sort operation and extends issue-cache invalidation to sort issue and relationship updates, keeping caller-supplied GitHub ports free of extra native reads.

## Operations

Module: `src/issue-dependencies-github.mjs`

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `readDependencySnapshot` | `{ cwd?, repository?, inputs? }`, `ports?` | Normalized snapshot (`complete`, `warnings`, `coverage?`, `nodes`, `edges`, `inputs`, `reviews`, `impacts`) | `issueKey`, `dependencyLinks`, `githubEtagCache`, `githubFloorGuard`, `githubFullLastPage`, `nativeGithubCounter` | Partial snapshot |
| `saveDependencyReview` | `{ repository, issue, review }`, `ports?` | `{ reviewId }` or pending/error status | `issueKey` | Pending or error |
| `applyDependencyChanges` | `{ cwd?, repository, issue, reviewId }`, `ports?` | `{ state, added, warnings, questions?, reviewId? }` | `projectIssueGraph`, `validateDependencyChange`, `dependencyLinks`, `readDependencySnapshot`, `saveDependencyReview` | Pending |
| `saveDependencyImpact` | `{ repository, issue, impact }`, `ports?` | `{ impactId }` or pending/error status | `issueKey` | Pending or error |
| `createDependencyReadPorts` | `{ cwd? }`, `supplied?` | Native read ports bundle with shared `dependencyReads` session | `nativeGithubCounter`, `githubEtagCache`, `commandGithubFloor`, `dependencySnapshotStore` | Unavailable |
| `dependencySnapshotStore` | `{ root, repository, fs? }` | `{ file, read(), save(data), completion: { read, save, clear } }` | `githubStateRoot` | Lock refused |
| `issueRowVersion` | `row` (issue metadata) | JSON version string or `null` | — | None |
| `commandGithubFloor` | `{ cwd?, repository }`, `ports?` | Floor guard instance or `null` | `githubBudgetSettings`, `githubMachineEntries`, `githubFloorGuard`, `githubStateRoot` | None |
