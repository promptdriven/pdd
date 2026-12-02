# Autopilot post-merge circuit breaker

Detects post-merge production regressions deterministically with zero LLM calls and zero English-sentiment regexes. Atomically persists forced `observe` mode in a lock-safe, fail-closed per-repository breaker store that unconditionally clears sticky `auto` state.

## Dependencies

- Node built-ins: `node:fs`, `node:path`.
- Layer-0 shared primitives: `src/shared/atomic-fs.mjs`, `src/shared/state-dir.mjs`, `src/shared/file-lock.mjs`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `redactOutbound` and `redactJsonLine`.

## Domain decisions

The rules below reference options on `checkPostMergeHealth`, `tripCircuitBreaker`, `readBreakerState`, and `clearBreakerState`. All health inputs accept both camelCase and snake_case GitHub REST fields.

```mermaid
flowchart TD
    Start["Inspect watchedMerges"] --> HasWatched{"Non-empty watchedMerges array"}
    HasWatched -->|"No"| Ok["Return inactive untripped"]
    HasWatched -->|"Yes"| Ci{"Green-to-red base CI transition on or after merge"}
    Ci -->|"Yes"| TripCi["Trip base-ci-red"]
    Ci -->|"No"| Rev{"Commit reverts watched SHA or PR"}
    Rev -->|"Yes"| TripRev["Trip revert-detected"]
    Rev -->|"No"| Reopen{"Open reopened issues meet threshold"}
    Reopen -->|"Yes"| TripRe["Trip reopened-issues"]
    Reopen -->|"No"| Ok
```

### Deterministic health detection (`checkPostMergeHealth`)

- Validate `reopenThreshold` (default `2`) as a positive safe integer, throwing `RangeError` otherwise; return `{tripped: false, trigger: null, evidence: null}` when `watchedMerges` is absent, non-array, or empty.
- Evaluate triggers in exact top-to-bottom priority order:

| Priority | Trigger | Detection rule | Evidence fields |
|---:|---|---|---|
| 1 | `base-ci-red` | Group completed green/red `baseCiRuns` by workflow and sort chronologically (timestamp, run number/ID, input order). Trip only when latest completed run is red, an earlier green baseline exists for that workflow (ignoring pre-existing red branches), and the first post-green red run matches a watched merge SHA or occurred at or after the earliest watched merge timestamp. | Workflow, failing run, green baseline SHAs |
| 2 | `revert-detected` | Match structured `revertedSha`/`reverted_sha`, `revertedPrNumber`/`reverted_pr_number`/`revertedPr`, exact git revert trailers (`This reverts commit` / `This reverts merge commit` + hex), or exact GitHub `Revert ... (#<pr>)` headers across top-level fields and nested `commit.message` against watched merge SHAs/PRs (ignoring self-matches on the same SHA). | Commit SHA, reverted target, `matchedBy` |
| 3 | `reopened-issues` | Count deduplicated open positive-integer `reopenedIssues` (reading `number` or `issueNumber`, never DB `id`; open when trimmed lowercased `state` is `"open"` or omitted) against `reopenThreshold`. | Threshold, count, matched issue numbers |

- **Watched-issue filtering for `reopened-issues`:** When `watchedMerges` has plain objects, inspect own lists (`closedIssues`, `closed_issues`, `issues`, `issueNumbers`, `issue_numbers`) and own positive-integer scalars (`issueNumber`, `issue`).
  - Lists activate the filter when empty `[]` or containing at least one positive integer; all-malformed non-empty arrays fail closed without activating an empty filter.
  - If any watched merge activates the filter, count only reopened issues matching `watchedIssues` (preserving mixed-schema filtering and preventing explicit `closedIssues: []` from false-tripping).
  - If valid `watchedMerges` exist and no filter activates (safely ignoring malformed non-array, non-positive, or all-malformed fields), count all deduplicated open positive-integer `reopenedIssues` directly.

### Safe persistence, lock contention, and fail-closed reads

- Validate non-empty control-free `repoKey` and optional `stateRoot`. Store breaker state at `<stateRoot or autopilotStateRoot()>/breaker/<shortHash(lowercased repoKey)>.breaker.json` (20-hex hash, eliminating path traversal).
- Enforce `assertSafePrivateDir` and `isPathAtOrInside` on writes; refuse symlinks or non-regular files on both main state and `.trip` contention latch files.
- **`tripCircuitBreaker`:** Redact `reason` via `redactOutbound` and `evidence` via `redactJsonLine`, acquire `acquireRunLock` with bounded retries, and write `{active: true, forcedMode: "observe", stickyAuto: false, ...}` atomically via `writeAtomicPrivate`.
  - If the lock remains contended, atomically write both the `.trip` contention latch and main state (`lockContended: true`) so no regression trip is ever dropped.
- **`readBreakerState`:** Return inactive default when absent; fail closed (`active: true`, `forcedMode: "observe"`, `reason: "corrupt-breaker-state"`) on symlinks, unreadable files, malformed JSON, or invalid/tampered schemas (including `stickyAuto: true` or `mode: "auto"`). Reconcile any `.trip` latch whose `trippedAt` is at or after `clearedAt`.
- **`clearBreakerState`:** Regardless of prior active, sticky-`auto`, corrupt, or absent state, atomically write `{active: false, forcedMode: "observe", stickyAuto: false, clearedAt}` and delete a `.trip` latch only if its `trippedAt` is at or before `clearTimeMs` so concurrent newer trips survive.

## Operations

Export `checkPostMergeHealth`, `tripCircuitBreaker`, `readBreakerState`, and `clearBreakerState` from `src/autopilot/post-merge-breaker.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `checkPostMergeHealth` | `{baseCiRuns?, recentCommits?, reopenedIssues?, watchedMerges?, reopenThreshold?}` (default `2`) | `{tripped, trigger, evidence}` (`trigger`: `null`, `"base-ci-red"`, `"revert-detected"`, or `"reopened-issues"`) | None | `RangeError` |
| `tripCircuitBreaker` | `{stateRoot?, repoKey, reason?, evidence?, now?, fs?}` (`now` default `Date.now`) | `BreakerState` + `{active: true, forcedMode: "observe", statePath, lockContended}` | `redactOutbound`, `redactJsonLine`, `acquireRunLock`, `writeAtomicPrivate` | None |
| `readBreakerState` | `{stateRoot?, repoKey, fs?}` | `BreakerState` | None | None |
| `clearBreakerState` | `{stateRoot?, repoKey, now?, fs?}` (`now` default `Date.now`) | `BreakerState` + `{active: false, forcedMode: "observe", statePath}` | `writeAtomicPrivate` | None |

### `BreakerState` fields

| Field | Type | Description |
|---|---|---|
| `active` | boolean | Whether the circuit breaker is currently tripped. |
| `forcedMode` | `"observe"` or `null` | Forced safe mode while active or after clearing. |
| `stickyAuto` | `false` | Always `false`; persisted `true` triggers corrupt fail-closed. |
| `reason` | text or `null` | Redacted trip reason. |
| `evidence` | record or `null` | Redacted regression evidence payload. |
| `trippedAt` | ISO text or `null` | Timestamp when tripped. |
| `clearedAt` | ISO text or `null` | Timestamp when cleared. |
