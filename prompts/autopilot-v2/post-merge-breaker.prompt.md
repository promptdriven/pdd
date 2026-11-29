# Autopilot v2 post-merge circuit breaker

Own `src/autopilot/v2/post-merge-breaker.mjs`. It detects post-merge production
regressions deterministically with zero LLM calls and zero English-sentiment
regexes, and atomically persists forced `observe` mode under a lock-safe,
corrupt-state-fail-closed per-repository breaker store that unconditionally
clears sticky `auto` state.

## Domain decisions

- **Zero-LLM deterministic health detection (`checkPostMergeHealth`).** Rejects
  invalid `reopenThreshold` (must be positive safe integer, default `2`) with
  `RangeError`. Returns inactive when `watchedMerges` is empty or non-array.
  Accepts standard camelCase and snake_case GitHub REST fields on `baseCiRuns`,
  `watchedMerges`, `recentCommits`, and `reopenedIssues`. Evaluates three
  deterministic triggers in priority order:
  1. `base-ci-red`: groups completed green/red `baseCiRuns` by workflow, sorts
     chronologically (timestamp, then run number/ID, then input order), and
     trips only when the latest completed run is red, an earlier green baseline
     exists for that workflow (preventing false trips on pre-existing red
     branches), and the first post-green red transition run matches a watched
     merge SHA or occurred at or after the earliest watched merge timestamp.
  2. `revert-detected`: matches structured `revertedSha`/`reverted_sha` or
     `revertedPrNumber`/`reverted_pr_number`/`revertedPr`, exact git revert
     trailers (`This reverts (?:merge )?commit <hex>`), or exact GitHub Revert
     headers (`^Revert ... (#<pr>)`) across top-level commit fields and nested
     GitHub REST `commit.message` against watched merge SHAs/PRs, ignoring
     self-matches on the same commit SHA.
  3. `reopened-issues`: when `watchedMerges` contains at least one plain-object
     merge entry, checks whether any watched merge explicitly declares an own
     array closed-issue list (`closedIssues`, `closed_issues`, `issues`,
     `issueNumbers`, `issue_numbers` — activating the filter when empty `[]` or
     containing `>= 1` valid positive integer, while non-empty all-malformed
     arrays such as `[0, -1, 'x']` fail closed without activating an empty
     filter) or an own positive-integer scalar issue field (`issueNumber`,
     `issue`). When at least one watched merge activates the filter, only
     deduplicated open positive-integer `reopenedIssues` matching
     `watchedIssues` are counted (preserving mixed-schema `watchedMerges`
     filtering and preventing explicit `closedIssues: []` from false-tripping).
     When `watchedMerges` has valid entries and no filter activates (ignoring
     malformed non-array, non-positive, or all-malformed arrays safely without
     crashing or disarming the breaker), counts deduplicated open
     positive-integer `reopenedIssues` directly against `reopenThreshold`. Reads
     reopened issue objects by `number` or `issueNumber` only (never falling
     back to GitHub DB `id`) and checks open state via trimmed case-insensitive
     `lowerStr(state) === 'open'` (or omitted `state`), while empty or non-array
     `watchedMerges` continues to return untripped.
- **Safe per-repository persistence paths.** Validates `repoKey` (non-empty,
  control-free string) and optional `stateRoot`, hashes lowercased `repoKey`
  via `shortHash` (20 hex chars, eliminating path traversal) under
  `<stateRoot|autopilotStateRoot()>/v2-breaker/<hash>.breaker.json`, enforces
  `assertSafePrivateDir` and `isPathAtOrInside` on writes, and refuses symlinks
  or non-regular files on state and `.trip` latch files.
- **Lock-contended durability and fail-closed reads.** `tripCircuitBreaker`
  redacts `reason` via `redactOutbound` and `evidence` via `redactJsonLine`,
  attempts `acquireRunLock` with bounded retries, and atomically writes the
  `forcedMode: 'observe', stickyAuto: false` record via `writeAtomicPrivate`.
  If the lock remains contended, it writes both the `.trip` contention latch
  and main state atomically (`lockContended: true`) so a trip is never dropped.
  `readBreakerState` returns an inactive default when absent, fails closed
  (`active: true`, `forcedMode: 'observe'`, `reason: 'corrupt-breaker-state'`)
  on symlinks, unreadable files, malformed JSON, or invalid/tampered schemas
  (including `stickyAuto: true` or `mode: 'auto'`), and reconciles `.trip`
  latches whose `trippedAt >= clearedAt`.
- **Unconditional sticky-`auto` clear (`clearBreakerState`).** Regardless of
  prior active, sticky-`auto`, corrupt, or absent state, atomically persists
  `{ active: false, forcedMode: 'observe', stickyAuto: false, clearedAt }` and
  removes any `.trip` latch only when its `trippedAt <= clearTimeMs` so a newer
  concurrent trip is never erased.

| Operation / trigger | Guard / invariant | Observable outcome |
|---|---|---|
| `base-ci-red` | Chronological green -> red on/after watched merge | Trips with workflow, failing run, and green baseline SHAs |
| `revert-detected` | Structured fields, git trailer, or GitHub `Revert` header | Trips with commit SHA, reverted target, and `matchedBy` |
| `reopened-issues` | Deduplicated open `reopenedIssues` (filtered if watched issues declared) `>= reopenThreshold` | Trips with threshold, count, and matched issue numbers |
| `tripCircuitBreaker` | Private dir + symlink guard + `.trip` lock-contention latch | Persists `active: true, forcedMode: 'observe'`; never drops trip |
| `readBreakerState` / `clearBreakerState` | Schema validation + latch reconciliation + sticky-`auto` clear | Corrupt fails closed; clear always writes `forcedMode: 'observe'` |

## Public contract

- Health trigger (`BreakerTrigger`): `null | 'base-ci-red' | 'revert-detected' | 'reopened-issues'`.
- Breaker state (`BreakerState`): `{ active: boolean, forcedMode: null|'observe', stickyAuto: false, reason: string|null, evidence: open object|null, trippedAt: string|null, clearedAt: string|null }`.
- `checkPostMergeHealth({ baseCiRuns?, recentCommits?, reopenedIssues?, watchedMerges?, reopenThreshold = 2 } = {}) -> { tripped: boolean, trigger: BreakerTrigger, evidence: open object|null }`
- `tripCircuitBreaker({ stateRoot?, repoKey, reason?, evidence?, now = Date.now, fs? } = {}) -> BreakerState & { active: true, forcedMode: 'observe', statePath: string, lockContended: boolean }`
- `readBreakerState({ stateRoot?, repoKey, fs? } = {}) -> BreakerState`
- `clearBreakerState({ stateRoot?, repoKey, now = Date.now, fs? } = {}) -> BreakerState & { active: false, forcedMode: 'observe', statePath: string }`

## Dependencies

- Node built-ins: `node:fs`, `node:path`.
- Layer-0 shared primitives: `src/shared/atomic-fs.mjs`, `src/shared/state-dir.mjs`, `src/shared/file-lock.mjs`.
- [Autopilot v2 outbound secret redaction](./secret-redaction.prompt.md)
