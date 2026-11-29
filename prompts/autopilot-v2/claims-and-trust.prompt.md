# Autopilot v2 claims, collaborator trust, and native backlog ordering

Own `src/autopilot/v2/claims-and-trust.mjs`: deterministic origin pinning, O(1) collaborator trust
filtering, atomic cross-machine issue claim leasing, local PID/token tick locking, and native
GitHub GraphQL `blocked-by` and `bundle-with` ordering primitives for Autopilot v2.

## Domain decisions

- **Origin-pinned repository identity (`resolvePinnedRepo`).** Reads strictly from `git remote get-url origin`
  (`shell: false`), never calling `gh repo view` or `upstream`. Enforces printable ASCII (`0x21..0x7e`,
  blocking Unicode IDNA confusables/ignorables, controls, and whitespace), rejects `\`, `%`, `?`, `#`, dot
  segments (`.`/`..`), and trailing `.git/`, and accepts only exact case-insensitive GitHub prefixes
  (`https://github.com/`, `ssh://git@github.com/`, `git@github.com:`, blocking credentials, empty `@`/`:@`,
  and explicit ports like `:443`/`:22`). Normalizes prefix casing and one trailing `/`, delegates to
  `githubOriginRepository`, enforces GitHub owner (`1..39`) and repo (`1..100`, rejecting `.git` suffixes),
  and throws coded errors fail-closed on missing or invalid `origin`.
- **O(1) collaborator trust and fork comment stripping.** `isTrustedCollaborator` never throws. It validates
  `owner`, `repo`, and strict `login` (no trimming, no `@` stripping, rejecting bots and path characters)
  before inspecting `trustedUsers`, rejects non-array `trustedUsers` (including `null`) with zero API calls,
  and short-circuits case-insensitive matches in validated `trustedUsers`. Otherwise it calls `GET
  repos/{owner}/{repo}/collaborators/{login}/permission` (omitting leading `/` for ledger attribution),
  verifies own-property `permission` in `{admin, maintain, write}` plus own-property `user.login` match, and
  fails closed on `404`, non-2xx envelopes, API errors, or unknown permissions using prototype-safe
  own-property and strict-equality checks. `filterTrustedComments` fails closed on non-array input or
  non-object items, extracts own-property REST `user.login` or GraphQL `author.login` (stripping conflicting
  logins or malformed non-null sibling actor fields), caches checks per call in a `Map` by lowercased login,
  preserves original trusted comment objects and order, and deduplicates `strippedAuthors` via a `Set`
  without synthetic logins.
- **Cross-machine claim lease, server-verified heartbeat, and verified release.** Claims use `pdd:working`
  plus a redacted comment ending with `<!-- pdd:claim {...} -->` serialized via `redactJsonLine` (`<`/`>`
  escaped as `\u003c`/`\u003e`) and prose sanitized via `redactOutbound` (neutralizing `<!--`/`-->`), failing
  closed on redaction fallbacks. Clock timestamps reject non-finite values or `|t| > 8.64e15` with
  `invalid_time`. `parseClaimMarker` scans in O(N) via bounded 4-probe `lastIndexOf` plus fallback recovery
  (recovering valid trailing markers even when JSON holds raw prefixes) and enforces own-property schema
  rules (`issueNumber > 0`, `staleGaps` of `<= 16` ordered ISO pairs, optional positive finite `leaseTtlMs`,
  and `supersedesCommentId`: `null` for `tc === 0`, `null` or ID for `1`, strict ID for `> 1`). `claimIssue`,
  `heartbeatClaim`, and `releaseClaim` default `trustedUsers` to `[]`, reject non-array `trustedUsers`, and
  unconditionally filter comments over paginated timeline/comments (failing closed past 25 pages). An
  unbroken `pdd:working` epoch binds Gen-0 to `epoch.actor.login` and lowest numeric ID (`BigInt`), unless an
  earlier valid Gen-1 orphan takeover preceded a delayed Gen-0 comment. Resolution evaluates each generation
  link, `orphanGen1` delayed-`gen0` checks (inheriting `epoch.actor`-authored `gen0`'s persisted `leaseTtlMs`),
  and final staleness strictly against the verified active claim's persisted `leaseTtlMs` (never overridden by
  unverified challenger/rejected comments or caller `leaseTtlMs`). Pure orphan epochs (`gen0` or `epoch.actor`
  absent, no persisted TTL on GitHub) and legacy records lacking `leaseTtlMs` fall back to caller
  `leaseTtlMs ?? 4h`, so pure orphans require a homogeneous fleet `leaseTtlMs`. Adaptive skew
  (`fSkew = min(5m, floor(ttl/4))`, `zSkew = min(15m, max(fSkew, floor(ttl/2)))`) governs server-anchored
  timestamp clamping, `staleGaps` normalization, takeovers, and heartbeats: active resolution retains server
  `created_at`/`updated_at` whenever within `15m` of reader clock or consistent with epoch/record timestamps,
  clamps missing-server future skews within `zSkew` to `nowMs` (failing closed beyond `zSkew`), and bounds
  `staleGaps` end timestamps above verified `updated_at` (`srvU`) to server ceiling `cGe = srvU` with
  `cap = min(ge, srvU + fSkew)` (dropping `gs > cGe`, or filtering `ge <= nowMs + zSkew` without `srvU`).
  Takeovers bound orphan Gen-1 by `gen0.created_at`, retain `srvC` when within `15m` of `nowMs` or synced to
  active/orphan server timestamps, and when both `srvC` and active `(srvC, srvU)` (or orphan epoch) are verified,
  compare reader-independent server-anchored `(effMs, aClaimMs, aLastMs)` (clamping `> srv + fSkew` to `srv`, else
  `min(..., nowMs)` and `(claimedMs, lastSeenMs)`), requiring post-`aLastMs` timestamps after `released: true`, or
  direct expiry / `staleGaps` (`cap - gs >= ttl`, `zSkew` vs tight `fSkew`/`0` if `cGe - gs < ttl`, `rawSrvC - rawActC <= cGe - aClaimMs + zSkew + fSkew`). Fresh claims set `staleGaps: []` and
  persist `leaseTtlMs`. `heartbeatClaim` verifies live ownership before `PATCH` (passing only explicit caller
  `leaseTtlMs`, allowing uncontested self-recovery, refusing non-owners with 0 `PATCH`es), derives monotonic
  `lastSeen` from server state (anchoring stored `lastSeen > srvU + fSkew(effTtl)` to `srvU` when `srvU` is
  verified, else falling back to `lastSeenMs` past `nowMs + effTtl`) and bounded `staleGaps` (`<= 16`, sealing
  or pruning carried gaps via `cGe - gs >= effTtl` with verified `srvU`), persists `active.leaseTtlMs`, and runs
  one `PATCH`. Losers delete only their own comment. `releaseClaim` re-verifies live ownership via per-link
  persisted `leaseTtlMs`, deletes `pdd:working`, and marks the owner's comment `released: true` with monotonic `lastSeen`.
- **Local PID/token tick lock.** Both `acquireLocalTickLock` and `releaseLocalTickLock` validate that
  `dirname(lockPath)` is a non-symlink directory before touching lock files. Acquire rejects symlinks on
  `lockPath` and `${lockPath}.reclaim`, publishing `{ pid, token, createdAt }` atomically via a private
  `0600` temp file plus `linkSync` (`O_CREAT | O_EXCL | O_NOFOLLOW` fallback). Stale detection combines
  3-state PID probing (`alive`, `dead`, `eperm`) with `ttlMs`, reclaiming corrupt, dead-PID, or expired locks
  under an atomically published `.reclaim` guard after verifying `(ino, dev, raw)`. `releaseLocalTickLock`
  never throws, retries the guard up to 4 times with a brief guarded `2ms` backoff yield on contention,
  verifies exact `(pid, token, ino, dev)`, and leaves foreign locks or symlinks untouched.
- **Native GraphQL `blocked-by`, cycle guard, bundle coordination, and prototype safety.** Every exported
  options object, claim-record builder input, HTTP/GraphQL envelope, timeline/comment/blocker node, error
  code/status, and sparse array index uses `Object.hasOwn` (immune to `Object.prototype` pollution). `fetchBlockedBy` queries GA
  `Issue.blockedBy(first: 100)` with zero preview headers (forwarding repository attribution to
  `nativeGithubCounter`) and fails closed (`blocked: true`) on invalid input, GraphQL/transport errors,
  missing or malformed nodes, `hasNextPage === true` (`truncated: true`), or any `OPEN` blocker.
  `detectDependencyCycles` extracts all matching key pairs from tuple or object edges (skipping
  all-`undefined` optional pairs in dual-key edges while failing closed on partial or null malformed pairs,
  plus array `blockedBy`/`blocked_by`), throws `TypeError` on malformed input, and runs iterative 3-color DFS
  returning globally sorted canonical cycles. `linkBlockedBy` refuses invalid inputs, self-loops, and cycles
  across node IDs and issue numbers with zero GraphQL calls before calling GA `addBlockedBy`.
  `resolveBundleClaim` guards non-array `openIssues` against polluted `Object.prototype[Symbol.iterator]`,
  skips a bundled child while its parent is open, breaks mutual cycles by lowest issue number, and assigns
  each shared open child to at most one open parent's `bundledChildren`.

| Operation | Guard / invariant | Failure or contention outcome |
|---|---|---|
| `resolvePinnedRepo` | `origin` only + printable-ASCII exact prefix | Throws `origin_remote_unavailable` or `invalid_pinned_repo` |
| `isTrustedCollaborator` | Strict login + array `trustedUsers` + O(1) REST | Never throws; returns `{ trusted: false, permission, reason }` |
| `filterTrustedComments` | Per-call cache + own-prop actor conflict check | Strips untrusted/malformed/conflicting comments fail-closed |
| `claimIssue` | Unconditional trust + server-bound `staleGaps` + `min(id)` | Loser deletes own comment only; `pdd:working` untouched |
| `heartbeatClaim` / `releaseClaim` | Live ownership verify + monotonic server `staleGaps` | Non-owner makes zero mutations (`not-owner` / `not-claimed`) |
| `acquireLocalTickLock` / `releaseLocalTickLock` | `dirname` + `O_NOFOLLOW` + atomic `.reclaim` + 4x retry | Symlink throws on acquire; release never throws or unlinks foreign lock |
| `fetchBlockedBy` / `linkBlockedBy` | Zero preview headers + multi-key cycle guard + `Object.hasOwn` | Fails closed (`blocked: true` / `linked: false`) on any ambiguity |
| `resolveBundleClaim` | Single open parent ownership + min-ID cycle break | Closed/missing parent falls back safely to standalone claim |

## Public contract

- Canonical ports & exported transport helpers: `ghApi({ method, path, endpoint, body?, repository? }) -> Promise<unknown>` (paths omit leading `/`; strips leading HTTP `1xx` interim response blocks only when followed by another `HTTP/<ver> <3-digit>` status line and fails closed on HTTP replies lacking a `\r?\n\r?\n` header terminator so truncated headers, truncated `1xx`, or `1xx`+JSON smuggling fail closed; unwraps own-property `{ status, ok, data, body }` envelopes or direct JSON, defaulting to `gh api --include` over stdin via `nativeGithubCounter`) and `ghGraphql({ query, variables }) -> Promise<{ data?: open object, errors?: array }>` (zero preview headers); exported `createGhApi({ purpose?, env?, stateRoot?, timeout?, repository? } = {}) -> ghApi` and `unwrapEnvelope(res) -> unknown` share this exact transport across sibling v2 modules.
- Claim record shape (`ClaimRecord`): `{ v: 1, repository: string, issueNumber: number, coordinatorId: string, machine: string, claimedAt: string, lastSeen: string, staleGaps: Array<[string, string]>, leaseTtlMs?: number, labelEventId: string, takeoverCount: number, supersedesCommentId: string|null, released: boolean }`.
- `resolvePinnedRepo({ cwd = process.cwd(), gitExec } = {}) -> { owner: string, repo: string, fullName: string }`
- `isTrustedCollaborator({ owner, repo, login, trustedUsers = [], ghApi } = {}) -> Promise<{ trusted: boolean, permission: string|null, reason: string }>`
- `filterTrustedComments({ owner, repo, comments = [], trustedUsers = [], ghApi } = {}) -> Promise<{ trustedComments: array, strippedCount: number, strippedAuthors: string[] }>`
- `claimIssue({ owner, repo, issueNumber, coordinatorId, machine, leaseTtlMs = 14400000, maxTakeovers = 3, now = Date.now, trustedUsers = [], ghApi } = {}) -> Promise<{ claimed: boolean, owner: string|null, labelEventId: string|number|null, commentId: string|number|null, takeoverCount: number, supersedesCommentId: string|null, claimRecord: ClaimRecord|null, reason: string }>`
- `heartbeatClaim({ owner, repo, commentId, claimRecord, leaseTtlMs?, now = Date.now, trustedUsers = [], ghApi } = {}) -> Promise<{ updated: boolean, commentId: string|number, owner: string|null, lastSeen: string|null, record: ClaimRecord|null, claimRecord: ClaimRecord|null, reason: string }>`
- `releaseClaim({ owner, repo, issueNumber, coordinatorId, labelEventId, commentId, leaseTtlMs?, now = Date.now, trustedUsers = [], ghApi } = {}) -> Promise<{ released: boolean, owner: string|null, labelEventId: string|number|null, commentId: string|number|null, reason: string }>`
- `acquireLocalTickLock({ lockPath, ttlMs = 1800000, now = Date.now, pid = process.pid, killFn } = {}) -> { acquired: boolean, lockPath: string, pid: number|null, token: string|null, createdAt: number|null, ino: number|null, dev: number|null, holder?: { pid: number, token: string, createdAt: number }|null, reason: string }`
- `releaseLocalTickLock(handle, { now = Date.now, killFn } = {}) -> { released: boolean, reason: string }`
- `fetchBlockedBy({ owner, repo, issueNumber, ghGraphql } = {}) -> Promise<{ blocked: boolean, openBlockers: Array<{ id: string, number: number, state: 'OPEN' }>, truncated: boolean, reason: string }>`
- `detectDependencyCycles(edges = []) -> { hasCycle: boolean, cycles: Array<Array<number|string>> }`
- `linkBlockedBy({ owner, repo, issueId, blockingIssueId, issueNumber, blockingIssueNumber, existingEdges = [], ghGraphql } = {}) -> Promise<{ linked: boolean, issue?: { id: string, number?: number }, blockingIssue?: { id: string, number?: number }, reason: string, cycles?: Array<Array<number|string>> }>`
- `resolveBundleClaim({ issueNumber, bundles = [], openIssues = [] } = {}) -> { skipAsBundledChild: boolean, parentIssue: number|null, bundledChildren: number[] }`

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:path`.
- Layer-0 repository parser: `src/shared/github-repo.mjs` (`githubOriginRepository`, `sameRepo`).
- [Autopilot v2 outbound secret redaction](./secret-redaction.prompt.md)
- [GitHub calls](../cli/github-calls.prompt.md)
