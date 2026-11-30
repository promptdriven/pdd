# Autopilot claims, collaborator trust, and native backlog ordering

Provides deterministic origin pinning, O(1) collaborator trust filtering, atomic cross-machine issue claim leasing, local PID/token tick locking, and native GitHub GraphQL `blocked-by` and `bundle-with` ordering primitives for Autopilot. Every options object, API envelope, timeline/blocker node, error status, and sparse array index uses prototype-safe own-property checks.

## Dependencies

- Node built-ins: `node:child_process`, `node:crypto`, `node:fs`, `node:path`.
- Layer-0 repository parser: `src/shared/github-repo.mjs` (`githubOriginRepository`, `sameRepo`).
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `redactOutbound` and `redactJsonLine`.
- [GitHub calls](../cli/github-calls.prompt.md) — supplies `nativeGithubCounter`.

## Domain decisions

The rules below reference inputs passed to the exported repository, trust, claim, lock, and GraphQL ordering operations.

```mermaid
flowchart TD
    Claim["Post redacted claim comment and inspect paginated timeline"] --> Trust["Filter comments by O(1) collaborator trust"]
    Trust --> Epoch["Bind unbroken pdd:working epoch to Gen-0 or orphan Gen-1"]
    Epoch --> Ttl["Evaluate staleness and server-anchored skew against active leaseTtlMs"]
    Ttl --> Winner{"Caller holds lowest winning ID"}
    Winner -->|"Yes"| Hold["Claim active; heartbeats PATCH in place and release deletes label"]
    Winner -->|"No"| Lose["Delete only caller's own comment; leave pdd:working untouched"]
```

### Origin-pinned repository identity (`resolvePinnedRepo`)

- Read strictly from `git remote get-url origin` (`shell: false`), never calling `gh repo view` or `upstream`.
- Enforce printable ASCII (`0x21`–`0x7e`, blocking Unicode IDNA confusables/ignorables, controls, whitespace); reject `\`, `%`, `?`, `#`, `.`/`..` segments, and trailing `.git/`.
- Accept only exact case-insensitive GitHub prefixes (`https://github.com/`, `ssh://git@github.com/`, `git@github.com:`, rejecting credentials, empty `@`/`:@`, and explicit ports like `:443`/`:22`).
- Normalize prefix casing and one trailing `/`, delegate to `githubOriginRepository`, enforce GitHub owner (`1`–`39`) and repo (`1`–`100`, rejecting `.git` suffixes), and throw `origin_remote_unavailable` or `invalid_pinned_repo` fail-closed.

### O(1) collaborator trust (`isTrustedCollaborator`, `filterTrustedComments`)

- `isTrustedCollaborator` never throws: validate `owner`, `repo`, and strict `login` (no trimming, no `@` stripping, rejecting bots and path characters) before checking `trustedUsers`.
  - Reject non-array `trustedUsers` (including `null`) with zero API calls; short-circuit case-insensitive matches in validated `trustedUsers`.
- Otherwise call `GET repos/{owner}/{repo}/collaborators/{login}/permission` (omitting leading `/` for ledger attribution), require own-property `permission` in `admin`, `maintain`, `write` plus matching own-property `user.login`, and fail closed on `404`, non-2xx envelopes, API errors, or unknown permissions.
- `filterTrustedComments` fails closed on non-array input or non-object items, extracts own-property REST `user.login` or GraphQL `author.login` (stripping conflicting logins or malformed non-null sibling actor fields), caches checks per call by lowercased login, preserves original objects/order, and deduplicates `strippedAuthors` without synthetic logins.

### Cross-machine claim leases, heartbeats, and release

- Claims use label `pdd:working` plus a redacted comment ending in `<!-- pdd:claim {...} -->` serialized via `redactJsonLine` (`<`/`>` escaped as `\u003c`/`\u003e`) and prose sanitized via `redactOutbound` (neutralizing `<!--`/`-->`), failing closed on redaction fallbacks. Reject non-finite timestamps or `|t| > 8.64e15` with `invalid_time`.
- `parseClaimMarker` scans in O(N) via bounded 4-probe `lastIndexOf` plus fallback recovery (recovering trailing markers even when JSON holds raw prefixes).
  - Enforces own-property schema: positive `issueNumber`, `staleGaps` of at most `16` ordered ISO pairs, optional positive finite `leaseTtlMs`, and `supersedesCommentId` (`null` for `tc = 0`, `null` or ID for `1`, strict ID for `> 1`).
- `claimIssue`, `heartbeatClaim`, and `releaseClaim` default `trustedUsers` to `[]`, reject non-array `trustedUsers`, and filter paginated timeline/comments unconditionally (failing closed past `25` pages).
- **Epoch binding and persisted TTL:** An unbroken `pdd:working` epoch binds Gen-0 to `epoch.actor.login` and lowest numeric `BigInt` ID unless an earlier valid Gen-1 orphan takeover preceded a delayed Gen-0 comment.
  - Resolution evaluates each generation link, `orphanGen1` delayed-`gen0` checks (inheriting `epoch.actor`-authored `gen0`'s persisted `leaseTtlMs`), and final staleness strictly against the active claim's persisted `leaseTtlMs` (never overridden by unverified challengers or caller `leaseTtlMs`).
  - Pure orphan epochs or legacy records lacking `leaseTtlMs` fall back to caller `leaseTtlMs` (default `4h`).
- **Adaptive skew clamping:** `fSkew = min(5m, floor(ttl / 4))` and `zSkew = min(15m, max(fSkew, floor(ttl / 2)))` govern server-anchored timestamps, `staleGaps`, takeovers, and heartbeats:
  - Active resolution retains server `created_at`/`updated_at` when within `15m` of reader clock or consistent with epoch/record timestamps, and clamps missing-server future skews within `zSkew` to `nowMs` (failing closed past `zSkew`).
  - Active `staleGaps` bound end timestamps above verified `updated_at` (`srvU`) to `cGe = srvU` with `cap = min(ge, srvU + fSkew)` (dropping `gs > cGe`, or filtering `ge <= nowMs + zSkew` without `srvU`).
  - Takeovers bound orphan Gen-1 by `gen0.created_at` and retain `srvC` when within `15m` of `nowMs` or synced to active/orphan server timestamps.
  - When both sides are server-verified, takeovers compare reader-independent `(effMs, aClaimMs, aLastMs)` (clamping above `srv + fSkew` to `srv`, else `min(..., nowMs)` and `(claimedMs, lastSeenMs)`), requiring post-`aLastMs` timestamps after `released: true` or expiry/`staleGaps` (`cap - gs >= ttl`, tight `fSkew`/`0` if `cGe - gs < ttl`, `rawSrvC - rawActC <= cGe - aClaimMs + zSkew + fSkew`).
- Fresh claims set `staleGaps: []` and persist `leaseTtlMs`; losers delete only their own comment without touching `pdd:working`.
- `heartbeatClaim` verifies live ownership before `PATCH` (passing only explicit caller `leaseTtlMs`, allowing uncontested self-recovery, making zero `PATCH`es with `reason: "not-claimed"` or `"not-owner"` otherwise) and persists `active.leaseTtlMs` in one `PATCH`.
  - Derives monotonic `lastSeen` from server state (anchoring `lastSeen > srvU + fSkew(effTtl)` to `srvU` when verified, else falling back past `nowMs + effTtl`) and bounded `staleGaps` (at most `16`, sealing/pruning via `cGe - gs >= effTtl`).
- `releaseClaim` re-verifies live ownership via per-link persisted `leaseTtlMs` (making zero mutations with `reason: "not-claimed"` or `"not-owner"` otherwise), deletes `pdd:working`, and marks the owner's comment `released: true` with monotonic `lastSeen`.

### Local PID/token tick lock and GraphQL backlog ordering

- **Tick lock (`acquireLocalTickLock`, `releaseLocalTickLock`):** Validate `dirname(lockPath)` is a non-symlink directory; acquire rejects symlinks on `lockPath` and `.reclaim`, publishing `{pid, token, createdAt}` via `0600` temp file + `linkSync` (`O_CREAT | O_EXCL | O_NOFOLLOW` fallback).
  - Reclaim combines 3-state PID probe (`alive`, `dead`, `eperm`) with `ttlMs`, reclaiming corrupt, dead-PID, or expired locks under atomic `.reclaim` after verifying `(ino, dev, raw)`.
  - Release never throws, retries up to `4` times with `2ms` backoff on contention, verifies exact `(pid, token, ino, dev)`, and never touches foreign locks or symlinks.
- **`fetchBlockedBy`:** Query GA `Issue.blockedBy(first: 100)` with zero preview headers (attributing repo to `nativeGithubCounter`); fail closed (`blocked: true`) on invalid input, GraphQL/transport errors, missing/malformed nodes, `hasNextPage: true` (`truncated: true`), or any `OPEN` blocker.
- **`detectDependencyCycles` / `linkBlockedBy`:** Extract all matching key pairs from tuple/object edges (skipping all-omitted optional pairs in dual-key edges, failing closed on partial/null pairs, plus array `blockedBy`/`blocked_by`), throw `TypeError` on malformed input, and run iterative 3-color DFS returning sorted canonical cycles.
  - `linkBlockedBy` refuses invalid inputs, self-loops, and cycles across node IDs and issue numbers with zero GraphQL calls before GA `addBlockedBy`.
- **`resolveBundleClaim`:** Guard non-array `openIssues` against polluted iterators, skip bundled children while their parent is open, break mutual cycles by lowest issue number, and assign each shared open child to at most one open parent's `bundledChildren` (closed/missing parent falls back safely to standalone).

### Shared GitHub transport helpers

- `createGhApi({purpose?, env?, stateRoot?, timeout?, repository?})` and `unwrapEnvelope(res)` share canonical transport across Autopilot: `ghApi` paths omit leading `/`, default to `gh api --include` over stdin via `nativeGithubCounter`, and unwrap own-property `{status, ok, data, body}` envelopes or direct JSON (`ghGraphql` uses zero preview headers).
- Strip leading HTTP `1xx` interim blocks only when followed by another `HTTP/<ver> <3-digit>` status line, and fail closed when headers lack a CRLF/LF blank-line terminator (blocking truncated headers, truncated `1xx`, or `1xx`+JSON smuggling).

## Operations

Export `createGhApi`, `unwrapEnvelope`, `resolvePinnedRepo`, `isTrustedCollaborator`, `filterTrustedComments`, `claimIssue`, `heartbeatClaim`, `releaseClaim`, `acquireLocalTickLock`, `releaseLocalTickLock`, `fetchBlockedBy`, `detectDependencyCycles`, `linkBlockedBy`, and `resolveBundleClaim` from `src/autopilot/claims-and-trust.mjs`.

- `ClaimRecord`: `{v: 1, repository, issueNumber, coordinatorId, machine, claimedAt, lastSeen, staleGaps, leaseTtlMs?, labelEventId, takeoverCount, supersedesCommentId, released}`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `createGhApi` / `unwrapEnvelope` | `{purpose?, env?, stateRoot?, timeout?, repository?}` / `res` | `ghApi` function / unwrapped JSON | `nativeGithubCounter` | None |
| `resolvePinnedRepo` | `{cwd?, gitExec?}` | `{owner, repo, fullName}` | None | `origin_remote_unavailable`, `invalid_pinned_repo` |
| `isTrustedCollaborator` | `{owner, repo, login, trustedUsers?, ghApi?}` | Promise of `{trusted, permission, reason}` | `ghApi` | None |
| `filterTrustedComments` | `{owner, repo, comments?, trustedUsers?, ghApi?}` | Promise of `{trustedComments, strippedCount, strippedAuthors}` | `ghApi` | None |
| `claimIssue` | `{owner, repo, issueNumber, coordinatorId, machine, leaseTtlMs?, maxTakeovers?, now?, trustedUsers?, ghApi?}` (`leaseTtlMs` default `14400000`, `maxTakeovers` default `3`) | Promise of `{claimed, owner, labelEventId, commentId, takeoverCount, supersedesCommentId, claimRecord, reason}` | `redactOutbound`, `redactJsonLine`, `ghApi` | `invalid_time` |
| `heartbeatClaim` | `{owner, repo, commentId, claimRecord, leaseTtlMs?, now?, trustedUsers?, ghApi?}` | Promise of `{updated, commentId, owner, lastSeen, record, claimRecord, reason}` | `redactOutbound`, `redactJsonLine`, `ghApi` | `invalid_time` |
| `releaseClaim` | `{owner, repo, issueNumber, coordinatorId, labelEventId, commentId, leaseTtlMs?, now?, trustedUsers?, ghApi?}` | Promise of `{released, owner, labelEventId, commentId, reason}` | `redactOutbound`, `redactJsonLine`, `ghApi` | `invalid_time` |
| `acquireLocalTickLock` | `{lockPath, ttlMs?, now?, pid?, killFn?}` (`ttlMs` default `1800000`) | `{acquired, lockPath, pid, token, createdAt, ino, dev, holder?, reason}` | None | Symlink / directory error |
| `releaseLocalTickLock` | `handle`, `{now?, killFn?}` | `{released, reason}` | None | None |
| `fetchBlockedBy` | `{owner, repo, issueNumber, ghGraphql?}` | Promise of `{blocked, openBlockers, truncated, reason}` | `ghGraphql`, `nativeGithubCounter` | None |
| `detectDependencyCycles` | `edges` (default empty list) | `{hasCycle, cycles}` | None | `TypeError` |
| `linkBlockedBy` | `{owner, repo, issueId, blockingIssueId, issueNumber, blockingIssueNumber, existingEdges?, ghGraphql?}` | Promise of `{linked, issue?, blockingIssue?, reason, cycles?}` | `ghGraphql` | None |
| `resolveBundleClaim` | `{issueNumber, bundles?, openIssues?}` | `{skipAsBundledChild, parentIssue, bundledChildren}` | None | None |
