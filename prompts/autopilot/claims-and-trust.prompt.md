# Autopilot claims, collaborator trust, ETag caching, and native backlog ordering

Own `src/autopilot/claims-and-trust.mjs`. It provides origin-pinned GitHub repo resolution, an ETag/304-aware GitHub REST/GraphQL client, O(1) collaborator trust and untrusted-comment stripping, atomic PID/token local tick locking, and native GitHub GraphQL `blocked-by` and bundle ordering primitives. (Drops the over-engineered GitHub comment-lease state machine in favor of atomic local locks + open-PR and label checks.)

## Domain decisions

- **Origin-pinned repository identity (`resolvePinnedRepo`).** Reads strictly from `git remote get-url origin` (`shell: false`), allowing only printable ASCII GitHub URLs (`https://github.com/`, `ssh://git@github.com/`, `git@github.com:`), rejecting path traversal, query/fragment chars, and trailing `.git/`.
- **ETag / 304 Not Modified incremental GitHub API (`createGhApi`).** Uses `gh api --include` with PDD's GitHub call counter. For GET requests with `useEtag: true` (or when cached ETag exists in `<stateRoot>/etag-cache/`), sends `If-None-Match: <etag>`, returns `{ status: 304, notModified: true, data: cachedData, etag }` on HTTP 304 without consuming rate-limit quota, and updates cached `{ etag, data }` on HTTP 200. `unwrapEnvelope` returns parsed data for 2xx and cached data for 304, throwing on non-2xx/304 errors.
- **Collaborator-only public-repo write guard (`isTrustedCollaborator`, `filterTrustedComments`).** Anyone may file an issue for safe read-only reading (quarantined in `issue.json`); only repo collaborators (`admin`, `maintain`, `write`) or explicit `trustedUsers` pass `isTrustedCollaborator` to approve bounce-backs, trigger coding on public repos, or unlock opt-in deeper read-only context. Never throws; caches per-call lookups in a `Map`.
- **Atomic local tick lock (`acquireLocalTickLock`, `releaseLocalTickLock`).** Uses exclusive temp-file + hardlink publication with `O_NOFOLLOW`, PID liveness probing, TTL staleness detection, and owner-verified release. Rejects symlink directories/files fail-closed.
- **Native GitHub `blocked-by` & cycle check (`fetchBlockedBy`, `detectDependencyCycles`, `linkBlockedBy`, `resolveBundleClaim`).** Fails closed on truncated GraphQL pages or malformed nodes, detects directed cycles canonically before linking, and skips open bundled children cleanly while their parent is open.

## Public contract

- Exports `createGhApi`, `unwrapEnvelope`, `resolvePinnedRepo`, `isTrustedCollaborator`, `filterTrustedComments`, `acquireLocalTickLock`, `releaseLocalTickLock`, `fetchBlockedBy`, `detectDependencyCycles`, `linkBlockedBy`, and `resolveBundleClaim`.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md) for safe diagnostics.
