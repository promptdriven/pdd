# Autopilot merge and protected-path gate

Own `src/autopilot/merge-and-protected-gate.mjs`. It matches protected
repository paths fail-closed, evaluates deterministic pre-merge safety rules
with `observe` as the default mode and protected-path holds even in `auto`, and
executes live GitHub PR verification, single failed-shard flake reruns, GA
merge-queue enqueueing, or SHA-pinned allowed-method merges without ever
enabling auto-merge.

## Domain decisions

- **Protected-path matching (`matchProtectedPaths`).** Unions
  `IMMUTABLE_PROTECTED_PATHS` with `customProtectedPaths`, failing closed
  (`protected: true`) on non-array inputs, non-string or empty/whitespace-only
  entries, control bytes, double quotes (`"` as `<invalid-path>`), drive
  prefixes, `..` traversal, or unbalanced `[`..`]`/`{`..`}` globs. Normalizes
  `\` to `/` (preserving Windows `.github\workflows\ci.yml` and `..\` guards),
  collapses slashes, strips leading `./` and `/`, converts trailing-`/` patterns
  to `/**`, and when an entry contains `\`, also matches its slash-collapsed
  raw-backslash POSIX path so literal-`\` POSIX filenames (e.g.
  `config/prod/db\override.json`) still hit single-`*` custom globs via
  case-insensitive, dotfile-safe `path.posix.matchesGlob` (incl. dotfiles & dirs).
- **Strict eight-step evaluation precedence (`evaluateMergeGate`).** Uses
  `Object.hasOwn` lookups and redacts every returned `reason` via
  `redactOutbound`. Step 1 validates 40-hex `verifiedHeadSha`, open non-merged
  non-draft `pull`, exact `pull.base.ref === baseBranch`, `sameRepo` match on
  `pull.base.repo.full_name`, exact `pull.head.sha`, and no merge conflict. Step
  2 validates SHA-bound `receipts.verify` (via `verifyReceiptMatchesHead` plus
  defensive `passed === true && reviewBeforeExecRequired !== true`),
  `receipts.breakIt`, and `receipts.review` (when defined, `verdict` must equal
  `'PASS'`, `must_fix`/`mustFix` must be empty arrays, and `advisory` must be an
  array with `<= 7` combined findings; requires `crossFamily === true` in `auto`
  while allowing `crossFamily: false` in `observe`). Step 3 requires `unresolvedThreads` to resolve to `0`—accepting
  either a non-negative safe integer or an array of thread entries (counting any
  non-plain-object entry or entry where `isResolved !== true` as unresolved),
  while failing closed as `unknown-unresolved-threads` on all other values
  (`undefined`, `null`, negative/non-integer numbers, objects, strings,
  booleans). Step 4 holds on active or malformed `breakerActive` (`held-breaker`). Step 5
  holds on any protected-path match (`held-protected`, enforced even in `auto`).
  Step 6 holds when `config.mode` is omitted or `'observe'` (`held-observe`) and
  blocks invalid modes. Step 7 validates CI checks in `auto` (accepting Check Runs
  `status`/`conclusion`—failing closed as `invalid-check-entry` on non-string
  non-nullish `status`—Commit Statuses `state`, or `{ name, passed }` booleans;
  `failure`/`timed_out` retryable vs `cancelled`/`action_required`/`startup_failure`/
  `stale`/`error` non-retryable; failing closed on `[]`, pending, invalid, or
  non-retryable entries; merging top-level/wrapper `flakeRerunsUsed`/`rerunCount`
  with per-check `rerunCount`/`rerun_count`/`run_attempt`/`runAttempt` via
  `runReruns`; all-green passes even after a rerun, while any failure blocks as
  `flake-rerun-exhausted` if max `> 0`, else permits 1x `rerun-flake`). Step 8
  resolves `merge_strategy` (`merge-queue`, `squash`, `merge`) against actual
  repo allowed methods (`enqueue-mq`, `merge-squash`, `merge-commit`, or `blocked`;
  `merge` falls back to `merge-squash` on squash-only repos; `squash` stays strict),
  never enabling GitHub auto-merge.
- **Live execution boundary (`executeMergeGate`).** Validates `owner`, `repo`,
  `prNumber`, 40-hex `expectedHeadSha`, and `baseBranch` with zero API calls on
  bad input. Always fetches fresh `GET repos/{owner}/{repo}/pulls/{pr}` first.
  Lazily fetches omitted `changedFiles` (paginated, max 30 pages, collecting
  `filename` + non-null `previous_filename`), omitted `unresolvedThreads`/repo
  metadata via GA GraphQL `PR_META_QUERY` (zero preview headers, selecting
  `repository.mergeQueue` + `pullRequest.mergeQueue { id }`, failing closed on
  `hasNextPage !== false` or GraphQL errors, skipping redundant calls when
  caller supplies inputs), and omitted `checks` in `auto` (paginated `check-runs`,
  max 10 pages, preserving `?`/`&`). When fetched `check-runs` has `no-ci-checks`,
  retryable failures without concrete targets, or a candidate flake rerun, also
  consults `GET repos/{owner}/{repo}/actions/runs?head_sha=<sha>` filtered to
  `expectedHeadSha` (failing closed on error, malformed payload, or truncation),
  aggregating `runReruns` across ALL matching-SHA `runs` (catching prior passed
  attempt-2 reruns and malformed non-failed `run_attempt` fail-closed while
  allowing all-green reruns to merge). Maps workflow run IDs strictly as `runId`
  (`rerun-failed-jobs`); strips unverified bare Check Run `id`s when failed
  matching-SHA runs exist, while verified `jobId`/URL targets append only
  non-passing/non-retryable runs without dupes. In `auto` after checks pass,
  fetches `GET repos/{owner}/{repo}` if either squash or merge-commit flag is
  still `undefined`, merging via `??` and failing closed on non-boolean flags,
  setting `mergeQueueEnabled` from `merge_queue_enabled` only when all MQ fields
  are `undefined`. Holds/blocks execute zero mutations; `rerun-flake` POSTs once
  to failed job/run; `enqueue-mq` calls GA `enqueuePullRequest(expectedHeadOid)`;
  `merge-squash`/`merge-commit` PUTs `/pulls/{pr}/merge` pinned to `sha`.

| Step | Guard / invariant | Action on trigger |
|---:|---|---|
| 1 | Open non-draft PR, exact base branch, `sameRepo`, exact SHA, no conflict | `blocked` |
| 2 | SHA-bound `verify`, `breakIt`, `review` (+ `crossFamily` in `auto`) | `blocked` |
| 3 | Non-negative integer or thread-array `unresolvedThreads` resolves to `0` | `blocked` |
| 4 | Active or malformed `breakerActive` | `held-breaker` |
| 5 | `matchProtectedPaths` union (enforced even in `auto`) | `held-protected` |
| 6 | Omitted or `'observe'` mode (invalid mode -> `blocked`) | `held-observe` / `blocked` |
| 7 | Non-empty green CI checks in `auto`, or 1x retryable failed shard | `rerun-flake` / `blocked` |
| 8 | `merge_strategy` vs MQ / `allow_squash_merge` / `allow_merge_commit` | `enqueue-mq` / `merge-squash` / `merge-commit` / `blocked` |

## Public contract

- Gate action (`MergeGateAction`): `'held-observe' | 'held-protected' | 'held-breaker' | 'rerun-flake' | 'enqueue-mq' | 'merge-squash' | 'merge-commit' | 'blocked'`.
- `matchProtectedPaths(changedFiles, customProtectedPaths = []) -> { protected: boolean, matched: string[] }`
- `evaluateMergeGate({ pull, baseBranch, expectedRepo, verifiedHeadSha, changedFiles, config?, receipts, checks?, unresolvedThreads, breakerActive?, flakeRerunsUsed?, rerunCount?, mergeQueueEnabled?, repoSettings? }) -> { action: MergeGateAction, reason: string, matchedProtectedPaths: string[], headSha: string|null }`
- `executeMergeGate({ owner, repo, prNumber, expectedHeadSha, baseBranch, config?, receipts, changedFiles?, checks?, unresolvedThreads?, breakerActive?, flakeRerunsUsed?, rerunCount?, mergeQueueEnabled?, repoSettings?, ghApi?, ghGraphql? }) -> Promise<{ action: MergeGateAction, executed: boolean, reason: string, matchedProtectedPaths: string[], headSha: string|null, details: open object|null }>`

## Dependencies

- Node built-in: `node:path`.
- Layer-0 repository comparison helper: `src/shared/github-repo.mjs` (`sameRepo`).
- [Autopilot claims, trust, and native backlog ordering](./claims-and-trust.prompt.md)
- [Autopilot workflow and playbook loader](./workflow-loader.prompt.md)
- [Autopilot external verification gate](./verify-gate.prompt.md)
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)

## Native branch publication

The Rust publication path accepts only a validated work branch distinct from main and the configured base. It sends a non-forced explicit source-to-destination refspec. A push failure prevents PR publication. The operator publishes a successful LAND repair only when it produces a new commit on the PR’s expected head. A needs-person, failed, unchanged, or stale result leaves the remote branch intact. The agent’s inherited environment guard is described in the [workspace runner contract](workspace-runner.prompt.md).

Native review receipts retain reviewer family as information. The selected reviewer can satisfy the review gate regardless of AI family.
