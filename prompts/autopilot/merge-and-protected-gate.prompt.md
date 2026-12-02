# Autopilot merge and protected-path gate

Matches protected repository paths fail-closed, evaluates deterministic eight-step pre-merge safety rules defaulting to `observe` (with protected-path holds even in `auto`), and executes live GitHub PR verification, single failed-shard flake reruns, merge-queue enqueueing, or SHA-pinned merges without ever enabling GitHub auto-merge.

## Dependencies

- Node built-in: `node:path`.
- Layer-0 repository comparison helper: `src/shared/github-repo.mjs` (`sameRepo`).
- [Autopilot claims, trust, and native backlog ordering](./claims-and-trust.prompt.md) — supplies `createGhApi` and `unwrapEnvelope`.
- [Autopilot workflow and playbook loader](./workflow-loader.prompt.md) — supplies `IMMUTABLE_PROTECTED_PATHS`.
- [Autopilot external verification gate](./verify-gate.prompt.md) — supplies `verifyReceiptMatchesHead`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `redactOutbound`.

## Domain decisions

The rules below reference options passed to `matchProtectedPaths`, `evaluateMergeGate`, and `executeMergeGate`. All property lookups use prototype-safe own-property checks, and every returned `reason` passes through `redactOutbound`.

```mermaid
flowchart TD
    S1["1. Validate PR open, base, repo, SHA, no conflict"] --> S2["2. Verify SHA-bound verify, breakIt, review receipts"]
    S2 --> S3["3. Confirm zero unresolved review threads"]
    S3 --> S4["4. Check circuit breaker inactive"]
    S4 --> S5["5. Check protected paths unmatched"]
    S5 --> S6["6. Check mode is auto"]
    S6 --> S7["7. Check non-empty green CI or 1x retryable flake"]
    S7 --> S8["8. Resolve merge strategy against repo methods"]
    S1 -.->|"Fail"| Blk["blocked"]
    S2 -.->|"Fail"| Blk
    S3 -.->|"Fail"| Blk
    S4 -.->|"Active"| HoldB["held-breaker"]
    S5 -.->|"Matched"| HoldP["held-protected"]
    S6 -.->|"Observe"| HoldO["held-observe"]
    S7 -.->|"1st retryable fail"| Flake["rerun-flake"]
    S8 -->|"Allowed"| Merge["enqueue-mq, merge-squash, or merge-commit"]
```

### Protected-path matching (`matchProtectedPaths`)

- Union `IMMUTABLE_PROTECTED_PATHS` with `customProtectedPaths`; fail closed (`protected: true`) on non-array inputs, non-string or blank entries, control bytes, double quotes (`"` reported as `<invalid-path>`), Windows drive prefixes, `..` traversal, or unbalanced `[`..`]` / `{`..`}` globs.
- Normalize `\` to `/`, collapse duplicate slashes, strip leading `./` and `/`, and convert trailing `/` patterns to `/**`.
- When an entry contains `\`, also match its slash-collapsed raw-backslash POSIX path so literal-`\` POSIX filenames (such as `config/prod/db\override.json`) still hit single-`*` custom globs via case-insensitive, dotfile-safe `path.posix.matchesGlob`.

### Eight-step gate precedence (`evaluateMergeGate`)

Evaluate the steps below in exact order and stop at the first failure or hold:

| Step | Guard | Action on trigger |
|---:|---|---|
| 1 | 40-hex `verifiedHeadSha`, open non-merged non-draft `pull`, exact `pull.base.ref` = `baseBranch`, `sameRepo` match on `pull.base.repo.full_name`, exact `pull.head.sha`, no merge conflict | `blocked` |
| 2 | SHA-bound `receipts.verify` (`verifyReceiptMatchesHead` + `passed: true` + `reviewBeforeExecRequired` not `true`), `receipts.breakIt`, and `receipts.review` (when defined: `verdict: "PASS"`, empty `must_fix`/`mustFix` array, `advisory` array with at most `7` combined findings; `crossFamily: true` required in `auto`, `false` allowed in `observe`) | `blocked` |
| 3 | `unresolvedThreads` resolves to `0`: accepts non-negative safe integer or thread array (counting non-plain-object entries or entries where `isResolved` is not `true` as unresolved); all other values fail closed as `unknown-unresolved-threads` | `blocked` |
| 4 | Active or malformed `breakerActive` | `held-breaker` |
| 5 | Any `matchProtectedPaths` match (enforced even in `auto`) | `held-protected` |
| 6 | Omitted or `"observe"` `config.mode` (`held-observe`); any other non-`"auto"` mode (`blocked`) | `held-observe` / `blocked` |
| 7 | Non-empty green CI checks in `auto` (accepts Check Runs `status`/`conclusion` — non-string non-nullish `status` fails closed as `invalid-check-entry` — Commit Statuses `state`, or `{name, passed}` booleans; `failure`/`timed_out` retryable vs. `cancelled`/`action_required`/`startup_failure`/`stale`/`error` non-retryable; empty `[]`, pending, invalid, or non-retryable fails closed; merges top-level `flakeRerunsUsed`/`rerunCount` with per-check `rerunCount`/`rerun_count`/`run_attempt`/`runAttempt` via `runReruns`; all-green passes after rerun, while any failure blocks as `flake-rerun-exhausted` if max > `0`, else allows 1x `rerun-flake`) | `rerun-flake` / `blocked` |
| 8 | Resolve `merge_strategy` (`merge-queue`, `squash`, `merge`) against repo allowed methods (`merge` falls back to `merge-squash` on squash-only repos; `squash` stays strict); never enable GitHub auto-merge | `enqueue-mq` / `merge-squash` / `merge-commit` / `blocked` |

### Live GitHub execution boundary (`executeMergeGate`)

- Validate `owner`, `repo`, `prNumber`, 40-hex `expectedHeadSha`, and `baseBranch` with zero API calls on invalid input. Always fetch fresh `GET repos/{owner}/{repo}/pulls/{pr}` first.
- Lazily fetch omitted inputs only when caller did not supply them:
  - `changedFiles`: paginated PR files (max `30` pages), collecting both `filename` and non-null `previous_filename`.
  - `unresolvedThreads` and repo metadata: GA GraphQL `PR_META_QUERY` (zero preview headers, selecting `repository.mergeQueue` and `pullRequest.mergeQueue { id }`, failing closed on `hasNextPage` not `false` or GraphQL errors).
  - `checks` (in `auto`): paginated `check-runs` (max `10` pages, preserving `?`/`&`).
- **Actions workflow runs fallback:** When fetched `check-runs` returns `no-ci-checks`, retryable failures lacking concrete targets, or a candidate flake rerun, also query `GET repos/{owner}/{repo}/actions/runs?head_sha=<sha>` filtered to `expectedHeadSha` (fail closed on error, malformed payload, or truncation).
  - Aggregate `runReruns` across all matching-SHA runs (catching prior passed attempt-2 reruns and malformed non-failed `run_attempt` fail-closed while allowing all-green reruns to merge).
  - Map workflow run IDs strictly as `runId` (`rerun-failed-jobs`); strip unverified bare Check Run IDs when failed matching-SHA runs exist, while verified `jobId`/URL targets append only non-passing/non-retryable runs without duplicates.
- In `auto` after checks pass, fetch `GET repos/{owner}/{repo}` if either `allow_squash_merge` or `allow_merge_commit` is omitted (failing closed on non-boolean flags), setting `mergeQueueEnabled` from `merge_queue_enabled` only when all MQ fields are omitted.
- Holds and blocks execute zero mutations: `rerun-flake` POSTs once to the failed job/run; `enqueue-mq` calls GA `enqueuePullRequest(expectedHeadOid)`; `merge-squash`/`merge-commit` PUTs `/pulls/{pr}/merge` pinned to `sha`.

## Operations

Export `matchProtectedPaths`, `evaluateMergeGate`, and `executeMergeGate` from `src/autopilot/merge-and-protected-gate.mjs`.

- `MergeGateAction`: `"held-observe"`, `"held-protected"`, `"held-breaker"`, `"rerun-flake"`, `"enqueue-mq"`, `"merge-squash"`, `"merge-commit"`, or `"blocked"`.

| Operation | Input | Output | Calls |
|---|---|---|---|
| `matchProtectedPaths` | `changedFiles` (list), `customProtectedPaths` (default empty list) | `{protected, matched}` (boolean, list of text) | None |
| `evaluateMergeGate` | `{pull, baseBranch, expectedRepo, verifiedHeadSha, changedFiles, config?, receipts, checks?, unresolvedThreads, breakerActive?, flakeRerunsUsed?, rerunCount?, mergeQueueEnabled?, repoSettings?}` | `{action, reason, matchedProtectedPaths, headSha}` | `verifyReceiptMatchesHead`, `redactOutbound` |
| `executeMergeGate` | `{owner, repo, prNumber, expectedHeadSha, baseBranch, config?, receipts, changedFiles?, checks?, unresolvedThreads?, breakerActive?, flakeRerunsUsed?, rerunCount?, mergeQueueEnabled?, repoSettings?, ghApi?, ghGraphql?}` | Promise of `{action, executed, reason, matchedProtectedPaths, headSha, details}` | `createGhApi`, `unwrapEnvelope`, `verifyReceiptMatchesHead`, `redactOutbound` |
