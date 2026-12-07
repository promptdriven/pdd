# Shipping — land a verified PR safely

Only the Lead (or Root) ships. An owner never merges its own PR.

## Preconditions (all must hold)

- The trusted `WORKFLOW.md` on `origin/<base>` says `mode: auto`, and the profile `mode` is `auto` too. Otherwise stop at merge-ready and tell the person.
- The unit is not operator-marked, and the diff touches no `protected_paths`.
- [review-swarm](review-swarm.md) returned `VERDICT: SHIP` from a different-family reviewer for this diff, or, in a multi-repo run, the Tier 2 Coordinator granted a zero-P0 waiver pinned to this `(base_sha, head_sha)` ([orchestrate](orchestrate.md#three-tiers-of-authority)). A `same-family` verdict never lands a PR.
- CI is green at the current head.
- Required GitHub reviews are satisfied by a person. Autopilot never approves its own PR to meet them.

## Land

1. Read the live head: `head_sha=$(gh pr view <PR> --json headRefOid -q .headRefOid)`.
2. When `head_sha` differs from the reviewed commit, compare patch ids:
   ```sh
   git diff <base_sha> <reviewed_sha> | git patch-id --stable
   git diff $(git merge-base origin/<base> $head_sha) $head_sha | git patch-id --stable
   ```
   Equal → the verdict holds. Different → run the review swarm again. Do not ship.
3. Merge, pinned to the exact head:
   ```sh
   gh pr merge <PR> --squash --match-head-commit "$head_sha"
   ```
   When the repository uses a merge queue, enqueue instead (`gh pr merge <PR> --auto --match-head-commit "$head_sha"`), and only because the trusted config allows it.
4. Record `merged` in `ledger.tsv`. When `pdd autopilot record` exists, record it there too.

## Post-merge watch

For the next base-branch CI run, and for 24 hours of issue activity:

- Base CI fails on a test this PR touched, or a closed issue from this PR reopens → open a revert PR at once (`git revert -m 1 <merge_sha>` or `git revert <squash_sha>` on a new branch). Add a line to `gates.md`. Switch this repository's run to `observe` until a person clears it.
- A revert commit for this PR must start with `Revert` and name `(#<PR>)`, so `pdd metrics` counts the regression.

Never hide a regression. A revert is a normal, cheap outcome. A silent break is not.
