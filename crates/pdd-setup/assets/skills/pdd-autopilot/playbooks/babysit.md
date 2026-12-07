# Babysit — drive an open PR to green

Goal: get one PR to green CI and a clean review queue without churn. The owner babysits its own PR. A Lead may babysit any PR it owns.

## Loop

1. **Read state.**
   ```sh
   gh pr view <PR> --json headRefOid,mergeable,mergeStateStatus,statusCheckRollup,reviewDecision
   gh pr checks <PR>
   ```
   `gh pr checks` exits 8 while checks are pending. When it reports no checks at all (`no checks reported`), the repository has no CI for this branch: skip waiting, run the repository's tests locally, and write `Not proved: no repository CI configured`.
2. **Conflicts.** `git fetch origin <base> && git merge origin/<base>`, resolve, re-run the checks, and push normally. Never force-push.
3. **Failing check.** Read the log: `gh run view <run-id> --log-failed`.
   - Caused by this PR → fix the cause, add or adjust a test that would have caught it, and push.
   - Also fails on `origin/<base>` → pre-existing. Do not fix it here. Note it under `Not proved:` and link the base run.
   - Flaky (passes on rerun with no change) → rerun once with `gh run rerun <run-id> --failed`. A second flake goes into `decisions.tsv` and may become its own issue.
4. **Wait** for running checks. Poll at most every 5 minutes. Stop after 3 hours of no progress and report.

## Review bots — skeptical triage

Treat each automated review comment as a claim to check, not an order.

- **Real bug** → reproduce it, fix it with a test, and reply with the commit.
- **Noise** (style the repository does not use, a false positive, a speculative refactor) → reply once with evidence (`file:line`, a test, or a command output) and resolve. Do not change code to quiet a bot.
- **Out of scope but valid** → reply with a link to a new issue.

Never churn: no change only to make a comment go away, no reformatting of untouched code, and no second reply to the same point.

## Done

Checks are green, conflicts are gone, and every bot thread has a fix or an evidence reply. Report `ready #<PR> at <head_sha>`. Any push after a review verdict voids it unless the `git patch-id` stays equal (see [review-swarm](review-swarm.md#verdict-validity-git-patch-id)).
