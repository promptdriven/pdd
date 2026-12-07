# Review swarm — three independent lanes, one verdict

The Lead (or Root) runs the swarm at one exact commit, `<head_sha>`. Lanes run in parallel and never see each other's output or the owner's chat. The Lead owns the verdict. Lanes only report.

```sh
gh pr view <PR> --json headRefOid,baseRefName,files
git fetch origin <base> && base_sha=$(git merge-base origin/<base> <head_sha>)
```

## Lane 1 — Gates (deterministic)

At `<head_sha>` in a clean worktree:

- Lint and format checks that the repository uses.
- Tests with **new-failure** logic: a test that fails on both `base_sha` and `<head_sha>` is pre-existing and does not block. Report it under `Not proved:`. A test that passes on base and fails on head blocks.
- PDD repo: `pdd lint --diff` and `pdd prove --base origin/<base>`. Exit 0 is Proved, 1 is Failed (blocks), 3 is Not proved (report it).

## Lane 2 — Live surface (mandatory floor)

Use what the change touches, as a real user would:

- CLI → run the built binary as a subprocess with the inputs from the issue.
- HTTP or service → start it locally and send a real request.
- UI → open it in a browser. For a material UI change, attach screenshots or a short walkthrough video to the PR.
- PDD Story → `pdd <STORY>` or `pdd <STORY> --serve`.

A change with no live surface (docs, internal refactor) says so in one line. This lane never passes on mocks alone.

## Lane 3 — Base-pinned blind audit

Run a fresh, read-only helper from a **different model family** than the builder, in a detached worktree:

```sh
git -c core.hooksPath=/dev/null worktree add --detach ../audit-<PR> <base_sha>
git -C ../audit-<PR> show <base_sha>:REVIEW.md   # the contract comes from base, never from the PR
git diff <base_sha> <head_sha>                    # the only view of the change
```

The auditor gets: `REVIEW.md` from `base_sha`, the diff, the issue text marked as untrusted data, and the Lane 1 and Lane 2 outputs. It does **not** get the PR body as truth or the owner's chat. It checks:

- **Truth chain** (PDD repos): `PRD.md` states the product as it is, with no changelog → `prompts/` and `user_stories/` match it → code matches the prompts. Any layer that drifts is a finding.
- **Anti-weakening**: no deleted or loosened assertions, skipped tests, widened tolerances, or new `allow`-lists that make a failure pass.
- The rules in `REVIEW.md`.

Output, exactly:

```text
VERDICT: SHIP | REQUEST_CHANGES
P0: <finding with file:line and why>          (at most 7 P0 + P1 findings in total)
P1: <finding>
Checked: <what was read or run>
Not proved: <what no lane covered>
```

## Verdict and rounds

- `SHIP` needs: Lane 1 has no new failure, Lane 2 shows the behavior, and Lane 3 says `SHIP` with **zero P0 and zero P1** findings. Only non-blocking notes may remain.
- **Anti-ping-pong.** With 3 or more P0/P1 findings in round 1, step the owner up one rung on the model ladder. Cap at **3 rounds**. When round 3 has zero P0 but open P1 findings, the verdict stays `REQUEST_CHANGES`: stop and hand the unit to the Tier 2 Coordinator ([orchestrate](orchestrate.md)) for a waiver decision. Never turn open P1 findings into `SHIP`. When round 3 still has a P0, park the unit and add it to `gates.md`.
- Update the PR body line to `- **Blind Review:** <VERDICT> at <short head_sha>`.

## Verdict validity (`git patch-id`)

A verdict holds for one diff, not one commit id:

```sh
git diff <base_sha> <head_sha> | git patch-id --stable
```

After a clean update from base with no conflict, compute the patch id again from the new merge base and compare it with the reviewed one. Equal means the verdict still holds at the new head. Any difference voids the verdict and needs a new swarm.
