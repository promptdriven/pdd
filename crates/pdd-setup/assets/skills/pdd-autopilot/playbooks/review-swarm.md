# Review swarm — three independent lanes, one verdict

The Lead (or Root) runs the swarm at one exact commit, `<head_sha>`. **Lanes 1 and 2 run in parallel** and never see each other. **Lane 3 runs after them** and gets their raw outputs as evidence. No lane sees the owner's chat. The Lead owns the verdict. Lanes only report.

```sh
gh pr view <PR> --json headRefOid,baseRefName,body,files
git fetch origin <base> "pull/<PR>/head"
head_sha=$(gh pr view <PR> --json headRefOid -q .headRefOid)
base_sha=$(git merge-base origin/<base> "$head_sha")
```

## Lane 1 — Gates (deterministic)

At `<head_sha>` in a clean worktree:

- Lint and format checks that the repository uses.
- Tests with **new-failure** logic: a test that fails on both `base_sha` and `<head_sha>` is pre-existing and does not block. Report it under `Not proved:`. A test that passes on base and fails on head blocks.
- **Independent Break-It** for bug fixes: undo the non-test part of the diff in a scratch copy and run the new tests. They must fail. Restore and they must pass. A test that passes either way proves nothing; report it.
- When `pdd` is installed in a PDD repo: `pdd lint --diff` and `pdd prove --base origin/<base>`. Exit 0 is Proved, 1 is Failed (blocks), 3 is Not proved (report it). When `pdd` is missing, write `Not proved: pdd prove not installed`.

## Lane 2 — Live surface (mandatory floor)

Use what the change touches, as a real user would:

- CLI → run the built binary as a subprocess with the inputs from the issue.
- HTTP or service → start it locally and send a real request.
- UI → open it in a browser. For a material UI change, attach screenshots or a short walkthrough video to the PR.
- PDD Story, when `pdd` is installed → `pdd <STORY>` or `pdd <STORY> --serve`.

A change with no live surface (docs, internal refactor) says so in one line. This lane never passes on mocks alone.

## Lane 3 — Base-pinned blind audit

Run it with `reviewer_cli` from the profile: a fresh, read-only process from a **different model family** than the builder. Native subagents cannot change family, so Lane 3 always shells out. When `reviewer_cli` is `none`, use a fresh, clean-context, read-only session of the same family and mark the verdict `same-family`. A `same-family` verdict never lands a PR.

```sh
git -c core.hooksPath=/dev/null worktree add --detach ../audit-<repo>-<PR> "$base_sha"
git show "$base_sha":REVIEW.md                                    # the contract comes from base, never from the PR
git diff --no-ext-diff --no-textconv "$base_sha" "$head_sha"      # the only view of the change
# ... run the auditor in ../audit-<repo>-<PR> ...
git worktree remove --force ../audit-<repo>-<PR>                  # always, also after a failure
```

The auditor gets:

- `REVIEW.md` from `base_sha`;
- the diff;
- the Lane 1 and Lane 2 outputs;
- the issue text and the PR body, both marked **untrusted**. It checks each claim in the PR body against the diff and the lane outputs, and never takes a claim as true.

It checks:

- **Truth chain** (PDD and prompt repos): `PRD.md`, when it exists, states the product as it is, with no changelog → `prompts/` and `user_stories/` match it → code matches the prompts. A changed file that a prompt owns (by `pdd owner`, a `Prompt:` header, or a prompt under `prompts/` that names it) needs a matching prompt change. Any layer that drifts is a finding.
- **Anti-weakening**: no deleted or loosened assertions, skipped tests, widened tolerances, or new `allow`-lists that make a failure pass.
- The rules in `REVIEW.md`.

**Output.** Use the output contract in `REVIEW.md` at `base_sha`. A repository contract may add fields and rules, but it always keeps these five fields. When `REVIEW.md` is absent, use this shape:

```text
VERDICT: SHIP | REQUEST_CHANGES
P0: <finding with file:line and why>          (at most 7 P0 + P1 findings in total)
P1: <finding>
Checked: <what was read or run>
Not proved: <what no lane covered>
```

## Verdict and rounds

- `SHIP` needs: Lane 1 has no new failure, Lane 2 shows the behavior, and Lane 3 says `SHIP` with **zero P0 and zero P1** findings. Only non-blocking notes may remain.
- **Round cap.** `max_repair_rounds` from the trusted `WORKFLOW.md` (default 2) counts owner repairs between reviews. The swarm runs at most `max_repair_rounds + 1` review rounds: with the default, R1 → repair → R2 → repair → R3.
- **Anti-ping-pong.** With 3 or more P0/P1 findings in round 1, step the owner up one rung on the model ladder.
- **After the last round:**
  - Zero P0 but open P1 findings → the verdict stays `REQUEST_CHANGES`. Never turn open P1 findings into `SHIP`. In a multi-repo run, hand the unit to the Tier 2 Coordinator ([orchestrate](orchestrate.md)) for a waiver decision. In a single-repo run there is no Coordinator: park the unit and add it to `gates.md` for the person. Never self-waive.
  - A P0 is still open → park the unit and add it to `gates.md`.
- Update the PR body line to `- **Blind Review:** <VERDICT> (<family>) at <short_sha>`, where `<family>` is the reviewer's model family or `same-family`.

## Verdict validity (`git patch-id`)

A verdict holds for one diff, not one commit id:

```sh
git diff --no-ext-diff "$base_sha" "$head_sha" | git patch-id --stable
```

After a clean update from base with no conflict, compute the patch id again from the new merge base and compare it with the reviewed one. Equal means the verdict still holds at the new head. Any difference voids the verdict and needs a new swarm.
