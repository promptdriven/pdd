# Autopilot full — one owner per PR, rolling window off trunk

The Lead keeps a rolling window of owners. Each owner takes one unit from `units.tsv`, builds it in its own worktree, and opens one PR. When an owner finishes, the next unit starts. There are no batches and no stacked PRs, unless a `blocked_by` edge forces an order.

## Window

- Window size: `max_concurrent` from `WORKFLOW.md` (default 2). Lower it when the machine is short on memory or disk.
- Start a unit only when its `blocked_by` parents are merged and its file fence is free.
- **Operator-marked units** run the same way but stop at merge-ready. A person merges them.

## Owner lifecycle

1. **Worktree off trunk.**
   ```sh
   git fetch origin <base>
   git worktree add ../wt-issue-<N> -b pdd/issue-<N>-<slug> origin/<base>
   ```
   The branch name **must** match `pdd/issue-<N>-<slug>`. `pdd metrics` uses it to find Autopilot PRs.
2. **Build.** PDD repo: follow the [`pdd` skill](../../pdd/SKILL.md) in the mode from triage, inside the limits of the [Code Space policy](#code-space-policy). Plain repo: write a failing test first, fix, then see it pass.
3. **Real-surface proof.** Run the real thing: the CLI as a subprocess, the server with a real request, or the page in a browser. Mocks alone are not proof.
4. **Break-It.** Run the Deliberate-Break Probe from [BREAK-IT](../../pdd/references/BREAK-IT.md): revert the fix and see the new test fail, restore it and see it pass. Try one input the author did not plan for.
5. **Unslop.** Delete dead code, stray debug output, workaround comments, and changes outside the fence. Keep the diff small.
6. **Restack before the first push.** `git fetch origin <base> && git rebase origin/<base>`. Re-run the checks. After the PR is open, update from base with a merge (see [babysit](babysit.md)), never a force-push.
7. **Open the PR** with the [body contract](#pr-body-contract). Add the label `pdd:autopilot` when it exists in the repository.
8. **Babysit** CI with [babysit](babysit.md) until it is green.
9. **Log** each non-trivial choice in `decisions.tsv` (`ts unit kind choice why`).
10. **Notify** the Lead with one line: `ready #<PR> at <head_sha>`.

An owner never merges, never approves its own PR, and never edits another unit's files.

## Code Space policy

`code_space` comes from the trusted `WORKFLOW.md`. The default is `auto`.

| Value | Behavior |
|---|---|
| `on_demand` | Stay in Prompt Space: `PRD.md` → `prompts/` → `user_stories/` → `.ui.svg` mockups → `tests/*.json`, then `pdd lint`, `pdd test`, and a live preview (`pdd <STORY>` or `pdd <STORY> --serve`). Open a Prompt Space PR and stop until a person approves Code Space. |
| `auto` | (a) Pure code bug where the prompt is already right, or an unowned file → go straight to Code Space. (b) Clear bug or settled feature where Code Space exists → Prompt Space first (`pdd lint` + `pdd test`), then continue to Code Space in the same PR. (c) New product surface, a UX or API fork, or a breaking contract → stop after Prompt Space with a demo and a `gates.md` entry. |
| `always` | Always go Prompt Space → Code Space in one PR. Stop only for a real product or security blocker. |

Plain repos have no Prompt Space. They skip this table and use test-first fixes plus real-surface proof.

## PR body contract

Keep these lines exactly, each at the start of a line. `pdd metrics` matches `- **Break-It:**` and `- **Blind Review:**`.

```markdown
Closes #<N>

<two or three sentences: what changed and why>

- **Prompt Space:** <prompts / Stories / PRD changed, or "none (pure code bug)" or "plain repo">
- **Break-It:** <probe run and result>
- **Blind Review:** pending at <head_sha>
- **PRD Impact:** <none, or the PRD.md section that changed>
- **Not proved:** <what no check covered, or "nothing known">

Lines: +<added> / -<removed>
```

Write one `Closes #N` line for each issue in the unit. The Lead replaces `pending` with the verdict after [review-swarm](review-swarm.md), for example `- **Blind Review:** SHIP at 1a2b3c4`.

## After the owner reports ready

The Lead runs [review-swarm](review-swarm.md) at the exact `<head_sha>`.

- `VERDICT: SHIP`, `mode: auto`, not operator-marked, no protected path → land it with [shipping](shipping.md) and start the next unit.
- `VERDICT: SHIP` in `mode: observe`, or operator-marked → leave the PR merge-ready with full receipts, set the unit to `merge-ready`, and start the next unit.
- `VERDICT: REQUEST_CHANGES` → send the findings to the same owner. The review swarm caps the rounds.
