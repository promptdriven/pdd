# Autopilot full — one owner per PR, rolling window off trunk

The Lead keeps a rolling window of owners. Each owner takes one unit from `units.tsv`, builds it in its own worktree, and opens one PR. When an owner finishes, the next unit starts. There are no batches and no stacked PRs, unless a `blocked_by` edge forces an order.

## Window

- Window size: `max_concurrent` from `WORKFLOW.md` (default 2). Lower it when the machine is short on memory or disk, or when the test suite uses fixed ports or shared local services.
- Start a unit only when its `blocked_by` parents are merged and its files overlap no unit that is `building`, `review`, or `merge-ready`.
- A `merge-ready` unit keeps holding its file fence until its PR merges or closes. In `mode: observe` this is normal: later units that touch the same files wait instead of colliding.
- **Operator-marked units** run the same way but stop at merge-ready. A person merges them.

## Owner lifecycle

1. **Worktree off trunk.** The path includes the repository name, so several repositories never collide:
   ```sh
   git fetch origin <base>
   wt=../wt-<repo>-issue-<N>
   test -e "$wt" && echo "exists: reuse or clean it first" || \
     git worktree add "$wt" -b pdd/issue-<N>-<slug> origin/<base>
   ```
   The branch name **must** match `pdd/issue-<N>-<slug>`. `pdd metrics` uses it to find Autopilot PRs.
2. **Find the owner of each file** (PDD and prompt repos). A file is prompt-owned when any of these holds:
   - `pdd owner <path>` names a prompt (when `pdd` is installed);
   - the file starts with a `Prompt:` header comment;
   - `rg -l "<file name>|<module name>|<command name>" prompts/` finds a prompt that describes it.

   Never treat a file as unowned only because `pdd owner` prints `no owner`. Check `prompts/` by name too.
3. **Build** inside the limits of the [Code Space policy](#code-space-policy). PDD and prompt repos: change the owning prompt or Story first. When the `pdd` skill is installed, follow its method. Plain repos: write a failing test first, fix, then see it pass.
4. **Real-surface proof.** Run the real thing: the CLI as a subprocess, the server with a real request, or the page in a browser. Mocks alone are not proof.
5. **Break-It (owner self-check).** The review swarm repeats it independently.
   1. **Deliberate-Break Probe:** undo the fix (keep the new test) and run the new test. It must fail for the reason the issue describes.
   2. Restore the fix and run the test again. It must pass.
   3. Try one input the author did not plan for (empty, huge, unicode, wrong type, concurrent) on the real surface. Fix or record what happens.
6. **Unslop.** Delete dead code, stray debug output, workaround comments, and changes outside the fence. Keep the diff small.
7. **Restack before the first push.** `git fetch origin <base> && git rebase origin/<base>`. Re-run the checks. After the PR is open, update from base with a merge (see [babysit](babysit.md)), never a force-push.
8. **Push and open the PR** with the [body contract](#pr-body-contract):
   ```sh
   git push -u origin pdd/issue-<N>-<slug>
   git diff --numstat origin/<base>...HEAD | awk '{a+=$1; d+=$2} END {printf "Lines: +%d / -%d\n", a, d}'
   label=(); gh label list --search pdd:autopilot --json name -q '.[].name' | grep -qx 'pdd:autopilot' && label=(--label pdd:autopilot)
   gh pr create --base <base> --title "<title>" --body-file <body.md> "${label[@]}"
   ```
9. **Babysit** CI with [babysit](babysit.md) until it is green.
10. **Log** each non-trivial choice in `decisions.tsv` (`ts unit kind choice why`).
11. **Notify** the Lead with one line: `ready #<PR> at <head_sha>`.

An owner never merges, never approves its own PR, and never edits another unit's files.

## Code Space policy

`code_space` comes from the trusted `WORKFLOW.md`. The default is `auto`.

| Value | Behavior |
|---|---|
| `on_demand` | Stay in Prompt Space: `PRD.md` (when it exists) → `prompts/` → `user_stories/` → `.ui.svg` mockups → `tests/*.json`, then `pdd lint`, `pdd test`, and a live preview (`pdd <STORY>` or `pdd <STORY> --serve`). Open a Prompt Space PR and stop until a person approves Code Space. |
| `auto` | (a) Pure code bug where the prompt is already right, or a file no prompt owns → go straight to Code Space. (b) Clear bug or settled feature where Code Space exists → Prompt Space first (`pdd lint` + `pdd test`), then continue to Code Space in the same PR. (c) New product surface, a UX or API fork, or a breaking contract → stop after Prompt Space with a demo and a `gates.md` entry. |
| `always` | Always go Prompt Space → Code Space in one PR. Stop only for a real product or security blocker. |

When a `pdd` step cannot run, do the rest and say why under `Not proved:`:

- `pdd` not installed → edit prompts and Stories by hand, run the repository's tests, and write `Not proved: pdd CLI not installed`.
- `pdd test` or a live preview needs an interpreter sign-in that this machine lacks → run `pdd lint` and the repository's tests, and write `Not proved: hosted pdd test (no interpreter sign-in)`.

Plain repos have no Prompt Space. They skip this table and use test-first fixes plus real-surface proof.

## PR body contract

Keep these lines exactly, each at the start of a line. `pdd metrics` matches `- **Break-It:**` and `- **Blind Review:**`.

```markdown
Closes #<N>

<two or three sentences: what changed and why>

- **Prompt Space:** <prompts / Stories / PRD changed, or "none (pure code bug)", "none (no owning prompt)", or "plain repo">
- **Break-It:** <probe run and result>
- **Blind Review:** pending at <short_sha>
- **PRD Impact:** <none, or the PRD.md section that changed>
- **Not proved:** <what no check covered, or "nothing known">

Lines: +<added> / -<removed>
```

Write one closing line (`Closes #N` or `Fixes #N`) for each issue in the unit. The Lead replaces `pending` with the verdict after [review-swarm](review-swarm.md): `- **Blind Review:** <VERDICT> (<family>) at <short_sha>`, for example `- **Blind Review:** SHIP (anthropic) at 1a2b3c4`. `<family>` is the reviewer's model family, or `same-family`.

## After the owner reports ready

The Lead runs [review-swarm](review-swarm.md) at the exact `<head_sha>`.

- `VERDICT: SHIP` from a different-family reviewer, `mode: auto`, not operator-marked, no protected path → land it with [shipping](shipping.md) and start the next unit.
- `VERDICT: SHIP` in `mode: observe`, a `same-family` verdict, or operator-marked → leave the PR merge-ready with full receipts, set the unit to `merge-ready`, and start the next unit whose files are free.
- `VERDICT: REQUEST_CHANGES` → send the findings to the same owner. The review swarm caps the rounds.
