# Worktree cleanup — reclaim disk safely

Goal: free disk and remove stale Autopilot worktrees and branches without losing work. Remove only what Autopilot created, and only when it is safe.

## 1. Inventory (read-only)

```sh
git worktree list --porcelain
git worktree prune --dry-run --verbose
df -h .
```

List each worktree with its branch, its PR (`gh pr list --head <branch> --state all --json number,state`), and whether it has uncommitted or unpushed work:

```sh
git -C <path> status --porcelain
git -C <path> log --oneline @{upstream}..HEAD 2>/dev/null
```

## 2. Safe to remove

A worktree is safe to remove when **all** of these hold:

- Its branch matches `pdd/issue-*` or it is a detached review worktree (`audit-*`).
- Its PR is merged or closed, or it is a review worktree whose verdict is recorded.
- `git status --porcelain` is empty and nothing is unpushed.
- No live owner or review lane uses it (check `units.tsv` and the runner).

Everything else stays. When unsure, keep it and list it in the report.

## 3. Remove

```sh
git worktree remove <path>            # never --force on a tree with changes
git branch -d pdd/issue-<N>-<slug>     # -d refuses unmerged work
git worktree prune
```

For a squash-merged branch, `git branch -d` refuses because the commits differ. Use `git branch -D` only after `gh pr view` shows `MERGED` and the patch is on base (compare `git patch-id`). Delete the remote branch only when the repository does not delete merged branches itself: `git push origin --delete pdd/issue-<N>-<slug>`.

## 4. Build caches

Large build folders inside removed worktrees go with them. In a kept worktree, clean only build output the repository's own tooling can rebuild (for example `cargo clean`, `rm -rf node_modules`), never source or local state.

## 5. Report

`removed=<n> kept=<n> freed=<size>`, plus each kept worktree with the reason. Add the line to `ledger.tsv`.
