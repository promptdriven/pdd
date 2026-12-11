# Build, babysit, and ship

Run a rolling window of single-issue Owners off `origin/<base>`, babysit CI, and land verified PRs safely.

## 1. Profile & runner selection (`setup`)

To customize defaults, write `~/.config/pdd-autopilot/profile.md` (or `$PDD_AUTOPILOT_PROFILE`) with `mode` (`observe` | `auto`), `cli` (`agy` | `claude` | `codex` | `gemini`), `runner` (`subagents` | `herdr` | `exec`), `reviewer_cli` (a different model family for cross-family blind review), and `state_root`. Never wait on interactive setup when no profile exists — use safe defaults (`mode: observe`, `runner: subagents`).

- **Default (`subagents`):** Works Day-0 inside Antigravity, Claude Code, Codex, and Gemini with zero extra setup.
- **Herdr Mission-Control auto-upgrade (`herdr`):** When `herdr` is installed on `PATH` (especially inside an active Herdr session, or when `runner: herdr` is set in profile), automatically run in **Herdr Mission-Control mode**. Optional 1-line install: `pdd install herdr`.

## 2. Rolling window, Herdr Mission-Control & continuous loop

- Start a unit from `$RUN/units.tsv` only when its `blocked_by` parents are merged and no active unit overlaps its file fence. With `max_concurrent: auto` (default), run up to `min(16, independent_lanes, machine_budget)` parallel workers.
- Before spawning a worker, verify host headroom (at least 10 GB / 15% free disk, 20% free RAM, load average `<=` CPU cores). If disk is tight, run worktree cleanup first.
- Serialize heavy builds or full test suites with 1–2 lock directories under `$state_root/heavy-slot-<i/>`.
- If a provider account is rate-limited (`pdd accounts`), fall back to another ready provider while preserving `worker_family != reviewer_family`. If no different-family reviewer is available, stop at `merge-ready` (`same-family`).
- **Spawning & monitoring by runner:**
  - **`subagents`:** Launch each Owner and blind Reviewer as a native subagent in its isolated worktree.
  - **`herdr` (Mission-Control):** Create one named Herdr workspace/pane per Owner (`herdr workspace create` / `herdr pane run`) inside `../wt-<repo>-issue-<N>` running the chosen CLI (`pdd agy`, `pdd codex`, `pdd claude`, etc.) so the person can watch workers live, mix CLI families, isolate crashes, and jump in to steer directly. Launch each cross-family blind Reviewer in its own Herdr pane (or `exec` subprocess) using a different model family. Monitor completion via `herdr workspace list` (`agent_status: done|working`) and `herdr pane read <pane>` — never blind sleep loops.
  - **`exec`:** Launch headless CLI subprocesses (`claude -p`, `codex exec`) and wait synchronously on child PIDs.
- **Continuous autonomous loop (wakeup trigger):** Do not stall forever at the `>` prompt after a batch finishes or while lanes wait on CI/review. Use the host agent's native recurring schedule (e.g. `/schedule` or cron wakeup every 15 minutes, or on PR merge) to re-enter Step 0: `git fetch origin <base>`, refresh open PR fences, reclaim merged worktrees, and dispatch any newly unblocked lanes automatically.

## 3. Owner lifecycle (1 issue = 1 worktree = 1 PR)

1. **Isolated worktree off trunk:**
   ```sh
   git fetch origin <base>
   git worktree add --no-track ../wt-<repo>-issue-<N> -b pdd/issue-<N>-<slug> origin/<base>
   ```
   Never omit `--no-track` so bare `git push` can never push to `<base>`.
2. **Code Space policy** (precedence: explicit person instruction → trusted `WORKFLOW.md` `code_space` → default `on_demand`):
   - `on_demand` *(default — honors `/pdd` Step 3 human approval gate)*: Pure code bugs (prompt already right), non-product `small-change`, and plain repos go straight to Code Space. For features and prompt/behavior changes, stay in Prompt Space (`prompts/`, `user_stories/`, `.ui.svg`, `tests/*.json`, `product/{map,plan,architecture}.md`), run `pdd draw && pdd draw --check`, scoped `pdd lint`, `pdd test` (`--jit` with plain `pdd test` fallback on exit `2`/`5`), and a live Prompt Interpreter run (`--cli`, `--serve`, `--page`, or direct `pdd <PROMPT.md>`), open a Prompt-Space PR with `Refs #<N>` (never `Closes #<N>`), and pause for human approval before Code Space.
   - `auto` *(explicit operator opt-in in trusted `WORKFLOW.md` only)*: Pure code bugs or unowned files go straight to Code Space; settled features/prompt bugs prove Prompt Space first, then implement Code Space in the same PR; new product surfaces or breaking contracts still stop after Prompt Space with a `gates.md` note.
   - `always` *(explicit operator opt-in)*: Complete Prompt Space → Code Space in one PR unless blocked by a real product/security fork.
   - On hybrid repos, always use a full checkout (never sparse-checkout out code targets linked by prompts).
3. **Ownership & regressions:** Check file ownership via `pdd owner <path>`, top-of-file `// Prompt:` headers, or `pdd-bindings.json`. For `regression: true` units, read `prior_prs` first and explain why the earlier fix failed; park after 2+ failed fixes on the same subsystem for an architecture review.
4. **Live Proof (BEFORE → AFTER):** Exercise the real built user surface (CLI binary, loopback HTTP server, real UI screen, or live Prompt Interpreter) in an isolated `HOME`/`TMPDIR` on `origin/<base>` vs. this branch, saving receipts under `$RUN/live-issue-<N>-{before,after}/out.txt`. Never substitute unit mocks for live proof; if live proof requires production credentials or paid external APIs, record it honestly under `Not proved:`.
5. **Deliberate-Break Probe & cleanup:** Temporarily revert the fix (keep the new test), verify the test fails for the real defect, restore and verify pass, try an adversarial edge input, and delete any dead code or stray debug prints.
6. **Commit, restack, push, open PR:** Stage only fenced files by name (never `git add -A`), rebase onto `origin/<base>` before the first push, re-verify, and open one PR with:
   ```markdown
   Closes #<N>   (or Refs #<N> for Prompt-Space-only PRs)

   <2-3 sentences: what changed and why>

   - **Prompt Space:** <changed prompts/Stories, "none (pure code bug)", or "plain repo">
   - **Break-It:** <probe and result>
   - **Live Proof:** <surface, command, BEFORE -> AFTER; or "none (<reason>)">
   - **Blind Review:** pending at <short_sha>
   - **Not proved:** <exact gaps, or "nothing known">
   ```

## 4. Babysit CI & ship safely

- **Babysit:** Watch PR checks (`gh pr checks`). After a PR is open, update from base with `git merge origin/<base>` (never force-push). Fix real PR failures; report pre-existing base flakes honestly.
- **Shipping gate:** Only the Lead may merge, and ONLY when:
  1. Trusted `WORKFLOW.md` AND personal profile both set `mode: auto`.
  2. Latest review swarm returned `VERDICT: SHIP` from a **different model family** on the exact `<head_sha>`.
  3. Zero touched files match `protected_paths`, and the issue is not operator-marked.
  4. All required CI checks are green on `<head_sha>`.
- Merge with `gh pr merge <PR> --squash --match-head-commit <head_sha>` (or `--auto` if merge queue is enabled). In `mode: observe`, leave the PR merge-ready with full receipts for the person.
- **Multi-repo runs (`orchestrate`):** One Coordinator manages one Lead per repo (max spawn depth 3: Coordinator → Lead → Owner/Reviewer).
