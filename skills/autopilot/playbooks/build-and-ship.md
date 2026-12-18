# Build, verify, and ship

Run continuous rolling single-issue Owners in isolated worktrees off `origin/<base>`, enforce product-plan-first features, pre-code challenge, and repro-first live proof, emit structured receipts, and ship only through deterministic safety gates.

## 1. Profile & runner selection (`setup`)

Customize defaults in `~/.config/pdd-autopilot/profile.md` (or `$PDD_AUTOPILOT_PROFILE`): `mode` (`observe` | `auto`), `cli` (`agy` | `claude` | `codex` | `gemini`), `runner` (`subagents` | `exec` | `herdr`), `reviewer_cli` (different model family), and `state_root`. Missing profile defaults safely to `mode: observe`, `runner: subagents`.

- **Default (`subagents` / `exec`):** Structured headless workers with zero extra installs. Each worker writes a JSON exit receipt (`$RUN/receipt-issue-<N>.json`, schema `pdd.autopilot.receipt.v1`) when done.
- **Optional isolated Herdr cockpit (`--cockpit` or `runner: herdr`):** Install once with `pdd install herdr`. Strictly isolate every Autopilot run inside `--session pdd-autopilot-<repo>` with `--no-focus` so it never hijacks your active terminal:
  - Create worktree/pane: `herdr --session pdd-autopilot-<repo> worktree create --cwd <repo> --branch pdd/issue-<N>-<slug> --base origin/<base> --path ../wt-<repo>-issue-<N> --no-focus`
  - Dispatch task: `herdr --session pdd-autopilot-<repo> agent prompt <agent-id> "<prompt>"`
  - Inspect / wait: `herdr --session pdd-autopilot-<repo> agent list`, `herdr --session pdd-autopilot-<repo> agent get <agent-id>`, or `herdr --session pdd-autopilot-<repo> agent wait <agent-id> --until done --until blocked --timeout <ms>` (never poll `herdr workspace list` for `agent_status`).
  - **Completion truth:** Always confirm completion via the worker's structured JSON exit receipt on disk (`pdd.autopilot.receipt.v1`), never flaky TUI idle state alone.

## 2. Continuous rolling flow

- Launch `ready` units continuously in isolated worktrees without artificial `max_issues` stops (`max_concurrent: auto` scales up to host headroom; an explicit integer `1..16` in `WORKFLOW.md` caps active workers). Check host headroom before spawning (`>= 10 GB` / `15%` free disk, `20%` free RAM, load `<=` CPU cores); run worktree cleanup if disk is tight.
- Serialize heavy builds/suites with 1–2 lock dirs under `$state_root/heavy-slot-<i/>`.
- Let `pdd accounts` handle provider quota and rotation silently (no custom quota math) while keeping `builder_family != reviewer_family`. If no different-family reviewer is available, stop at `merge-ready` (`same-family`, never auto-merge).
- If two PRs touch the same file, rebase before the first push or merge `origin/<base>` after a PR is open (never force-push an open PR) and re-run live proof + blind review on the new `<head_sha>`.
- Use native recurring wakeups (`/schedule` or 15-minute cron) to re-enter Step 0, clean merged worktrees, and launch newly unblocked issues automatically.

## 3. Owner lifecycle (1 issue = 1 worktree = 1 PR)

1. **Isolated worktree off trunk:**
   ```sh
   git fetch origin <base>
   git worktree add --no-track ../wt-<repo>-issue-<N> -b pdd/issue-<N>-<slug> origin/<base>
   ```
   Never omit `--no-track` so bare `git push` can never push to `<base>`. Never print/commit secrets or force-push open PRs.
2. **Pre-Code Challenge & Repro-First (BEFORE editing implementation code):**
   - Verify on live `origin/<base>` that the issue is not already fixed or obsolete.
   - Challenge the proposed UX/API against `origin/<base>:product/plan.md` (`## Product Decisions`). If a cleaner folded design exists (or a real product fork appears), stop before coding and drop a `<= 10`-line `[DESIGN]` card in `$STATE/inbox.md` + `$STATE/inbox.jsonl`.
   - **Reproduce live first:** Run the failing command, HTTP call, or UI flow on `origin/<base>` in an isolated `HOME`/`TMPDIR` and save the observed failure to `$RUN/live-issue-<N>-before.txt`. (For net-new features or tasks requiring real external credentials, record explicit `new_feature` or `credential_escalation` with `[ESCALATE]` inbox card.)
3. **Product Plan First → Prompt Space → Code Space (PDD repos):**
   - **New features always update the living product plan (`product/plan.md`) first** (high-level "what", not implementation "how", staying strictly within `product_plan_max_tokens`), then update Prompt Space (`prompts/`, `user_stories/`), then Code Space.
   - Check file ownership (`pdd owner <path>` or `Prompt:` headers). Code Space precedence: explicit person instruction → trusted `origin/<base>:WORKFLOW.md` `code_space` → default `on_demand`. Under `on_demand`, pure code bugs, `small-change`, and plain repos go straight to Code Space; features and prompt changes open a Prompt-Space PR (`Refs #<N>`) proved with `pdd draw --check`, `pdd lint`, `pdd test`, and a live Prompt Interpreter run, then pause for human approval. Under `auto`, settled bugs/features prove Prompt Space first then implement Code Space in one PR, while new product surfaces or breaking contracts stop after Prompt Space with a `[DESIGN]` card. Under `always`, complete Product Plan → Prompt Space → Code Space unless blocked by a real product/security fork. On hybrid repos, always use a full checkout (never sparse-checkout out code targets linked by prompts).
4. **Live Proof AFTER & Deliberate-Break Probe:** Run the real built binary / loopback server / UI screen on this branch, save `$RUN/live-issue-<N>-after.txt` (never mocked-only proof), temporarily break the fix to confirm tests fail for the real defect, restore, and remove dead code.
5. **Commit, restack, push, open PR & write receipt:** Stage only fenced files by name (never `git add -A`), rebase onto `origin/<base>` before first push, re-verify, open 1 PR with `Closes #<N>` (or `Refs #<N>`), `Prompt Space:`, `Break-It:`, `Live Proof:`, `Blind Review:`, and `Not proved:`, and write `$RUN/receipt-issue-<N>.json`:
   ```json
   {
     "schema": "pdd.autopilot.receipt.v1",
     "head_sha": "<40-char-head-sha>",
     "issue": "#<N>",
     "pr": "#<PR>",
     "title": "<short PR title>",
     "repro_before": { "status": "reproduced", "command": "<cmd>", "observed_failure": "<output>" },
     "live_after": {
       "mocked_only": false,
       "commands": [{ "surface": "cli", "command": "<cmd>", "exit_code": 0, "observed_output": "<output>" }]
     },
     "blind_review": {
       "verdict": "SHIP", "p0": 0, "p1": 0, "reviewed_sha": "<40-char-head-sha>",
       "builder_family": "<family>", "reviewer_family": "<different-family>",
       "builder_session": "<id>", "reviewer_session": "<different-id>"
     }
   }
   ```
   (`repro_before.status` may also be `"new_feature"` or `"credential_escalation"` with `"reason": "<why>"`.)

## 4. Safety gates, Founder Inbox & shipping

1. **Gate 1 — Policy, Product-Plan Budget & Protected Paths:** `pdd autopilot check-policy --base origin/<base> --diff-ref <head_sha> --json`. Fails closed on base schema drift, `product/plan.md` exceeding `product_plan_max_tokens`, or any edit matching `origin/<base>` `protected_paths`.
2. **Gate 2 — Exact-SHA Receipt & Separate Blind Review:** After the blind cross-family reviewer finishes (see [review-and-retro.md](review-and-retro.md)), run `pdd autopilot verify-receipt --receipt "$RUN/receipt-issue-<N>.json" --head-sha <head_sha> --json`.
3. **Gate 3 — Fail-Closed Ship Decision:** Watch CI (`gh pr checks`) and pass `--ci-green` ONLY once required checks are green on `<head_sha>`:
   ```sh
   pdd autopilot ship-check --receipt "$RUN/receipt-issue-<N>.json" --base origin/<base> --diff-ref <head_sha> --ci-green --json
   ```
   - In **`mode: observe`**: `ship-check` ALWAYS refuses auto-merge (`observe_mode_inbox_only`) and emits a crisp `<= 10`-line `[SHIP]` card. Append it to `$STATE/inbox.md` and `$STATE/inbox.jsonl` for the human to merge.
   - In **`mode: auto`** (set in BOTH trusted `origin/<base>:WORKFLOW.md` and personal profile): merge ONLY when `ship-check` exits `0` (`ship_approved`) and the issue is not operator-marked, via `gh pr merge <PR> --squash --match-head-commit <head_sha>` (or `--auto` with merge queue).
   - **Without `pdd` installed:** Leave verified PRs at `merge-ready` with a `[SHIP]` inbox card and never auto-merge.
- **Multi-repo runs (`orchestrate`):** One Coordinator manages one Lead per repo (max spawn depth 3: Coordinator → Lead → Owner/Reviewer).
