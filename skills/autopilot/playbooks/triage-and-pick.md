# Triage and pick

Classify open issues read-only against the repository Product Brain, flag semantic root-cause bursts without blocking healthy lanes, and keep a continuous rolling work queue (`units.tsv`).

## 1. Product-minded read-only triage (`triage`)

1. Load the Product Brain strictly from `origin/<base>`: `product/plan.md` (including `## Product Decisions`; fallback `ARCHITECTURE.md` / `README.md`), `.pdd/autopilot/triage.md`, and any repo-specific Prompt-Space Autopilot specs under `.pdd/autopilot/`.
2. Fetch open issues and open PRs via `gh issue list` and `gh pr list` (read-only). Skip any issue already referenced by an open PR via `Closes #<N>`, `Fixes #<N>`, `Resolves #<N>`, or `Refs #<N>`.
3. **Cache invalidation (`$STATE/triage-cache.jsonl`):** Key every cached verdict by the tuple:
   `(issue_number, issue.updatedAt, base_short_sha, referenced_issue_and_pr_states)` plus a 6-hour TTL.
   Invalidate immediately whenever `origin/<base>` advances, a referenced blocker issue/PR closes or merges, or the TTL expires — so closed blockers unblock waiting issues on the very next pass.
4. Classify each uncached issue into one canonical verdict (never use retired labels) and record a concise `reason` so the daily high-reasoning miss-triage report can audit every skipped issue:
   - `ready` — Clear observable goal, aligns with `product/plan.md` (`## Product Decisions`), reproducible or concrete acceptance criteria, no blocking human fork.
   - `needs-person` — Real UX/API fork, contradicts `product/plan.md` (`## Product Decisions`) without maintainer override, requires real credentials/access, or touches protected/production controls. Emit a `<= 10`-line `[DESIGN]` or `[ESCALATE]` card in `$STATE/inbox.md` + `$STATE/inbox.jsonl`.
   - `duplicate` — Covered in full by another open issue or PR (record `duplicate_of`).
   - `cross-repo` / `out-of-scope` — Belongs in another repository, already fixed on live `origin/<base>`, or requires non-PR operational action.
5. **Pre-code product check:** Before marking an issue `ready`, check live `origin/<base>`:
   - Already fixed or superseded? Mark `out-of-scope` with exact evidence.
   - Proposes a bloated surface or new top-level verb when `product/plan.md` (`## Product Decisions`) favors folding into an existing command/flag? Emit a crisp `[DESIGN]` Founder Inbox card with the cleaner folded alternative instead of blindly building bloat.
6. **Regression detection & non-blocking semantic `[SMELL]` flagging:**
   - Check recent merged PRs touching the same subsystem. If a prior PR attempted to fix the same defect, mark `regression: true` and record `prior_prs: [#P, ...]` so the Owner writes a root-cause postmortem first.
   - Cluster open bugs and recent merged fixes by **underlying root cause** (even when titles/wordings differ completely).
   - When repeat regressions (`2+` prior attempts) or a sudden burst (`3+` open/recent bugs in one subsystem or root cause) appear, append a **non-blocking `[SMELL]` card** (`<= 10` lines) to `$STATE/inbox.md` and `$STATE/inbox.jsonl` summarizing the cluster and asking: *"Pause & redesign, or keep fixing?"*
   - Never automatically freeze healthy lanes on a `[SMELL]` flag — keep rolling unless the owner replies "Redesign".
7. Append fresh verdicts to `$RUN/triage.jsonl` and update `$STATE/triage-cache.jsonl`.

## 2. Grouping, rolling flow, and ordering (`pick`)

1. Group exact duplicates or one shared defect into a single unit; keep independent issues as separate units (1 unit = 1 worktree = 1 PR).
2. **File fence (advisory, not a hard freeze):** Inspect the repo read-only to list expected touched files (product plan, prompts, Stories, source, tests). On PDD repos, check ownership via `pdd owner <path>` or top-of-file `Prompt:` headers.
3. **Continuous rolling flow (zero artificial batch cap):**
   - Do **not** impose an artificial `max_issues = 2` stop or custom quota math. With `max_concurrent: auto` (default), launch `ready` units continuously in isolated Git worktrees bounded only by host RAM/CPU/disk headroom; when `WORKFLOW.md` sets an explicit integer `1..16`, honor that concurrency cap (for example `1` for tests binding fixed local ports). Let `pdd accounts` manage provider quota silently.
   - Prefer disjoint lanes first; when two in-flight PRs inevitably touch the same file, let the second PR rebase onto updated `origin/<base>` and re-run full verification automatically after the first lands.
4. **Priority order:** Security/data-loss bugs → CI/build blockers → regressions → user-facing bugs → features → polish.
5. **Code Space routing (`code_space: on_demand` default):** Under `on_demand`, pure code bugs, `small-change` tasks, and plain repos go straight to Code Space; features and prompt/behavior changes update `product/plan.md` first (for new features) and open a Prompt-Space PR (`Refs #<N>`) until a person approves Code Space. Only when trusted `origin/<base>:WORKFLOW.md` opts into `code_space: auto` (or `always`) may settled bugs/features run Product Plan → Prompt Space → Code Space in one PR (new surfaces or breaking contracts still pause after Prompt Space with a `[DESIGN]` card).
6. Write the queue to `$RUN/units.tsv` (`unit_id`, `issues`, `lane`, `blocked_by`, `fence`, `regression`, `status`) and log scoping calls in `$RUN/decisions.tsv`.
