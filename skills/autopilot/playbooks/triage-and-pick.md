# Triage and pick

Classify open issues read-only against the repository Product Brain, flag semantic root-cause bursts without blocking healthy lanes, and keep a continuous rolling work queue (`units.tsv`).

## 1. Product-minded read-only triage (`triage`)

1. Load the Product Brain strictly from `origin/<base>`: `product/plan.md` (including `## Product Decisions`; fallback `ARCHITECTURE.md` / `README.md`), `.pdd/autopilot/triage.md`, and any repo-specific Prompt-Space Autopilot specs under `.pdd/autopilot/`.
2. Fetch open issues and open PRs via `gh issue list` and `gh pr list` (read-only). Skip any issue already referenced by an open PR via `Closes #<N>`, `Fixes #<N>`, `Resolves #<N>`, or `Refs #<N>`. Pending Stage 1 PRs stay in the separate approval queue for automatic resume.
3. **Cache invalidation (`$STATE/triage-cache.jsonl`):** Key every cached verdict by the tuple:
   `(issue_number, issue.updatedAt, base_short_sha, referenced_issue_and_pr_states)` plus a 6-hour TTL.
   Invalidate immediately whenever `origin/<base>` advances, a referenced blocker issue/PR closes or merges, or the TTL expires — so closed blockers unblock waiting issues on the very next pass.
4. Classify each uncached issue into one canonical verdict (never use retired labels) and record a concise `reason` so the daily high-reasoning miss-triage report can audit every skipped issue:
   - `ready` — Clear observable goal and sufficient evidence to claim either a settled spec or a Stage 1 design proposal.
   - `needs-person` — A prerequisite prevents even a proved design proposal, such as missing access or required owner context. Record what is needed in the Founder Inbox.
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
2. **File fence:** Inspect the repo read-only to list expected touched files (product plan, prompts, Stories, source, tests). On PDD repos, check ownership via `pdd owner <path>` or top-of-file `Prompt:` headers. Include generated files and shared plans. Assign overlapping fences to one lane before launch. If a fence expands, release the lane and reacquire a disjoint fence before editing the new path.
3. **Continuous rolling flow (zero artificial batch cap):**
   - Do **not** impose an artificial `max_issues = 2` stop or custom quota math. With `max_concurrent: auto` (default), launch `ready` units continuously in isolated Git worktrees with the preflight disk check and load throttle; when `WORKFLOW.md` sets an explicit integer `1..16`, honor that concurrency cap (for example `1` for tests binding fixed local ports). Let `pdd accounts` manage provider quota silently.
   - Prefer disjoint lanes first; when two in-flight PRs inevitably touch the same file, refresh the second branch after the first lands, using a rebase only before first push, then rerun full verification.
4. **Priority order:** Security/data-loss bugs → CI/build blockers → regressions → user-facing bugs → features → polish.
5. **Stage routing:** Route clear bugs and settled specs through the owning project's approved workflow. Keep prompt-only projects in Prompt Space. Claim work with a product or UX choice for Stage 1 and pause after the proved proposal. An observe-mode `retired_triage_label` warning sends issues described as `needs-beef` to `needs-person`. Screen the entire fence against base policy and the mandatory path protections before picking a Code Space lane. Route protected edits to human review with an `[ESCALATE]` card. Use [build and ship](build-and-ship.md) for stage approval and the before-spawn disk check.
6. Write the queue to `$RUN/units.tsv` (`unit_id`, `issues`, `lane`, `blocked_by`, `fence`, `regression`, `status`) and log scoping calls in `$RUN/decisions.tsv`.
