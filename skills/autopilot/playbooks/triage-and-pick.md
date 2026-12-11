# Triage and pick

Classify open issues read-only, filter duplicates and already-claimed work, detect regressions, and build a file-fenced execution plan (`units.tsv`).

## 1. Read-only pre-filter & classification (`triage`)

1. Fetch open issues and open PRs via `gh issue list` and `gh pr list` (read-only; never edit issues unless trusted `WORKFLOW.md` allows labeling).
2. Skip any issue that already has an open PR referencing it via `Closes #<N>`, `Fixes #<N>`, `Resolves #<N>`, or `Refs #<N>` (so in-flight Prompt-Space PRs are never double-claimed).
3. Load `.pdd/autopilot/triage.md` from `origin/<base>` when present. Classify each remaining issue into one verdict:
   - `ready` — Clear observable goal, reproducible or concrete acceptance criteria, no blocking human fork.
   - `needs-person` — Ambiguous product/UX fork, missing credentials/access, or conflicting requirements.
   - `duplicate` — Covered in full by another open issue or PR (record `duplicate_of`).
   - `invalid` / `out-of-scope` — Belongs to another repository or already fixed on `origin/<base>`.
4. **Regression detection:** Check recent merged PRs touching the same subsystem. If a prior PR attempted to fix the same defect, mark `regression: true` and record `prior_prs: [#P, ...]` so the Owner writes a root-cause postmortem first.
5. Append results to `$RUN/triage.jsonl` (and reuse cached unchanged issues from `$STATE/triage-cache.jsonl` keyed by issue `updatedAt`).

## 2. Grouping, file fencing, and ordering (`pick`)

1. Group tightly related `ready` issues (exact duplicates or one shared defect) into a single unit; keep independent features as separate units (1 unit = 1 PR).
2. **File fence:** For each unit, inspect the repo read-only to list its exact expected file fence (prompts, Stories, source files, tests). On PDD repos, find prompt ownership strictly via `pdd owner <path>`, top-of-file `// Prompt:` headers, or `pdd-bindings.json` (never treat filename grep alone as ownership).
3. **Disjoint lanes:** Assign units with overlapping files to the same lane with a `blocked_by` edge so two active workers never edit the same file simultaneously.
4. **Priority order:** Security/data-loss bugs → CI/build blockers → regressions → user-facing bugs → features → polish.
5. **Parallel width (`max_concurrent: auto`):** When `max_concurrent` is `auto` (default), set window width to `min(16, independent_lanes, machine_budget)` bounded by non-overlapping file lanes and host RAM/CPU/disk headroom; when set to an integer `1..16`, cap at `min(max_concurrent, independent_lanes, machine_budget)`. Lower to `1` when tests bind fixed local ports or shared services.
6. **Code Space routing (`code_space: on_demand` default):** With `code_space: on_demand` (default), tag pure code bugs, `small-change` tasks, or plain non-PDD repos straight to Code Space, and tag features or prompt changes as Prompt-Space-only PRs (`Refs #<N>`) honoring `/pdd`'s human approval gate until a person approves Code Space. Only when trusted `WORKFLOW.md` opts into `code_space: auto` (or `always`) may settled bugs/features run Prompt Space → Code Space in one PR (new product surfaces or breaking contracts still stop after prompts under `auto`).
7. Write the execution plan to `$RUN/units.tsv` (`unit_id`, `issues`, `lane`, `blocked_by`, `fence`, `regression`, `status`) and log non-trivial scoping choices in `$RUN/decisions.tsv`.
