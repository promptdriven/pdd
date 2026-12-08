# Pick — order the backlog and fence files

Goal: turn `ready` issues into an ordered queue that owners can work in parallel without collisions. Picking is read-only. It writes only `units.tsv` in the run store.

## 1. Collect

Take every issue that [triage](triage.md) marked `ready`. A `duplicate` issue joins the unit of its canonical issue in the `issues` column, so the canonical PR can close it. Skip issues labeled with any `exclude_labels` from `WORKFLOW.md`.

Skip issues that are already claimed so Autopilot never collides with human work or duplicates an in-flight PR (consistent with pre-filtering in [triage](triage.md)):
- **Assigned issues:** skip any issue whose `assignees` list is non-empty (unless `include_assigned: true` is set in `WORKFLOW.md` or the operator explicitly names the issue). Record `assigned` in `decisions.tsv`.
- **Open PRs:** skip any issue whose `open_prs` list is non-empty or that matches an open/draft same-repo PR in `$RUN/open-prs.json` via explicit closing ref (`Closes|Fixes|Resolves #<N>`) or `headRefName` `issue-<N>` (never naive `gh pr list --search "#<N>"`). Record `open-pr` in `decisions.tsv`.

Issues with the priority label (default `pdd:autopilot`) go first.

Keep issues whose triage `blocked_by` names an open GitHub issue. They enter `units.tsv` with `state=blocked` and start only after that issue closes.

## 2. Shard big backlogs first

With more than 30 ready issues, split them into topic piles of 12–18 issues each, grouped by subsystem or shared files. Pick inside one pile at a time. A pile is done when its queue is empty, not when the day ends.

## 3. Group repeats (Rule of Two)

When two or more issues share one root cause and fit in one PR (triage `bundle_with`), make **one unit**: the root-cause issue first, the others as children closed by the same PR. When a general fix is too big for one PR, send the root-cause issue back to triage as `needs-beef` instead of patching each symptom.

## 4. Build the dependency DAG

Two kinds of waiting exist. Keep them apart:

| Kind | Where it lives | Meaning |
|---|---|---|
| **Logical dependency** | `blocked_by` column in `units.tsv` (unit ids such as `u1`, or `#N` for an open GitHub issue outside the queue) | This unit needs code, a contract, or a migration that the other one adds. It starts only after the other one merges or closes. |
| **File-fence wait** | Not stored. The Lead checks it at dispatch time. | The unit's `files` overlap a unit that is `building`, `review`, or `merge-ready`. It waits until that unit merges or closes. |

- The logical graph must have **zero cycles**. When you find a cycle, merge those issues into one unit or send one back to triage.
- Never write a file-fence wait into `blocked_by`.

## 5. Fence files

For each unit, list the files it will likely touch (from triage `touched_files` plus a read-only look). Two active units must share **zero** files.

When several units would add tests to one shared test file, give each unit its own new test file instead (for example `tests/test_<topic>_issue_<N>.py`). The units stay disjoint and run in parallel. Fence the new file, not the shared one.

Check every path in `files` against the `protected_paths` globs in `WORKFLOW.md`. Any match sets `operator_marked=yes`. Protected globs are not fence entries.

Order `XS` units that touch shared hub files (command tables, route lists, manifests, generated docs) first, so their fences clear quickly.

## 6. Lanes and parallel width

- **Same root cause** → one unit and one PR (step 3).
- **Different units that share a file** → one **lane**. Two units share a lane when they share any file, directly or through a chain of units. A lane runs its units one after another, in queue order, so its PRs never conflict.
- **Different lanes** share no file. Only units from different lanes run at the same time.

The number of workers is the smallest of three limits:

```text
workers = min(ceiling, lanes, machine budget)
```

- `ceiling` — `max_concurrent` from `WORKFLOW.md`: a number (default 2), or `auto`. With `auto` there is no fixed number: the lanes and the machine decide, up to 16 workers. The headless `pdd autopilot` loader reads only a number from 1 to 16, so write `auto` only in a repository that the headless command does not run.
- `lanes` — the lanes that have a unit ready to start.
- `machine budget` — the workers that pass the resource check in [autopilot-full](autopilot-full.md#window) before each start.

Example: `max_concurrent: 100`, with 10 issues in 4 groups of shared files, gives 4 lanes and at most 4 workers.

## 7. Write `units.tsv`

```text
unit	issues	blocked_by	lane	files	size	operator_marked	state
u1	#41,#57	-	L1	src/parse.rs;tests/parse.rs	S	no	queued
u2	#62	u1	L2	docs/cli.md	XS	no	blocked
u3	#70	-	L1	src/parse.rs	S	no	queued
```

- `lane`: the lane id from step 6. `u3` waits for `u1` because they share `src/parse.rs`.

- `size`: `XS` (docs or config only) | `S` (a small code change) | `M` | `L` (contract or multi-module). Ceremony scales with it.
- `operator_marked`: `yes` when a person said they will merge it, or when a file matches `protected_paths`. Those units stop at merge-ready.
- `state`: `blocked` → `queued` → `building` → `review` → `merge-ready` → `merged` | `closed` | `parked`.

Hand the queue to [autopilot-full](autopilot-full.md).
