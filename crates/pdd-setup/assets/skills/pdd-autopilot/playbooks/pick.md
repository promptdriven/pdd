# Pick — order the backlog and fence files

Goal: turn `ready` issues into an ordered queue that owners can work in parallel without collisions. Picking is read-only. It writes only `units.tsv` in the run store.

## 1. Collect

Take every issue that [triage](triage.md) marked `ready`. Skip issues with an open `blocked_by` parent and issues labeled with any `exclude_labels` from `WORKFLOW.md`. Issues with the priority label (default `pdd:autopilot`) go first.

## 2. Shard big backlogs first

With more than 30 ready issues, split them into topic piles of 12–18 issues each, grouped by subsystem or shared files. Pick inside one pile at a time. A pile is done when its queue is empty, not when the day ends.

## 3. Group repeats (Rule of Two)

When two or more issues share one root cause, make **one unit**: the root-cause issue first, the others as children closed by the same PR. When a general fix is too big for one PR, send the root-cause issue back to triage as `needs-beef` instead of patching each symptom.

## 4. Build the `blocked_by` DAG

- An edge `A blocked_by B` exists when A needs code, a contract, or a migration that B adds.
- The graph must have **zero cycles**. When you find a cycle, merge those issues into one unit or send one back to triage.
- Start only units whose parents are merged.

## 5. Fence files

For each unit, list the files it will likely touch (from triage `touched_files` plus a read-only look). Two active units must share **zero** files. When two units overlap, run them one after the other. Protected paths (`WORKFLOW.md` `protected_paths`) count as files too.

## 6. Write `units.tsv`

```text
unit	issues	blocked_by	files	size	operator_marked	state
u1	#41,#57	-	src/parse.rs;tests/parse.rs	S	no	queued
u2	#62	u1	docs/cli.md	XS	no	queued
```

- `size`: `XS` (docs or config) | `S` | `M` | `L` (contract or multi-module). Ceremony scales with it.
- `operator_marked`: `yes` when a person said they will merge it, or when it touches protected paths. Those units stop at merge-ready.
- `state`: `queued` → `building` → `review` → `merge-ready` → `merged` | `parked`.

Hand the queue to [autopilot-full](autopilot-full.md).
