# Orchestrate — several repositories, several days

A **Coordinator** runs Repo **Leads**. Each Lead runs [autopilot-full](autopilot-full.md) for one repository. Spawn depth is at most 3: Coordinator → Lead → Owner or review lane.

## Run store

One folder per run, under `state_root` from the profile (never inside a repository):

| File | Holds | Who writes |
|---|---|---|
| `preferences.md` | Standing orders from the person | The person, or the Coordinator on their request |
| `units.tsv` | Every unit, its repository, issues, lane, fence, and state | Leads |
| `ledger.tsv` | `ts repo unit pr head_sha event result patch_id` for each owner and review event (`patch_id` only on `verdict` rows) | Leads |
| `decisions.tsv` | `ts repo unit tier kind choice why` | Everyone |
| `gates.md` | Open questions that only a person can answer | Coordinator (the Lead in a single-repo run) |
| `<repo>/lead-handoff.md` | One Lead's handoff note | That Lead |

Paste `preferences.md` **verbatim** into every Lead and Owner spawn, and again on every resume.

## Three tiers of authority

1. **Tier 1 — Repo Lead (autonomous).** Triage, pick, spawn owners, run the review swarm, land in `mode: auto`, and re-queue work.
2. **Tier 2 — Coordinator.**
   - Stop-loss after the last review round (`max_repair_rounds + 1`).
   - A narrow waiver for a unit with zero P0 findings, pinned to `(base_sha, head_sha)`. Any new diff voids it.
   - Cross-repository order and shared machine resources: worker count, heavy-run slots, and disk.
3. **Tier 3 — Person only.** Product or PRD forks, billing or spend, production or other irreversible custody, and a P0 that no round could fix. Each goes into `gates.md` as one question with `A:` / `B:` options and `Recommended:`. Work that does not depend on the answer continues.

## 30-minute audit tick

Every 30 minutes the Coordinator checks:

- **Liveness** — each Lead and owner reported in the last tick. Restart or re-queue a silent one.
- **Capacity** — each Lead runs `min(ceiling, lanes, machine budget)` workers (see [pick](pick.md#6-lanes-and-parallel-width)). The machine check and the heavy-run slots in [autopilot-full](autopilot-full.md#window) are shared by every Lead on the machine. With `max_concurrent: auto` in several repositories, the machine check alone limits the total. Remove stale heavy-slot folders.
- **Disk and worktrees** — run [worktree-cleanup](worktree-cleanup.md) when free disk is low.
- **Protocol** — branch names, PR body contract, base-pinned review, and no self-merge.
- **Decision trail** — collect new rows from Leads into `decisions.tsv`.
- **Batch retro** — for each failure, encode the lesson into a playbook, a rule, or a test.

Each morning, run [metrics](metrics.md) for every repository and put the table at the top of `gates.md`.

## Lead handoff

Before a Lead's context gets too large, it writes `$RUN/<repo>/lead-handoff.md` and stops. The note lives in the run store, never in the repository.

```markdown
# Lead handoff — <repo> — <ts>
Standing orders: see preferences.md (paste verbatim)
Active units: <unit → PR → head_sha → state>
Waiting on: <review, CI, person, with links>
Next three actions: <ordered>
Lessons encoded this session: <file → rule>
```

The new Lead reads the handoff, `units.tsv`, and the trusted `WORKFLOW.md`, then resumes. It never trusts the handoff over live `gh` state.
