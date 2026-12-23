# Keep Autopilot running without losing issues

As a maintainer who leaves Autopilot running, I want every open issue handled even after a crash, so that I never check for missed work.

## Acceptance criteria

1. **all-issues-kept** With 7 new issues and 2 free slots, `plan_tick` returns 2 `decide` actions for the oldest issues and lists the other 5 under `waiting` with `summary.total_open_issues` equal to 7.
2. **crash-resumes** Issue #4272 with an unlocked lease on attempt 1 and no exit record returns `resume` with `attempt: 2`, and a crashed lease at attempt 3 settles as `parked` with `should_park: true`.
3. **live-worker-kept** A locked lease returns no action for its issue and occupies an active slot.
4. **idle-is-free** When every issue is settled and no pull requests need work, `actions` is empty, and changing `base_short_sha` keeps `compute_decision_key` `canonical_input` identical.
5. **finish-first** With 1 free slot, a green reviewed pull request is returned as `ship` before a new undecided issue, and a `ready` bug is built before a `ready` enhancement.
6. **interpreter-down** After `hosted_access_ineligible`, hosted-dependent work is paused, exactly 1 breaker card is returned, and an unchanged-contract bug continues.

## Rules to check

- Every open issue appears in `actions` or `waiting` with exact `summary` counts. Forbidden: dropping issues when slots are full or invalidating cached decisions on base SHA changes.
