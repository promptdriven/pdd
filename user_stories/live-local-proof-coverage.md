# See what each runtime part proved

As a developer who ships an app and its worker together, I want to see what each part proved, so that I can tell when a passing simulation still needs a live check.

## Acceptance criteria

1. **quick-feedback** `pdd test my-app --mock --json` exits 0 and reports "Simulated" for the app, the worker, and the sync clause when their simulated checks pass. It starts no local dependencies.
2. **live-hint** A passing `pdd test my-app --mock --json` says "Run pdd test for local proof." when required live proof is missing or stale. It omits the hint when live proof is current or when the selected clauses only require simulation (which needs no `--mock`).
3. **partial-proof** `pdd prove --json` reports "Live-local" for the app and "Not proved" for the worker when the worker has only passed in simulation. The sync clause is "Not proved" and the command exits 3.
4. **complete-proof** With the repo approved and its needs ready, `pdd .` automatically checks both parts. It reports "Live-local" for the two parts and the sync clause, reports "Simulated" for the simulation-only summary clause, and exits 0 with "Proved".
5. **check-failure** If the app's live check fails and the worker has no live result, `pdd prove --json` exits 1 with "Failed". The sync clause still shows "Not proved".
6. **prompt-space-live-local** In a pure Prompt Space project with `pdd.json` `needs` and no `--command-manifest`, `pdd test my-app --json` executes inside the throwaway sandbox by default, reports "Live-local" for the required part and clause, and exits 0 with "Proved".
