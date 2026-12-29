# Get lint errors only for real problems

As a developer in any kind of project, I want `pdd lint` to report only what the files prove, so that I do not lose time on work that is correct.

## Acceptance criteria

1. **shared-sample-data-passes** A test loads a shared sample file with `approval_policies`, `sessions`, and `devices`, and checks only that `approval_policies` has `0` items. `pdd lint --fail-on-warning` exits `0` with no findings.
2. **screen-names-do-not-matter** The screens `dashboard` and `report` exist, and `report` has no link back. `pdd lint --fail-on-warning` exits `0` with no findings.
3. **missing-file-is-reported** A prompt links a missing contract file under `## Dependencies`. `pdd lint` exits `1` with one `broken-dependency-link` error.
4. **old-settings-still-work** A `pdd.json` that turns off the removed check `unbacked-world-seed` gives no findings, and `pdd lint` exits `0`.

## What must not change

- Lint runs offline, with no AI calls and no network calls.
