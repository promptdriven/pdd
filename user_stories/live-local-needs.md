# Get local proof ready

As a maintainer running Stories on a new development machine, I want `pdd doctor` to tell me what is ready and what I need to do, so that I can get live-local proof without guessing.

## Acceptance criteria

1. **plain-checklist** `pdd doctor` prints one checklist headed "PDD handles automatically:", "You need to do once:" and "Optional:". It lists the work PDD handles for postgres, missing git, the repo approval and the unavailable sandbox on the same run.
2. **ready-checklist** `pdd doctor --json` lists "Start and remove postgres." and "Use installed git." when both needs are ready. On a fresh supported sandbox it adds "Test the sandbox on the first live run." under automatic work. It lists zero required actions and keeps `--command-manifest` optional. Neither doctor command starts the project's code or services.
3. **repo-approval** Without a terminal or repo approval, `pdd test my-app --live-local` exits 3 with "Live-local is not ready. Run pdd doctor." and starts no local checks. In a terminal, answering "yes" saves approval and runs the check. A later approved run opens no prompt and needs no new approval.
4. **owner-auto-approval** `pdd test my-app --live-local` runs declared, ready postgres and git needs without asking when the owner has enabled automatic approval, then reports "Proved" and exits 0 when the check passes.
5. **missing-tool** `pdd test my-app --live-local` exits 3 and reports "Not proved" for a check that needs missing git. That check never runs.
6. **invalid-need** `pdd doctor` prints "Invalid local need: postgres." and exits 1 for a postgres image with a custom mount. `pdd test my-app --live-local` exits 2 when `pdd.json` declares a postgres image with a custom mount, a malformed `real` need missing target and limits, or a `test-api` need with a repo-supplied `must_match` pattern. Neither command starts a local check for the invalid need.
7. **linux-fallback-honesty** On a Linux host where AppArmor blocks `bwrap` and falls back to `locked-docker`, `pdd doctor --json` omits "Use installed psql." when `psql` is unavailable in the fallback container, reports the fallback gap and the Ubuntu AppArmor `bwrap` profile command under `once`, and exits 1 with zero sandbox calls.
