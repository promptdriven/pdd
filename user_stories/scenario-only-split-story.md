# Run one companion file of a split Story with --scenario-only

As a developer working on a multi-file Story, I want to pass `--scenario-only` to `pdd test` or `pdd lint --remote` for one companion file while keeping unflagged runs strict, so that I can iterate quickly without mistaking a partial run for a full Story pass.

## Acceptance criteria

1. **accept-test-and-remote-lint-flags** Passing `--scenario-only` with an explicit scenario or Story target and compatible options (such as `--json`, `--fresh`, and `--no-jit`) is allowed and forwarded on both `pdd test` and `pdd lint --remote`.
2. **reject-invalid-scenario-only-invocations** Passing `--scenario-only` to offline `pdd lint` without `--remote`, with a value (`--scenario-only=foo`), with no target, with a directory target (including a trailing `/`), or with an incompatible flag (such as `--read`, `--offline`, or `--ai`) exits with code 2 before touching the network.
3. **scenario-only-pass-preserves-partial-story** A passing `pdd test` or `pdd lint --remote` run with `--scenario-only` on one companion of a split Story exits with code 0, reports the scenario passed while the Story stays partial, shows omitted sibling criteria in Story order (or sibling-omitted wording when no criteria were omitted), and blocks pass-cache and verification-record writes.
4. **scenario-only-readback-preserves-omitted-criteria** A saved `--read` readback of a passing `--scenario-only` batch keeps `scenario_only`, `partial_story`, and omitted sibling criteria from the saved receipt intact while staying ineligible for pass-cache and verification-record writes.
5. **scenario-only-in-scope-failure-fails** When an in-scope check fails or a `pdd test` batch runs zero checks during a `--scenario-only` run (even if the client returned exit code 0), the command exits nonzero, reports both the scenario and Story as not passed, and never writes pass caches or verification records.
6. **unflagged-split-file-enforces-strict-default** Running a single companion file without `--scenario-only` on either `pdd test` or `pdd lint --remote` when criteria or sibling files are omitted preserves exit code 5, marks the Story partial, leaves caches and verification records untouched, and guides the caller to run the full Story or pass `--scenario-only`.
7. **scenario-only-zero-omitted-never-caches-or-records** Even when a `--scenario-only` run has zero omitted criteria and all siblings ran, it never populates pass caches or qualifies for verification records.
8. **full-sibling-control-populates-cache-and-record** A live unflagged full-sibling `pdd test` pass exits with code 0, marks the Story passed, and qualifies for pass-cache and verification-record writes, while full-sibling `--read` readbacks and `pdd lint --remote` passes exit with code 0 and mark the Story passed without populating test pass caches or verification records.
9. **preserve-refusal-and-auth-errors** Refusals (exit code 4), auth or runtime errors (exit code 5 with `auth_missing`), and unexpected client exit 5 errors during `--scenario-only` preserve their nonzero exit codes even with zero executed checks, report neither scenario nor Story as passed, and never populate pass caches or verification records.

## What must not change

- Offline `pdd lint <file>` (without `--remote`) continues reading sibling companion files for full Story coverage.
- Packaged CLI command wiring, hosted bridge forwarding, and local runner record gating are verified in Code-Space integration tests once Code Space begins.
