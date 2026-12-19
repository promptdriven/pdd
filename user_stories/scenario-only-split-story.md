# Run one companion file of a split Story with --scenario-only

As a developer working on a multi-file Story, I want to pass `--scenario-only` to `pdd test` or `pdd lint --remote` for one companion file while keeping unflagged runs strict, so that I can iterate quickly without mistaking a partial run for a full Story pass.

## Acceptance criteria

1. **accept-test-and-remote-lint-flags** Passing `--scenario-only` with an explicit scenario file and compatible options (such as `--json` and `--fresh`) is allowed and forwarded on both `pdd test` and `pdd lint --remote`.
2. **reject-invalid-scenario-only-invocations** Passing `--scenario-only` to offline `pdd lint` without `--remote`, with a value (`--scenario-only=foo`), with no target, with a directory target, or with a conflicting flag such as `--affected` exits with code 2 before touching the network.
3. **scenario-only-pass-preserves-partial-story** A passing `pdd test` run with `--scenario-only` on one companion of a split Story exits with code 0, reports the scenario passed while the Story stays partial, preserves omitted sibling criteria in Story order, and blocks pass-cache and verification-record writes.
4. **scenario-only-readback-preserves-omitted-criteria** A saved `--read` readback of a passing `--scenario-only` batch keeps `scenario_only`, `partial_story`, and omitted sibling criteria intact while staying ineligible for pass-cache and verification-record writes.
5. **scenario-only-in-scope-failure-fails** When an in-scope check fails during a `--scenario-only` run, the command exits nonzero, reports both the scenario and Story as not passed, and never writes pass caches or verification records.
6. **unflagged-split-file-enforces-strict-default** Running a single companion file without `--scenario-only` on either `pdd test` or `pdd lint --remote` when sibling criteria are omitted preserves exit code 5, marks the Story partial, leaves caches and verification records untouched, and guides the caller to run the full Story or pass `--scenario-only`.
7. **scenario-only-zero-omitted-never-caches-or-records** Even when a `--scenario-only` run has zero omitted criteria, it never populates pass caches or qualifies for verification records.
8. **full-sibling-control-populates-cache-and-record** An unflagged full-sibling `pdd test` pass exits with code 0, marks the Story passed, and qualifies for pass-cache and verification-record writes, while a full-sibling `pdd lint --remote` pass exits with code 0 and marks the Story passed without populating test pass caches or verification records.

## What must not change

- Offline `pdd lint <file>` (without `--remote`) continues reading sibling companion files for full Story coverage.
- Refusals, auth failures, and runtime errors keep their nonzero exit codes and never report a pass.
- Packaged CLI command wiring, hosted bridge forwarding, and local runner record gating are verified in Code-Space integration tests once Code Space begins.
