# Prove changes honestly across project environments and long test runs

As a developer verifying a branch with `pdd prove`, I want environment-aware runner discovery, honest missing-runner verdicts, warning-safe summaries, and predictable wall-clock timeouts with clean teardown, so that healthy suites finish cleanly and environment gaps never masquerade as test failures.

## Acceptance criteria

1. After adding a passing check in my branch's `pdd.json`, `pdd prove --json` exits 0 and reports `trustMode: "worktree"`. With `--trust-base`, the same edit exits 3 without running the new command.
2. With only a prompt and its card edited and no matching check, `pdd prove` reports "Lint clean · no code files changed" and exits 0 when lint passes.
3. Two in-place proofs on the same worktree wait for one another and show the holder's PID and command. With `--isolated`, command output files stay out of my checkout and temporary worktrees are removed.
4. `pdd prove contrast --base main --test CMD --expect TEXT` reports "Proved" when the same test reproduces the expected bug on base and passes on head. Mixing `--focused` with the contrast test exits 2.
5. If `.pdd/live-test.md` exists, `pdd prove` prints "Live-test runbook: .pdd/live-test.md" and leaves the runbook steps for a person to run.
6. While a long command runs, `pdd prove` reports progress. A timed-out command and its child processes are stopped, and `pdd prove` exits 3 with the recent output tail.

## What must not change

- Explicit `pdd.json` `verify.test`, explicit `--trust-base` checks, shadow-binary blocking, and explicit `--timeout MIN` (1 to 120 whole minutes) limits keep their semantics.
- Actual failing tests still exit with code 1 (`Failed`). Missing runners still exit with code 3 (`Not proved`).
- Test discovery still prefers local project environments, and summaries keep passing test counts ahead of subsequent warnings.
- Contrast still reuses unchanged local dependency directories when setup is omitted.
