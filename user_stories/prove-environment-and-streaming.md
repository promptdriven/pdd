# Prove changes honestly across project environments and long test runs

As a developer verifying a branch with `pdd prove`, I want environment-aware runner discovery, honest missing-runner verdicts, warning-safe summaries, and predictable wall-clock timeouts with clean teardown, so that healthy suites finish cleanly and environment gaps never masquerade as test failures.

## Acceptance criteria

1. Running `pdd prove --json` on a Python repository whose local `.venv/bin/pytest` is absent and where `pytest` is not on `PATH` exits with code 3 (`Not proved`) with fix guidance, never exit 1 (`Failed`).
2. When a passing test suite prints `=== 12 passed in 0.42s ===` followed by `PytestWarning: (rm_rf) error removing /tmp/x`, `pdd prove --json` exits with code 0 (`Proved`) and reports the passing summary line rather than the warning line.
3. On a repository without `verify.test`, `pdd prove` prefers local project environments (such as `.venv/bin/pytest`, `uv run pytest`, `poetry run pytest`, or lockfile-matched Node package managers) before bare global binaries, and runs fast offline lint, diff hygiene, and matched `verify.checks` (alias `verify.paths`) before the full test suite.
4. By default `pdd prove` enforces merge-base `pdd.json` trust (`--trust-worktree` opts into working-tree config; `--trust-base` is an explicit alias) and applies a 10-minute default per-step wall-clock `--timeout` (accepting 1 to 120 whole minutes), tearing down the entire process group cleanly on timeout or signal interruption and reporting `Not proved` (exit 3) with the recent output tail.
5. Running `pdd prove --base main --test CMD --expect TEXT` without `--setup` reuses unchanged local dependency directories (`node_modules`, `.venv`, `venv`) inside disposable worktrees via temporary symlinks without mutating the caller checkout, and skips symlinking when manifests or lockfiles changed.

## What must not change

- Explicit `pdd.json` `verify.test`, merge-base trust checks (default and `--trust-base`), shadow-binary blocking, and explicit `--timeout MIN` (1 to 120 whole minutes) limits keep their semantics.
- Actual failing tests still exit with code 1 (`Failed`).
