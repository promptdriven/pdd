# Unified stateless proof

Verifies a Git branch offline using diff-scoped lint, configured project checks, repository tests, and isolated base-vs-head bug-contrast proofs.

Passing tests on a branch mean little if the branch weakened its own checks, broke because a tool was missing, or never failed before a fix. Separating `Proved`, `Failed`, and `Not proved` while trusting merge-base configuration by default keeps every green result honest.

**In short**
- Starts when a person or check runs `pdd prove` for branch verification, or `pdd prove --test CMD --expect TEXT` for a bug-contrast proof.
- Limits: up to `100` configured checks, `10`-minute default per-step wall-clock timeout (`--timeout` accepts `1` to `120` whole minutes), and tracked files only unless `--include-untracked` is passed.
- When it says no: bad flags or a non-Git folder exit `2`; lint, diff, or test failures exit `1` (`Failed`); missing runners, signals, timeouts, missing capabilities, dirty worktrees under `--require-clean`, or untrusted edits exit `3` (`Not proved`).

![Inputs, outputs and dependencies of cli/prove](../../.pdd/cards/cli/prove.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_verify_config` | `{ raw, source_path: text }` | `{ configured, test, test_paths, trust_files, checks: [VerifyPath](../../contracts/lint-and-prove.md#verifypath)[], errors }` | — | — |
| `load_verify_config` | `{ root: text, git_ref?: text }` | `{ config, load_status }` | — | `git.show`, `fs.read_file`, `parse_verify_config` |
| `detect_host_capabilities` | `{ required_needs: text[] }` | `{ available, checked }` | — | `host.probe_capability` |
| `detect_repo_test_command` | `{ root: text, env }` | `text \| null` | — | `fs.read_file`, `host.probe_capability` |
| `summarize_output` | `{ stdout: text, stderr: text, setup_error: text, timed_out: bool }` | `text` | — | — |
| `run_prove` | `{ cwd, base?, focused?, trust_worktree?, trust_base?, require_clean?, timeout_minutes?, test?, expect?, json? }` | `{ exit_code: int, outcome: text, receipt?: [ProveReceipt](../../contracts/lint-and-prove.md#provereceipt) }` | `invalid_args`, `not_git_repo` | `repo-hygiene-lint.run_offline_lint`, `git.exec`, `process.spawn` |

## External ports

- `fs.read_file`
- `git.show`
- `git.exec`
- `host.probe_capability`
- `process.spawn`

## Dependencies

- [ProveReceipt](../../contracts/lint-and-prove.md#provereceipt)
- [VerifyPath](../../contracts/lint-and-prove.md#verifypath)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md)
- [File owner lookup](file-owner.prompt.md)

</details>

## Sam proves a feature branch

Sam edits `src/billing.rs` on her feature branch and runs `pdd prove`. The verifier finds her local merge base against `main` (`a1b2c3d`) offline and reads `pdd.json` from that merge base. It runs diff-scoped offline lint and diff hygiene checks first. Next it matches `src/billing.rs` to the `billing-unit` check in merge-base `pdd.json`, runs that check, and runs `cargo test`. Every step finishes within the `10`-minute wall-clock limit. It prints `Compared with main (a1b2c3d):` followed by `Proved.` and exits `0`.

## Three honest outcomes

**Missing tools, signal stops, timeouts, missing capabilities, and untrusted config changes always return `Not proved` (`exit 3`) with clear fix steps, never `Proved` or `Failed`.**

| Case | Outcome | Exit |
|---|---|---|
| Bad flags (`--timeout` outside `1..120`, invalid `--expect-match`, incomplete `--test` and `--expect`, `--overlay` with `--exact-base` or `--no-overlay`, or outside a Git repository) | `Failed` | `2` |
| Lint error, diff hygiene error (conflict markers, focus markers, or shadow binaries), invalid verify config, or a failing check or test | `Failed` | `1` |
| Unresolved local base ref, dirty or unknown worktree under `--require-clean`, missing runner (`126`, `127`, or missing-runner output), signal stop (`SIGINT`/`130`, `SIGTERM`/`143`, or exit `129..192`), wall-clock timeout, missing host capability, unverified changed or deleted test files, uncovered code files under `--focused`, unreadable config, or untrusted merge-base edits | `Not proved` | `3` |
| Lint, diff hygiene, matched checks, and tests all pass | `Proved` | `0` |

For example: if `pytest` is missing (`exit 127`) during `pdd prove`, the outcome is `Not proved` with `[test-runner-unavailable]` and exit `3`, not `Failed` (`exit 1`).

## Reading project config and picking runners

### `parse_verify_config`

Reads the `verify` section of `pdd.json` into structured test, path-scope, trust-file, and check entries, collecting schema errors instead of throwing.

**Every invalid check entry is recorded in `errors` so broken configuration never silently falls back to auto-detected tests.**

The `verify` object accepts `test` (a nonblank command), `test_paths` (globs deciding when `verify.test` must run), `trust_files` (globs guarding sensitive files under merge-base trust), and `checks` (alias `paths`, up to `100` unique IDs with non-empty `when` globs, nonblank `run`, and optional `needs`, `scope`, and `tier` in `simulated`, `real-host`, or `adversarial`).

For example: declaring `101` items under `verify.checks` records a validation error in `errors` and blocks execution.

### `load_verify_config`

Loads `pdd.json` from either a Git ref via `git show <ref>:pdd.json` or from disk, rejecting symlinks and unreadable bytes.

**An invalid or unreadable `pdd.json` fails closed instead of falling back to an auto-detected test command.**

It reports `load_status` as `ok`, `absent`, `invalid`, or `unreadable`.

For example: when `pdd.json` does not exist at `base_sha`, `load_verify_config` returns `absent` and lets `pdd prove` fall back to auto-detected tests.

### `detect_host_capabilities`

Probes only the host capabilities named in matched checks' `needs` lists (such as `cargo`, `node`, `npm`, `python3`, `docker`, or `browser`) and reports which ones are ready.

**Any matched check missing a required capability is skipped as `not-proved` and marks the overall run `Not proved` (`exit 3`).**

For example: if a matched check lists `needs: ["docker"]` on a machine without Docker, that check does not run and the receipt reports `Not proved`.

### `detect_repo_test_command`

Picks the repository's default test command when `verify.test` is absent, preferring local project environments over global binaries.

**Repo-local virtualenvs and lockfile-matched package managers always take priority over bare global commands.**

It checks ecosystems in this order:

- Node (`package.json`): lockfile-matched `pnpm test`, `yarn test`, `bun run test`, or `npm test` when `scripts.test` is real, else `npx vitest run`, `npx jest`, or `bun test`.
- Go (`go.mod`): `go test ./...`.
- Rust (`Cargo.toml`): `cargo test`.
- Python (`pyproject.toml`, `pytest.ini`, `setup.cfg`, `conftest.py`): untracked non-symlink `.venv/bin/pytest` or `venv/bin/pytest`, then `uv run pytest`, `poetry run pytest`, `python3 -m pytest`, or `pytest`, prepending `PYTHONPATH=src ` on Unix when `src/` exists. Falls back to `python3 -m unittest discover -s <tests|test>` when `setup.py` or `requirements.txt` exists.
- Other ecosystems: `bundle exec rspec`, `ruby run-test.rb`, `rake test`, `swift test`, `./gradlew test`, `mvn test`, and `ctest`.

For example: a Python project with `.venv/bin/pytest` and a `src/` folder returns `PYTHONPATH=src .venv/bin/pytest`.

### `summarize_output`

Picks the clearest test summary or failure line from command output while skipping warning lines and blank separators, and redacts any secret values.

**Process exit status stays the sole truth for pass or fail, while warning noise never hides the real test summary.**

It skips warning lines (`Warning:`, `WARN`, `WARNING`, `DeprecationWarning:`, `UserWarning:`, `RuntimeWarning:`, `FutureWarning:`, `Pytest*Warning:`) and prefers a canonical test-runner summary line over trailing warnings.

For example: when a passing suite prints `=== 12 passed in 0.42s ===` followed by `PytestWarning: (rm_rf) error removing /tmp/x`, it reports `=== 12 passed in 0.42s ===`.

## Running branch verification and bug contrast

### `run_prove`

Runs either the diff-scoped verification pipeline or isolated base-vs-head bug-contrast mode and returns `{ exit_code, outcome, receipt }` in schema `pdd.prove.v2`.

**By default `pdd prove` enforces merge-base trust (`--trust-base` is an explicit alias), and `--trust-worktree` opts into local working-tree config for developer iteration.**

- Merge-base trust: by default (and with `--trust-base`), `pdd prove` reads `verify` config and lint overrides strictly from `git show <base_sha>:pdd.json`, rejects custom `--focused CMD` (`[trust-base-focused-command]`), flags branch edits to `pdd.json` `verify` (`[trust-base-verify-config]`) or lint overrides (`[trust-base-lint-config]`), and withholds commands when touched files match `verify.trust_files` (`[trust-base-files]`). Passing `--trust-worktree` runs against working-tree `pdd.json` and allows custom `--focused CMD`.
- Worktree scope: compares tracked files against the local merge base (opting untracked files in with `--include-untracked`). Records `proofScope` as `commit`, `working-tree`, or `unknown`. Passing `--require-clean` stops before running any command with `[dirty-worktree]` and exit `3` when uncommitted changes exist; otherwise a green run on a dirty tree warns on `stderr`.
- Pipeline and focused runs: runs diff-scoped offline lint, diff hygiene (blocking shadow binaries with `[diff-shadow-bin]` before commands run), matched `verify.checks` (alias `verify.paths`), and then `verify.test` (or auto-detected tests). Passing `--focused` skips repo-wide `verify.test`, and `--focused CMD` runs `CMD` directly. Whenever repo-wide tests are skipped, any changed or deleted test file lacking a passing covering check reports `[unverified-changed-tests]`, and uncovered code files under `--focused` report `[focused-no-checks-matched]` or `[focused-uncovered-files]`. `verify.test_paths` skips `verify.test` only when no touched file matches `test_paths` and every changed test file is already covered by a passing check. Default human output leads with `Compared with <base> (<7-char sha>):` and hides `Proof tiers:` unless `--verbose` is passed; `--json` prints the `pdd.prove.v2` receipt.
- Timeouts, signals, and teardown: every shell command runs in an isolated process group with scrubbed credentials and a `10`-minute default wall-clock timeout (`--timeout` accepts `1` to `120` whole minutes). On timeout, it sends `SIGTERM` to the process group, waits `2` seconds for pipes to close, then sends `SIGKILL` (or terminates the Windows Job Object) so silent grandchildren cannot survive, and returns `Not proved` (`exit 3`) with the recent output tail. External signals (`SIGINT`/`130`, `SIGTERM`/`143`, or exit `129..192`) report `[test-interrupted]` or `[check-interrupted]`, and missing runners (`126`, `127`, or missing-runner output) report `[test-runner-unavailable]` or `[check-runner-unavailable]`.
- Bug-contrast mode (`--test CMD --expect TEXT`): checks out disposable detached base and head worktrees, mirrors tracked changes plus changed tests and optional `--overlay GLOB` files (unless `--exact-base` or `--no-overlay` is passed), safely symlinks unchanged local dependency folders (`node_modules`, `.venv`, `venv`) when `--setup` and `--exact-base` are omitted, runs `--test` on both worktrees, and always cleans up both worktrees. Matches base failure against `--expect` using `--expect-match` (`substring` default, `regex`, or `exit-nonzero`), returning `Proved` (`exit 0`) only when base fails with the expected match and head passes.

For example: running `pdd prove --timeout 180` says no with `invalid_args` and exit `2` before inspecting any files.

It says no when:

- `--timeout` is outside `1..120`, `--expect-match` is invalid, `--test` and `--expect` are incomplete, or `--overlay` is paired with `--exact-base` or `--no-overlay` → `invalid_args`
- the working directory is not inside a Git repository → `not_git_repo`
