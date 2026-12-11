# Unified stateless proof and feature map verification

Runs one stateless, repository-agnostic proof engine (`pdd prove`) backed by merge-base `pdd.json` verification recipes, offline lint, formal verification, and anti-tamper guards, plus isolated base-vs-head bug-contrast proofs.

Passing tests on a branch mean little if the branch weakened its own test scripts, skipped unmapped production files, or broke because a tool was missing. Separating `Proved`, `Failed`, and `Not proved` while trusting only the merge-base configuration guarantees every green receipt reflects real verification.

**In short**
- Starts when a person or check runs `pdd prove` for diff-scoped verification or `pdd prove --test CMD --expect TEXT` for bug-contrast proof.
- Limits: up to `100` `verify.paths`, `25` `verify.external`, and `25` `verify.perf` recipes (`1..10` samples, `0..500%` max regression), `--timeout` in `1..120` minutes, and `5`-minute default idle window.
- When it says no: invalid flags or non-Git folders exit `2`; lint, shadow-binary, or test failures exit `1` (`Failed`); missing runners, signals, timeouts, unmapped surfaces, or tampered scripts exit `3` (`Not proved`).

![Inputs, outputs and dependencies of cli/prove](prove.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_verify_config` | `raw`, `source_path` | `{ configured, source, test, test_paths, report, formal_command, mutation_command, paths, external, perf, errors }` | — | — |
| `load_verify_config` | `root_or_object`, `git_ref` | `{ configured, source, test, test_paths, report, formal_command, mutation_command, paths, external, perf, errors, load_status }` | — | `git.show`, `fs.read_file`, `parse_verify_config` |
| `is_production_surface_file` | `file_path` | `boolean` | — | `file-owner.resolve_owners` |
| `match_verify_paths` | `verify_config`, `touched_files` | `{ matched, changed_surfaces, unmapped_surfaces }` | — | `is_production_surface_file` |
| `match_external_checks` | `verify_config`, `touched_files` | `VerifyPath[]` | — | — |
| `match_perf_checks` | `verify_config`, `touched_files` | `VerifyPath[]` | — | — |
| `extract_perf_metric` | `metric`, `duration_ms`, `stdout` | `{ ok, value, reason }` | — | — |
| `evaluate_perf_budget` | `base_samples`, `head_samples`, `max_regression_pct`, `max_absolute_ms`, `min_delta_ms`, `metric` | `{ passed, base_median, head_median, delta, pct_change, reason, summary }` | — | — |
| `detect_host_capabilities` | `required_needs`, `options` | `{ available, checked }` | — | `host.probe_capability` |
| `match_capabilities` | `needs`, `capability_state` | `{ satisfied, missing }` | — | — |
| `detect_repo_test_command` | `root`, `options` | `string \| null` | — | `fs.read_file`, `host.probe_capability` |
| `summarize_test_output` | `stdout`, `stderr`, `setup_error`, `timed_out`, `stuck_reason` | `string` | — | — |
| `run_prove` | `options` | `{ exit_code, outcome, receipt }` | `invalid_args`, `not_git_repo` | `repo-hygiene-lint.run_offline_lint`, `formal-verify.run_formal_verification`, `git.exec`, `process.spawn`, `stuck_watch.check` |

## External ports

- `fs.read_file`
- `git.show`
- `git.exec`
- `host.probe_capability`
- `process.spawn`
- `stuck_watch.check`

## Dependencies

- [ProveReceipt](../../contracts/lint-and-prove.md#provereceipt)
- [VerifyPath](../../contracts/lint-and-prove.md#verifypath)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md)
- [Formal verification](formal-verify.prompt.md)
- [File owner lookup](file-owner.prompt.md)

</details>

## Proving a change with Sam

Sam edits `src/billing.rs` on her feature branch and runs `pdd prove`. The engine resolves her local merge base against `main` (`a1b2c3d`) offline, reads `pdd.json` strictly from that merge base, and runs offline lint and shadow-binary checks first. It maps `src/billing.rs` to the matched `billing-unit` recipe in `verify.paths`, verifies no referenced script was tampered with, runs the recipe and code-bound formal checks, and then runs the repository's `cargo test` suite. Every phase passes. It prints `Compared with main (a1b2c3d): Proved`, emits a `pdd.prove.v2` receipt when `--json` is passed, and exits `0`.

## Three distinct outcomes and exit codes

**Missing recipes, absent host capabilities, missing runners, environment setup crashes, signals, and stuck or timed-out commands always produce `Not proved` (`exit 3`) with explicit fix guidance, never `Proved` or `Failed`.**

| Condition | Outcome | Exit |
|---|---|---|
| Invalid CLI arguments (`--timeout` out of `1..120`, missing `--test` or `--expect`, or outside a Git repository) | `Failed` | `2` |
| Lint error, diff error, shadow binary, or failing test, verify, or formal assertion | `Failed` | `1` |
| Missing runner (`126`/`127`, `ENOENT`, missing-runner stderr), signal interruption (`SIGINT`/`130`, `SIGTERM`/`143`, any non-timeout signal or exit `129..192`), stuck or timed-out command, missing capability, unmapped surface, unrun modified test file under `--focused`, dirty or unknown worktree under `--require-clean`, or untrusted config or script edit | `Not proved` | `3` |
| All checks, matched verify paths, formal verification, and tests green | `Proved` | `0` |

For example: if `pytest` is missing (`exit 127`) during `pdd prove`, the outcome is `Not proved` with `[test-runner-unavailable]` and exit `3`, not `Failed` (`exit 1`).

## Reading and matching the verification map

### `parse_verify_config`

**Parses and validates a `pdd.json` `verify` object into structured test, path, external, formal, mutation, and performance recipes, collecting any schema errors without throwing.**

`verify` accepts optional `test`, `test_paths`, `report`, `formal_command`, `mutation_command`, `paths[]` (up to `100` unique IDs; optional `tier` in `simulated`, `real-host`, or `adversarial`), `external[]` (up to `25` unique IDs; optional `kind` in `cli`, `web`, `playwright`, or `command`; optional `timeout_ms` `100..1800000`; omitted `when` matches every PR), and `perf[]` (up to `25` unique IDs; `metric` defaults to `duration_ms` or `json:<field>`; `max_regression_pct` defaults to `20` in `0..500`; optional `max_absolute_ms > 0`; `min_delta_ms >= 0` defaulting to `50` for `duration_ms` and `0` for `json:*`; `samples` `1..10` defaulting to `1`; optional `timeout_ms` `100..1800000`). For example: declaring `101` items in `verify.paths` records a validation error in `errors`.

### `load_verify_config`

**Loads `pdd.json` safely from disk (rejecting symlinks) or from `git show <git_ref>:pdd.json`, returning `load_status` as `ok`, `absent`, `invalid`, or `unreadable`.**

For example: when `pdd.json` does not exist at `base_sha`, `load_verify_config` returns `configured: false` and `load_status: "absent"`.

### `is_production_surface_file`

**Decides whether a touched repository path is a production surface that must be covered by a verification recipe.**

It excludes docs (`docs/**`), prompts (`prompts/**`, `*.prompt.md`), Stories (`user_stories/**`, `pdd/stories/**`), contracts (`contracts/**`), verification harnesses (`verify/**` and repo-relative harness scripts under `verify/`, `tests/`, `__tests__/`, `e2e/`, `harness/`, `scripts/(verify|check|smoke|prove|e2e|integration|test)*`, or root `verify[-_.]*` referenced by `verify.paths[].run`, never stripping `src/`, `bin/`, `lib/`, `app/`, `cmd/`, `pkg/`, `internal/`, `crates/`, or files matched by `verify.paths[].when`), Markdown (`*.md`, `*.mdx`), root docs (`README`, `CHANGELOG`, `LICENSE`, `AGENTS`, `CLAUDE`), PDD configs (`pdd.json`, `pdd-workspace.json`, `pdd-bindings.json`), test-owned paths, cache and OS artifacts (`node_modules/`, `.venv/`, `venv/`, `.DS_Store`, `.gitignore`), `CODEOWNERS` (root and `docs/CODEOWNERS`), and root `.github/**` automation (case-insensitive). Runtime manifests and non-root `.github/` paths stay production surfaces. Explicit `verify.paths` globs still match and run recipes for excluded files, and merge-base tamper guards still protect referenced harness scripts.

For example: `docs/guide.md` returns `false`, while `crates/billing/src/lib.rs` and `Cargo.toml` return `true`.

### `match_verify_paths`

**Matches touched files against `verify.paths` globs and separates covered production surfaces from `unmapped_surfaces`.**

For example: if `src/billing.rs` is touched and no `verify.paths[].when` glob matches it, `unmapped_surfaces` contains `src/billing.rs`.

### `match_external_checks`

**Returns every `verify.external` recipe whose `when` globs match at least one touched file, or that omits `when` to match every change.**

### `match_perf_checks`

**Returns every `verify.perf` recipe whose `when` globs match at least one touched file.**

## Performance budgets, host capabilities, and test detection

### `extract_perf_metric`

**Extracts one finite numeric measurement from either `duration_ms` or a `json:<field>` line in `stdout`, failing closed when missing or non-finite.**

For example: with `metric: "json:p95_ms"` and `stdout` containing `{"p95_ms": 42.5}`, it returns `{ ok: true, value: 42.5 }`.

### `evaluate_perf_budget`

**Compares base and head sample medians deterministically against `max_regression_pct`, optional `max_absolute_ms`, and `min_delta_ms`, failing closed on sparse or non-finite samples or invalid budget settings.**

For example: with base median `100` ms, head median `135` ms, `max_regression_pct: 20`, and `min_delta_ms: 50`, the delta (`35` ms) is under `50` ms so the budget passes; at `160` ms (`+60` ms, `+60%`) it fails.

### `detect_host_capabilities`

**Lazily probes only the host capabilities named in `required_needs` (such as `tty`, `browser`, `docker`, `mobile-device`, `account:<name>`, or custom strings) and returns what is available.**

### `match_capabilities`

**Checks a recipe's `needs` list against probed host capabilities and reports whether all needs are `satisfied` or lists each `missing` capability.**

### `detect_repo_test_command`

**Chooses the repository's default test command when merge-base `verify.test` is absent, preferring repo-local environments before global binaries.**

It checks ecosystems in order:

- Node (`package.json`): lockfile-aware `pnpm test`, `yarn test`, `bun run test`, or `npm test` when `scripts.test` is defined, else `npx vitest run` or `bun test`.
- Python (`pyproject.toml`, `pytest.ini`, `setup.cfg`, `conftest.py`): untracked non-symlink `.venv/bin/pytest`, `venv/bin/pytest`, `uv run pytest`, `poetry run pytest`, `python3 -m pytest`, else `pytest`; prepends `PYTHONPATH=src ` when `src/` exists.
- Polyglot fallbacks: `go test ./...`, `cargo test`, `python3 -m unittest discover`, `bundle exec rspec`, `ruby run-test.rb`, `rake test`, `swift test`, `./gradlew test`, `mvn test`, and `ctest`.

For example: a Python repository with `.venv/bin/pytest` and `src/` returns `PYTHONPATH=src .venv/bin/pytest`.

### `summarize_test_output`

**Extracts the most useful failure or summary line from `stdout` and `stderr` while ignoring warning noise, leaving process exit status as the sole pass-or-fail truth.**

It skips warning lines (`PytestWarning:`, `DeprecationWarning:`, `UserWarning:`, `WARN`, `WARNING:`) and surfaces setup errors, timeouts, or stuck reasons ahead of ordinary output.

## Running full verification and bug-contrast proofs

### `run_prove`

**Executes the complete diff-scoped proof pipeline or isolated base-vs-head bug-contrast mode, returning `{ exit_code, outcome, receipt }` in schema `pdd.prove.v2`.**

- Merge-base trust and tamper guards: zero-flag `run_prove` reads `verify` config strictly from `git show <base_sha>:pdd.json`, enforces merge-base lint severities and scenario budgets, and compares referenced `package.json` scripts and repo-relative harness scripts against `base_sha`. Shadow binaries under `node_modules/.bin/`, `.venv/bin/`, or `venv/bin/` fail immediately as `Failed` (`[diff-shadow-bin]`) before any command runs. Tampered `package.json` scripts or pytest configs block all repository test, verify, and formal commands as `Not proved`; an edited referenced repo script withholds only commands naming it (`untrusted_scripts` or a `withheld` phase) while untouched commands still run.
- Multi-part integration: when `product/plan.md` defines at least `2` distinct product parts, require a cross-part integration recipe in merge-base `verify.paths` (`[multi-part-integration-missing]`), report `[multi-part-integration-withheld]` when withheld by tamper checks, and fail closed with `[multi-part-plan-unparseable]`, `[product-boundary-unwired]`, or `[product-boundaries-unparseable]` when boundaries are broken.
- Phases, output, and CLI pin: resolve the local merge base offline (hinting `pdd prove --base <branch>` when absent). Run offline lint, diff spotlight, tamper and shadow-binary guards, matched `verify.paths[]`, code-bound formal verification (even when `changed_surfaces` is empty; model-only proofs yield `Not proved`), then `verify.test`. Record `completed_phases`, all 3 proof-tier labels (`simulated`, `real-host`, `adversarial`), and `cli_version_check` (`unconstrained`, `ok`, `drift`, `invalid` against `pdd.json` `cli_version` and `min_cli_version`) in `pdd.prove.v2` JSON. Default human text leads with `Compared with <base> (<7-char sha>): ...` and hides `Formal: not-applicable` and `Proof tiers:` unless `--verbose` is set.
- Timeouts and stuck watching: `--timeout` enforces `1..120` minutes. Without `--timeout`, commands producing fresh output keep running; silence across the idle window (default `5` minutes) with under `5%` CPU usage (or up to `6` idle windows when silently CPU-busy) or repeated normalized output triggers `stuck_watch.check` (disabled by `PDD_PROVE_LLM_WATCH=0` or offline), cleanly killing the POSIX process group and reporting `Not proved` with the aborted phase and frozen log tail. Missing runners produce `[test-runner-unavailable]` or `[verify-path-runner-unavailable]`; external signals produce `[test-interrupted]` or `[verify-path-interrupted]` naming the signal and are never cleared by `--expect`.
- Scoped skipping, base-failure isolation, and worktree state: skip repo-wide `verify.test` when `--focused` is set (still reporting `Not proved` `[focused-unrun-tests]` for modified runnable test files not covered by executed recipes or formal checks) or when merge-base `verify.test_paths` matches zero touched files and `unmapped_surfaces` is empty. When candidate `verify.test` fails cleanly with structured test IDs (Python `unittest`/`pytest`, Rust `cargo test`, Node/TAP, Jest/Vitest, Go) and no compile, syntax, or collection crash, run `verify.test` once in a disposable `base_sha` worktree and isolate failures as `preexisting_base_failures` only if every candidate failing ID also fails in base. Inspect `git status --porcelain` (`proof_scope`: `commit`, `working-tree`, or `unknown`), failing closed as `Not proved` (`[dirty-worktree]`) under `--require-clean` or warning to `stderr` when exiting `0` on a dirty tree.
- Bug-contrast mode (`--test CMD --expect TEXT`): mirror modified, deleted, and untracked files (plus colocated or `--overlay` test files) into disposable detached base and head worktrees with symlink-escape rejection (`O_NOFOLLOW`) and safe linking of unchanged local dependency folders when `--setup` is omitted; scrub credential and session env families (`GH_*`, `GITHUB_*`, `CLAUDE*`, `ANTHROPIC_*`, `OPENAI_*`, `CODEX_*`, `HERDR_*`, `PDD_*`, `AWS_*`, `*_TOKEN`, `*_SECRET`, `*_API_KEY`, `*_PASSWORD`); classify setup, import, syntax, compile, and signal errors as `Not proved` (clearing `SyntaxError`, `ImportError`, or `FileNotFoundError` only when no hard failure occurred and `--expect` names that error class with detail matching that exact normalized line); report `Proved` only when base fails cleanly with `--expect` and head passes; always clean up both worktrees.

For example: running `pdd prove --timeout 180` says no with `invalid_args` and exit `2` before inspecting any files.

It says no when:

- `--timeout` is outside `1..120`, or `--test` and `--expect` are not paired properly → `invalid_args` (exit `2`)
- the working directory is not inside a Git repository → `not_git_repo` (exit `2`, concise Git-required message on `stderr`)
