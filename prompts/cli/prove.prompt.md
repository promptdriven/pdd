# Unified stateless proof

Verifies a Git branch offline using diff-scoped lint, configured project checks, repository tests, and isolated base-vs-head bug-contrast proofs.

Passing tests on a branch mean little if the branch weakened its own checks, broke because a tool was missing, or never failed before a fix. Separating `Proved`, `Failed`, and `Not proved` with merge-base trust by default keeps every green result honest.

**In short**
- Starts when a person or check runs `pdd prove` for branch verification, or `pdd prove contrast --test CMD --expect TEXT` for a bug-contrast proof.
- Limits: up to `100` configured checks, `10`-minute default per-step wall-clock timeout (`--timeout` accepts `1` to `120` whole minutes), and tracked files only unless `--include-untracked` is passed.
- When proof stops, the terminal explains the cause. Usage errors exit `2`, failures exit `1`, and incomplete proof exits `3`.

![Inputs, outputs and dependencies of cli/prove](../../.pdd/cards/cli/prove.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_verify_config` | `{ raw, source_path: text }` | `{ configured, test, test_paths, timeout_minutes, trust_files, required_tiers, formal_command, checks: [VerifyPath](../../contracts/lint-and-prove.md#verifypath)[], errors, warnings }` | — | — |
| `load_verify_config` | `{ root: text, git_ref?: text }` | `{ config, load_status }` | — | `git.show`, `fs.read_file` |
| `detect_host_capabilities` | `{ required_needs: text[] }` | `{ available, checked }` | — | `host.probe_capability` |
| `detect_repo_test_command` | `{ root: text, env }` | `text \| null` | — | `fs.read_file`, `host.probe_capability` |
| `summarize_output` | `{ stdout: text, stderr: text, setup_error: text, timed_out: bool }` | `text` | — | — |
| `run_prove` | `{ cwd, observations?, base?, focused?, trust_worktree?, trust_base?, require_clean?, isolated?, timeout_minutes?, verbose?, contrast?, test?, expect?, json? }` | `{ exit_code: int, outcome: text, receipt?: [ProveReceipt](../../contracts/lint-and-prove.md#provereceipt), stdout?: text }` | `invalid_args`, `not_git_repo` | `repo-hygiene-lint.run_offline_lint`, `git.exec`, `fs.read_file`, `process.spawn` |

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
- [Local proof decisions](live-local.prompt.md)
- [Local proof integrity](live-local-integrity.prompt.md)
- [Blind-consumer oracle audit](blind-audit.prompt.md)
- [BlindAuditReport](../../contracts/lint-and-prove.md#blindauditreport)

</details>

## Sam proves a feature branch

Sam edits `src/billing.rs` on her feature branch and runs `pdd prove`. The verifier finds her local merge base against `main` (`a1b2c3d`) offline and reads `pdd.json` from that commit. It runs diff-scoped offline lint and diff hygiene checks first. Next it matches `src/billing.rs` to the `billing-unit` check in that configuration, runs that check, and runs `cargo test`. Every step finishes within the `10`-minute wall-clock limit. It prints `Compared with main (a1b2c3d):` followed by `Proved.` and exits `0`.

## Three honest outcomes

**A hard failure takes precedence over incomplete proof, even when trust rules also block commands.** Give a remedy for each blocker.

| Case | Outcome | Exit |
|---|---|---|
| Bad flags (`--timeout` outside `1..120`, invalid `--expect-match`, incomplete `--test` and `--expect`, `--overlay` with `--exact-base` or `--no-overlay`, or outside a Git repository) | `Failed` | `2` |
| Lint error, diff hygiene error (conflict markers, focus markers, or shadow binaries), invalid verify config, or a failing check or test | `Failed` | `1` |
| Unresolved local base ref, dirty or unknown worktree under `--require-clean`, missing runner (`126`, `127`, or missing-runner output), signal stop (`SIGINT`/`130`, `SIGTERM`/`143`, or exit `129..192`), wall-clock timeout, missing host capability, lock or isolation failure, a required test runner with no command, unreadable config, or untrusted merge-base edits | `Not proved` | `3` |
| Lint, diff hygiene, matched checks and tests pass, and every selected clause meets its required proof level | `Proved` | `0` |

For example: if `pytest` is missing (`exit 127`) during `pdd prove`, the outcome is `Not proved` with `[test-runner-unavailable]` and exit `3`, not `Failed` (`exit 1`).

When selected clauses require live proof, `pdd prove` runs the [local proof stage](live-local.prompt.md) automatically by default alongside normal verification without replacing the existing recipes. Active trusted live declarations are validated before executing proof phases (malformed declarations exit `2`, including under `--mock`). Passing `--mock` skips the local sandboxed proof stage (zero sandbox calls), rejects contradictory local-proof flags (`--sandbox`, `--real`, `--dangerously-skip-permissions`, `--agent-sandbox`, `--check-mutations`, `--unsafe-no-sandbox`) with exit `2`, and leaves required live-proof clauses honestly marked `Not proved` (`exit 3`, or `1` if lint/tests failed). Passing an explicit local-proof option (`--sandbox`, `--real`, `--dangerously-skip-permissions`, `--agent-sandbox`) in a repository with no mapped live-proof clauses activates the local proof stage and exits `3` (`Not proved`). It runs approved `spawn`, `tool`, connected `test-api` (under outside-sandbox proxy key-swap and lowest-of repo/profile/PDD per-run and 24-hour caps), and explicitly approved `--real <need>` (or unexpired skip-mode grants) through the verified OS, native Windows, VM (`--sandbox vm` or untrusted repo), or `--agent-sandbox` boundary, and reports coverage and exact missing-need reasons by clause and part. `--dangerously-skip-permissions` uses server-signed passkey owner approval, queues unapproved items in `pdd approvals` as `Not proved`, and forbids `--unsafe-no-sandbox`. Proof receipts bind offline hashes (`prompt`, `story`, `fixtures`, `engine`, `os`) and `--check-mutations` runs the [weak-Story mutation check](live-local-integrity.prompt.md). Under merge-base trust, read the live declarations at the trusted Git ref. Untrusted changes to live declarations leave affected proof incomplete until the owner explicitly selects `--trust-worktree` and the local approval gate passes. `pdd prove contrast` retains its existing behavior. A failed existing check still wins over incomplete live proof.

## Reading project config and picking runners

### `parse_verify_config`

Reads the `verify` section of `pdd.json` into structured test, path-scope, timeout, trust-file, and check entries, collecting schema errors instead of throwing.

**Every invalid check entry is recorded in `errors` so broken configuration never silently falls back to auto-detected tests.**

The `verify` object accepts `test` (a nonblank command), `test_paths` (globs deciding when `verify.test` must run), `timeout_minutes` (an integer from `1` through `120`), `trust_files` (globs guarding sensitive files under merge-base trust), `required_tiers` (an optional non-empty array of unique proof tier names in `simulated`, `local-live`, `real-host`, or `adversarial`), and `checks` (alias `paths`, up to `100` unique IDs with non-empty `when` globs, nonblank `run`, and optional `needs`, `scope`, and `tier` in `simulated`, `local-live`, `real-host`, or `adversarial`). The `paths` alias is silent. The compatibility key `formal_command` still runs and prints `Move verify.formal_command into verify.checks[]` as a non-blocking hint. Ignore retired `verify.report`, `verify.mutation_command`, `verify.external`, `verify.perf` and `verify.integration_exclude_parts`. For each, add one entry to `warnings` naming the key and warn on stderr without blocking proof. For example, `verify.report` alone gives `1` warning and `0` errors. Other unknown keys and unsupported formal target declarations remain errors.

For example, the command `echo coffee` on the `coffee` check matches a change to `src/coffee.rs` when that path is in `when`. A `timeout_minutes` value of `25` is accepted and a value of `0` records one error. `verify.paths` selects the same check, and `echo formal` remains an accepted `formal_command`.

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
- Other ecosystems: `bundle exec rspec`, `ruby run-test.rb`, `rake test`, `swift test`, `./gradlew test` (or `gradle test` for `build.gradle` or `build.gradle.kts` without a wrapper), `mvn test`, and `ctest`.

For example: a Python project with `.venv/bin/pytest` and a `src/` folder returns `PYTHONPATH=src .venv/bin/pytest`.

### `summarize_output`

Picks the clearest test summary or failure line from command output while skipping warning lines and blank separators, and redacts any secret values.

**Process exit status stays the sole truth for pass or fail, while warning noise never hides the real test summary.**

It skips warning lines (`Warning:`, `WARN`, `WARNING`, `DeprecationWarning:`, `UserWarning:`, `RuntimeWarning:`, `FutureWarning:`, `Pytest*Warning:`) and prefers a canonical test-runner summary line over trailing warnings.

For example: when a passing suite prints `=== 12 passed in 0.42s ===` followed by `PytestWarning: (rm_rf) error removing /tmp/x`, it reports `=== 12 passed in 0.42s ===`.

## Running branch verification and bug contrast

### `run_prove`

Runs either the diff-scoped verification pipeline or isolated base-vs-head bug-contrast mode and returns `{ exit_code, outcome, receipt }` in schema `pdd.prove.v2`.

The interpreter can replay host observations for `run_prove` without touching Git or spawning processes. These are facts from the ports, never CLI options. Use `touchedFiles` (including `deletedFiles`), `baseVerify` and `worktreeVerify` (unchanged if omitted), `nativeOnlyOwners` and `baseNativeOnlyOwners` (maps of touched file path to owning `kind: native-only` prompt paths), `lockWaitMs`, `runbookExists`, and process results `commandExit`, `checkExits`, `timedOut`, `baseExit`, `baseOutput` and `headExit`. Assume clean lint and diff unless errors are supplied. Apply the same selection, trust and outcome rules to these facts.

**Every branch proof trusts the merge base unless the caller explicitly chooses `--trust-worktree`.**

- `--trust-worktree` accepts changes to `verify` and prints `Note: using working-tree pdd.json (verify differs from base)` on stderr when its `verify` section differs from the merge base. The receipt records `trustMode: "worktree"`.
- By default or with `--trust-base`, the verifier reads `verify` and lint overrides strictly from the merge base. It withholds commands on changes to `verify` (`[trust-base-verify-config]`), lint overrides (`[lint-config-untrusted]`), or protected files (`[trust-base-files]`), and rejects a custom `--focused CMD` (`[trust-base-focused-command]`). The receipt records `trustMode: "base"`. A trusted command still tests the branch's code. Protect its runner manifests and scripts with `trust_files`. Auto-detection under base trust selects a command from the merge-base snapshot and withholds it if a runner input, such as `package.json` or any nested `conftest.py`, changed. Check untracked runner inputs even without `--include-untracked`. Include `.npmrc`, `.cargo/config.toml`, `.mvn/maven.config`, `jest.config.*`, `vitest.config.*`, `pytest.ini`, `sitecustomize.py`, `usercustomize.py`, `tox.ini` and `build.gradle*`.
- Worktree scope compares tracked files against the local merge base. `--include-untracked` also includes non-ignored untracked files. `proofScope` is `commit`, `working-tree`, or `unknown`. `--require-clean` stops before executing commands with `[dirty-worktree]` and exit `3` on dirty or unknown state. Other green runs warn on stderr when the worktree is dirty.
- An advisory lock at the current worktree's Git metadata path `pdd-prove.lock` serializes in-place verification. When held, print one waiting message with the holder PID and command and return `Not proved` if the lock is still held after `10` seconds. Record actual contention time in `lockWaitMs`, including on timeout. The operating system releases the lock when its holder exits.
- `--isolated` runs all proof commands in a disposable detached worktree. It includes tracked edits and deletions, plus non-ignored untracked files with `--include-untracked`. Report `isolated: true` even for lint alone. Keep build outputs outside the caller’s checkout. Relocate environment paths even through macOS aliases or Windows canonical prefixes. Skip dirty submodule directories when copying file edits. Avoid recursive copies of `node_modules`. As in contrast, links to compatible installed dependencies share their contents with the caller. Keep generated outputs in the detached checkout and treat linked dependencies as read-only. Keep pnpm links intact and skip optional links when unsupported.
- For both disposable modes, check manifests and lockfiles before reusing local dependencies. Resolve eligible Python environments before choosing a fallback, including for base-trusted discovery. Run tests against each intended checkout. Never select tracked launchers or user-provided environment symlinks. Remove temporary directories, links and Git worktree registrations on success, failure, `SIGINT` and `SIGTERM`.
- Run diff-scoped offline lint and diff hygiene first, including `[diff-shadow-bin]`. Run matched checks and then `verify.test` or the detected command when selected. `verify.test_paths` selects full tests by changed path. Bare `--focused` skips full tests and runs matched checks. When full tests do not run and any file outside Prompt Space changed or was deleted, every such file must match at least one passing `verify.checks` entry; otherwise return `Not proved` (exit `3`) naming the uncovered paths unless a hard failure applies. Lint, skipped checks, and `verify.formal_command` alone do not cover unmatched files. This includes unmatched `verify.test_paths` for `app.py`, uncovered code alongside a matching check, and deleting `test_app.py` under `--focused`. `--focused CMD` runs the requested command directly. Receipts report what actually ran, including each command, duration, and exit code.
- When only prompt, card, Story, contract, documentation, or paired scenario JSON files changed and no repository command was selected by the config or flags, run diff-scoped lint and report `Lint clean · no code files changed` as the receipt `summary` with `Proved` and exit `0` when the gates pass. Include `.pdd/records/*.json` and `.pdd/.gitignore`. Exclude `.mdx` because it can run code. Use the known file types and discovered scenarios for this shortcut. Shell commands and repository directory names do not imply coverage.
- Proof tier aggregation and visibility: `proofTiers` always contains `simulated` (label `"simulated"`), `realHost` (label `"real-host run"`), `adversarial` (label `"adversarial run"`), and optional `localLive` (label `"local-live"`, included only when a `local-live` check ran). `verify.test` (and `--focused CMD`) always counts in the `simulated` tier alongside checks classified as `simulated` (or untiered); checks with `tier` or `scope` matching `real-host` (`real-host`, `integration`, `cross-part`, `journey`, `e2e`, `end-to-end`), `local-live`, or `adversarial` (`adversarial`, `break-it`) count in their matching tier. Each tier group has `{ label, status, runs }` where `status` is strictly `"Failed"` if any run in that tier failed, `"Proved"` if at least one run succeeded and none failed or were incomplete, or `"Not proved"` otherwise (including when a tier has zero runs — never `"Not run"`). Human output leads with `Compared with <base> (<7-char sha>):`, shows each matched check with its status, declared tag, and duration, and always prints the `Proof tiers: simulated=<status>, [local-live=<status>, ]real-host run=<status>, adversarial run=<status>` summary line both with and without `--verbose`, matching `proofTiers` in `--json` (when `.pdd/cache/blind-audit.json` passes `blind-audit.verify_blind_audit_receipt` for the current `HEAD` and freshly recomputed blind surface manifest SHA-256, `pdd prove` records `blindAudit` with `manifestSha256` and surfaces `adversarial (blind-consumer)=Proved` in `proofTiers` and the summary line; dry-run or stale receipts never satisfy the tier; printed to `stdout` on `Proved` and `Not proved`, and to `stderr` on `Failed`; `run_prove` returns the human summary in `stdout` when `json` is omitted or `false`). Report ongoing commands on stderr with periodic elapsed time. `--json` reserves stdout for one `pdd.prove.v2` receipt.
- Enforcing proof tiers on `kind: native-only` boundaries and `verify.required_tiers`: whenever any non-Prompt-Space file changed or was deleted (`!prompt_only`) and is owned by a `kind: native-only` prompt (via top-of-file `Prompt:` header, `Own` claim, or YAML frontmatter `owns:` — checking both working tree and merge-base under default `--trust-base` so branch edits cannot strip `kind: native-only` or headers to bypass enforcement), record `nativeOnlyBoundaries` (`{ path, prompts, covered }[]`) in the receipt and require at least one passing `verify.checks[]` entry classified as `real-host` (explicit `tier: "real-host"` or a real-host `scope` such as `integration`, `cross-part`, `journey`, or `e2e`) covering each touched boundary file — evaluating classification and `owns:` within each snapshot separately before merging so non-native-only entries never leak across snapshots. `verify.test`, `simulated`, and `local-live` checks alone never satisfy this `real-host` floor. When any touched `native-only` boundary lacks a passing `real-host` check (and no matching `real-host` check failed with exit `1`), return `Not proved` (`exit 3`) with `[native-only-real-host-required]` in `notProvedReasons` naming the uncovered paths and owning prompts. Prompt-only diffs (`Lint clean · no code files changed`, zero non-Prompt-Space changes) remain unaffected. When `verify.required_tiers` is configured and non-Prompt-Space files changed, every listed tier must reach `Proved` in `proofTiers`; otherwise (unless a hard failure already applies) return `Not proved` (`exit 3`) with `[required-tier-not-proved]` naming each unproved tier.
- If `.pdd/live-test.md` exists, print `Live-test runbook: .pdd/live-test.md` on stderr and set `liveTestRunbook` in the receipt to `.pdd/live-test.md`. The verifier does not execute the runbook.
- Timeouts, signals, and teardown: every shell command runs in an isolated process group with scrubbed credentials and a per-step wall-clock timeout selected in order from `--timeout`, `verify.timeout_minutes` in branch verification, and `10` minutes. Explicit and configured values accept `1` to `120` whole minutes. On timeout, it sends `SIGTERM` to the process group, waits `2` seconds for pipes to close, then sends `SIGKILL` (or terminates the Windows Job Object) so descendants in the process group or Job Object cannot survive the timeout, and returns `Not proved` (`exit 3`) with the recent output tail. External signals (`SIGINT`/`130`, `SIGTERM`/`143`, or exit `129..192`) report `[test-interrupted]` or `[check-interrupted]`, and missing runners (`126`, `127`, or missing-runner output) report `[test-runner-unavailable]` or `[check-runner-unavailable]`.
- Bug-contrast mode (`pdd prove contrast --test CMD --expect TEXT`): checks out disposable detached base and head worktrees, mirrors tracked working-tree changes into head and changed tests plus optional `--overlay GLOB` files into base (unless `--exact-base` or `--no-overlay` is passed), safely symlinks unchanged local dependency folders (`node_modules`, `.venv`, `venv`) when `--setup` and `--exact-base` are omitted, runs `--test` on both worktrees, and always cleans up both worktrees. Matches base failure against `--expect` using `--expect-match` (`substring` default, `regex`, or `exit-nonzero`), returning `Proved` (`exit 0`) only when the base test fails with the expected match and head passes. A setup error, missing runner, interruption, or timeout cannot satisfy any matcher.

The legacy `pdd prove --test CMD --expect TEXT` form is accepted for one release. Both contrast forms reject verify-only flags (`--focused`, `--trust-base`, `--trust-worktree`, `--isolated`, and `--verbose`) with exit `2`.

For example: running `pdd prove --timeout 180` says no with `invalid_args` and exit `2` before inspecting any files.

It says no when:

- `--timeout` is outside `1..120`, `--expect-match` is invalid, `--test` and `--expect` are incomplete, `--overlay` is paired with `--exact-base` or `--no-overlay`, both trust flags are supplied, or verify-only flags are passed in contrast mode → `invalid_args`
- the working directory is not inside a Git repository → `not_git_repo`
