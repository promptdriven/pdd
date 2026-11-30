# Unified stateless proof and feature map verification

Provides a stateless, repository-agnostic and language-agnostic proof engine (`runProve`) backed by the universal `pdd.json` `"verify"` feature map. Supports zero-flag merge-base verification and isolated base-vs-head bug-contrast proofs while strictly separating assertion failures from missing runners, untrusted edits, or stuck commands.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): `lintRepoProject`, `runDiffSpotlight`, `detectShadowBinaries`, `formatShadowBinaryError`, `resolveDefaultBaseRef`, `compileGlobMatcher`, and safe file read helpers.
- [Formal verification](formal-verify.prompt.md): `runFormalVerification` for isolated code-bound formal proof execution and classification.
- [File owner lookup](file-owner.prompt.md): `isTestOwnedPath`.

## Domain decisions

### Outcomes and exit codes

| Condition | Outcome | Exit |
|---|---|---|
| Invalid CLI arguments (`--timeout` out of `1..120`, missing `--test`/`--expect`) | `Failed` | `2` |
| Lint error, diff error, shadow binary, or failing test/verify/formal assertion | `Failed` | `1` |
| Missing runner (`126`/`127`, `ENOENT`, `hardSetupFailure`), stuck/timed-out command, missing capability, unmapped surface, or untrusted config/script edit | `Not proved` | `3` |
| All checks, matched verify paths, formal verification, and tests green | `Proved` | `0` |

- Missing recipes, absent capabilities, missing runners, hard environment setup failures, and stuck or timed-out commands always yield `Not proved` with explicit reasons and fix guidance—never `Proved` or `Failed`.

### Feature map and surface filtering

- `pdd.json` `"verify"` declares optional `test`, `report`, `formal_command` (any solver such as `crosshair check`, `cargo kani`, `dafny`), `mutation_command`, and `paths[]` entries `{id, name?, scope?, tier?, when, run, needs?}` (max `100`, unique IDs; optional `tier`: `"simulated"`, `"real-host"`, `"adversarial"`).
- Compile `when` globs via strictly linear DP `compileGlobMatcher`.
- Accept open capability strings in `needs` (`tty`, `browser`, `docker`, `ios-simulator`, `account:<name>`, or custom strings) matched lazily against detected or injected host capabilities with zero hardcoded capability schemas or repo names.
- **Non-surface exclusions (`isProductionSurfaceFile`):** Excluded from `unmappedSurfaces` (explicit `verify.paths` globs still match when configured):
  - Docs/prompts/Stories/contracts/Markdown: `docs/**`, `prompts/**`, `*.prompt.md`, `user_stories/**`, `pdd/stories/**`, `contracts/**`, `*.md`, `*.mdx`, root docs (`README`, `CHANGELOG`, `LICENSE`, `AGENTS`, `CLAUDE`).
  - Configs/tests/env/ownership: `pdd.json`, `pdd-workspace.json`, `pdd-bindings.json`, `isTestOwnedPath`, `node_modules/`, `.venv/`, `venv/`, `.DS_Store`, `.gitignore`, case-insensitive `CODEOWNERS` (`.github/CODEOWNERS`, `docs/CODEOWNERS`, `CODEOWNERS`).
- CI/workflows (`.github/workflows/**`, `.github/actions/**`) and runtime manifests remain production surfaces.

### Runner discovery, missing runners, and summaries

Explicit merge-base `pdd.json` `verify.test` always wins. When auto-detecting (`detectRepoTestCommand`), prefer repo-local environments before bare global commands:

| Ecosystem | Markers | Command preference |
|---|---|---|
| Node | `package.json` | With `scripts.test`: `pnpm-lock.yaml` -> `pnpm test`, `yarn.lock` -> `yarn test`, `bun.lock`/`bun.lockb` -> `bun run test`, else `npm test`; without real `scripts.test`: `npx vitest run` (`vitest` declared) or `bun test` (Bun lockfile) |
| Python | `pyproject.toml`, `pytest.ini`, `setup.cfg`, `conftest.py` | Untracked non-symlink `.venv/bin/pytest`, `venv/bin/pytest`, `uv run pytest` (`uv.lock`/`[tool.uv]` + `uv`), `poetry run pytest` (`poetry.lock`/`[tool.poetry]` + `poetry`), `python3 -m pytest` (`pytest` absent on `PATH` and importable), else `pytest`; prepend `PYTHONPATH=src ` when `src/` exists |
| Polyglot | Build/test files | `go test ./...` (`go.mod`), `cargo test` (`Cargo.toml`), `[PYTHONPATH=src ]python3 -m unittest discover -s <tests or test>` (`setup.py`/`requirements.txt` + `tests/`/`test/`), `bundle exec rspec` (`Gemfile` + `.rspec`/`spec/`/`rspec`), `ruby run-test.rb` (`run-test.rb`), `rake test` (`Rakefile` + `test/`/`spec/`), `swift test` (`Package.swift`), `./gradlew test` (`gradlew`), `mvn test` (`pom.xml`), `ctest` (`CTestTestfile.cmake`/`CMakeLists.txt`) |

- **Missing runners:** On `verify.test`, auto-detected tests, or `verify.paths`, exit `126`/`127`, `ENOENT`, spawn error, non-timeout signal or exit `129..192`, `hardSetupFailure`, or missing-runner stderr (`No module named pytest`, `command not found`) yields `Not proved` with fix guidance and marks the tier `Not proved`, never `Failed`.
- **`summarizeTestOutput`:** Ignore warning lines (`PytestWarning:`, `DeprecationWarning:`, `UserWarning:`, `WARN`, `WARNING:`) and prefer canonical summary lines (`=== N passed ===`, `# tests N`, `test result:`, `ok`/`FAIL`, `Tests run:`, etc.); process exit status remains the sole pass/fail truth.

### Multi-part integration, base trust, and tamper defenses

- **Multi-part detection (`#3575`):** Applies when `product/plan.md` defines `>=2` distinct parts (from `## Runs`/`## Parts`/`## Prompts`/`## Boundaries` via canonical or `Service`/`App`/`Component`/`Module`/`Consumer`/`Provider` columns, plus optional `product/map.md` `## Parts`). Single-part and non-product repos are unaffected.
- **Missing cross-part recipe:** Require a merge-base `verify.paths` recipe covering integration (`scope: "integration"`/`"journey"`/`"cross-part"`, integration/journey/cross-part/e2e in `id`/`name`, `when` matching `product/plan.md`/`product/**`, or `when` spanning `>=2` parts).
- Otherwise emit `Not proved` with `pdd.json:1 [multi-part-integration-missing]` as a 4-part agent-teaching diagnostic (`invariant`, `Fix:`, `Rerun: \`pdd prove\``).
- **Unparseable plan or boundaries:** If non-empty `product/plan.md` sits alongside `product/map.md` or `contracts/*.md` with `>=2` subdirs under `prompts/`, `src/`, or `services/` yet `<2` parts parse, fail closed with `product/plan.md:1 [multi-part-plan-unparseable]`.
- Unwired or unparseable product boundaries (`[product-boundary-unwired]`, `[product-boundaries-unparseable]`) also produce `Not proved`.
- **Base-trusted config:** Zero-flag `runProve` loads `verify` (including `verify.formal_command` and optional `verify.mutation_command` fingerprinted for tamper detection) strictly from `git show <baseSha>:pdd.json`.
- Enforce merge-base lint severities/disables and base-trusted `lint.commands`/`lint.mutation_command`, ignoring untrusted working-tree `pdd.json` or `rules/lint/*.json` edits.
- **Script tamper & shadow binaries:** Check `package.json` `scripts.test` and any npm/pnpm/yarn/bun or repo-relative script referenced by merge-base `verify.test`, `verify.formal_command`, `verify.mutation_command`, or `verify.paths` against `baseSha`.
- Uncommitted or branch-only edits to `verify`, lint overrides/commands, or referenced scripts yield `Not proved`; when referenced scripts or shadow binaries were tampered with, refuse to run repository test/verify/formal commands.
- Any tracked, untracked, or on-disk shadow binary under `node_modules/.bin/`, `.venv/bin/`, or `venv/bin/` fails closed (`[diff-shadow-bin]`, `Failed`) before executing repository test commands.

### Proof tiers, streaming execution, and stuck watcher

Every verify-mode run reports 3 honest proof-tier labels (`#3633`) strictly from executed commands (`classifyVerifyPathTier`, `summarizeProofTiers`, `formatProofTiersLine`) in JSON (`receipt.proofTiers`) and text (`Proof tiers: simulated=<...>, real-host run=<...>, adversarial run=<...>`) without altering exit codes or regex-scanning test source:

| Tier label | Executed sources |
|---|---|
| `simulated` | `verify.test` (or auto-detected unit tests) plus `tier: "simulated"` (`scope: "simulated"` / `"unit"`) verify paths |
| `real-host run` | Executed default verify paths or explicit `tier: "real-host"` verify paths |
| `adversarial run` | Executed `tier: "adversarial"` (`scope: "adversarial"` / `"break-it"`) verify paths |

- Any tier that did not run, timed out, aborted as stuck, or hit a missing-runner/hard setup failure reports `Not proved`.
- **Streaming & timeout:** Execute via async streaming `spawn` (honoring `ports.spawnSync` in sync tests) in detached POSIX process groups, killing the full group (`SIGTERM` then `SIGKILL`) on cleanup. `--timeout MIN` (`1..120` whole minutes) sets a hard per-step limit reporting `Not proved` with a `--timeout MIN` hint.
- **Idle & loop stuck watcher:** Without `--timeout`, commands emitting new output lines run with zero LLM calls. On idle silence (default 5 min, configurable) or repeated identical normalized lines, invoke a read-only LLM stuck-check on the last ~50 redacted lines.
- Stuck-check is injectable via `ports.checkStuck`, defaults to an installed read-only agent CLI, and is disabled offline or when `PDD_PROVE_LLM_WATCH=0`. Continue on slow progress; else kill cleanly and report `Not proved` with aborted phase, `completedPhases`, and frozen log tail (same on offline idle cutoff).

### Zero-flag verification mode

```mermaid
flowchart TD
  S["Git status and offline merge base"] --> F["Lint, diff spotlight, tamper checks"]
  F --> P["Matched verify paths and formal verify"]
  P --> K{"Focused skip allowed?"}
  K -- "Yes" --> E["Emit receipt and exit"]
  K -- "No" --> T["Run repo test suite"]
  T --> E
```

- Inspect `git status --porcelain` before tests/recipes (`dirty`, `dirtyFiles`, `proofScope`: `"commit"`, `"working-tree"`, or `"unknown"`), failing closed as `Not proved` if `git status` fails; support per-step env isolation via `ports.envForStep({ phase, recipeId, command, baseEnv })`.
- Resolve local merge base offline (else `Not proved`), then run fast deterministic checks first: `lintRepoProject` (base-trusted), `runDiffSpotlight`, base-trust/tamper/shadow-bin/cleanliness checks, matched base-trusted `verify.paths[]` whose `needs` are satisfied, and `runFormalVerification`.
- Run repo-wide `verify.test` (or auto-detected runner) last. When `focused: true` (`--focused`) and `unmappedSurfaces` is empty with either matched `verify.paths[]` or zero changed production surfaces, skip repo-wide `verify.test` while still running lint, diff spotlight, shadow/tamper checks, matched `verify.paths[]`, and formal verification.
- Formal verification prints `Formal: proved_solver_code (...)`, `Formal: bounded (...)`, `Formal: proved_spec_model (not code-bound)`, `Formal: not-applicable`, or `Formal: missing (advisory: ...)`: `Not proved` on disconnected `proved_spec_model` or missing/timed-out runners; `Failed` on failing formal tests or refused code-bound claims.
- Flag `Not proved` on touched Stories with unbound criteria (`[story-unbound-criteria]`). Record `completedPhases` and emit a `pdd.prove.v1` JSON receipt (`--json`, with `formal`, `proofTiers`, `completedPhases`) or human summary.

### Bug-contrast mode (`--test CMD --expect TEXT`)

```mermaid
flowchart TD
  B["Offline base ref"] --> W["Disposable base and head worktrees"]
  W --> R["Run setup and test with scrubbed env"]
  R --> E{"Setup error?"}
  E -- "Yes" --> N["Not proved setup error"]
  E -- "No" --> X{"Base fails with expect and head green?"}
  X -- "Yes" --> P["Proved"]
  X -- "No" --> F["Failed or Not proved"]
  N --> C["Remove worktrees"]
  P --> C
  F --> C
```

- **Test overlay & offline base:** Overlay colocated tests (`src/**/*.test.*`, `*.spec.*`, `*_test.go`, `test_*.py`, `*_test.py`, `*_test.rs`, `test/**`, `tests/**`, `__tests__/**`, `fixtures/**`) plus `--overlay GLOB`, mirroring deleted test files into base so deleting a failing test never fakes a pass. Resolve `--base REF` offline.
- **Disposable worktrees:** Mirror modified, deleted, and untracked files into `git worktree add --detach` base/head worktrees, validating every segment against symlink escapes and writing with `O_NOFOLLOW` so the caller checkout stays untouched; always remove both worktrees on exit.
- **Dependency dir symlinks:** Without `--setup` and when the diff touches no dependency manifests (`package.json`, lockfiles, `pyproject.toml`, `requirements*.txt`, `setup.py`, `setup.cfg`, `Pipfile*`), safely symlink non-symlink root `node_modules`, `.venv`, `venv` into worktrees (skip existing) and unlink before removal.
- **Credential scrubbing:** Scrub `GH_*`, `GITHUB_*`, `CLAUDE*`, `ANTHROPIC_*`, `OPENAI_*`, `CODEX_*`, `HERDR_*`, `PDD_*`, `AWS_*`, `*_TOKEN`, `*_SECRET`, `*_API_KEY`, `*_PASSWORD` before `--setup` and `--test`.
- **Setup-error detection:** Scan stderr before stdout (normalizing leading `# `, `E ` once) for `ERR_MODULE_NOT_FOUND`, `Cannot find module`, `ModuleNotFoundError`, `ImportError`, `SyntaxError`, `ENOENT`, `command not found`, exit `126`/`127`, `[build failed]`, `ERROR collecting`, `error[E...]`, and non-timeout signals.
- Classify any detected setup/environment error on base or head as `Not proved` (`setup-error`), never as a causal proof.
- **Narrow error-class clearing:** Clear `SyntaxError`, `ImportError`, or `FileNotFoundError` ONLY with zero independent hard failure (never exit `126`/`127`, signals, `129..192`, or spawn error), `--expect` naming that class with detail (never bare class name), and matching on that exact normalized diagnostic line (never a separate banner).
- Only a non-setup base failure matching `--expect` paired with a green head run yields `Proved`; timeouts and stuck runs resolve to `Not proved` with frozen tail diagnostics and a `--timeout MIN` hint when applicable.

## Operations

Owned modules: `src/core/prove.mjs` and `src/core/verify-paths.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `parseVerifyConfig` | `raw`, `{ sourcePath }` | `{ configured, source, test, report, formalCommand, mutationCommand, paths, errors }` | `compileGlobMatcher` | None |
| `loadVerifyConfig` | `rootOrObject`, `{ gitRef }` | `{ configured, source, test, report, formalCommand, mutationCommand, paths, errors, loadStatus }` | `parseVerifyConfig` | None |
| `isProductionSurfaceFile` | `filePath` | Boolean | `isTestOwnedPath` | None |
| `matchVerifyPaths` | `verifyConfig`, `touchedFiles` | `{ matched, changedSurfaces, unmappedSurfaces }` | `isProductionSurfaceFile` | None |
| `detectHostCapabilities` | `requiredNeeds`, `{ env, capabilities, probe, isTTY }` | `{ available, checked }` | None | None |
| `matchCapabilities` | `needs`, `capabilityState` | `{ satisfied, missing }` | None | None |
| `detectRepoTestCommand` | `root`, `{ env, probe }` | Shell command string or `null` | None | None |
| `summarizeTestOutput` | `stdout`, `stderr`, `setupError`, `timedOut`, `stuckReason` | Concise summary string | None | None |
| `runProve` | `{ cwd, base, focused, test, expect, overlay, setup, timeoutMinutes, idleTimeoutMs, repeatLoopThreshold, json, capabilities, env }`, `ports` (async) | `{ exitCode, outcome, receipt }` | `lintRepoProject`, `runDiffSpotlight`, `detectShadowBinaries`, `formatShadowBinaryError`, `resolveDefaultBaseRef`, `runFormalVerification`, `loadVerifyConfig`, `matchVerifyPaths`, `detectHostCapabilities`, `matchCapabilities`, `detectRepoTestCommand`, `summarizeTestOutput` | None |

- `loadVerifyConfig` loads `pdd.json` safely from disk (no symlinks) or `git show <gitRef>:pdd.json`; `loadStatus` is `'ok'`, `'absent'` (verified dir, commit, or object lacks `pdd.json`/`verify`), `'invalid'` (bad JSON or schema errors), or `'unreadable'` (unreadable path or unavailable commit).
- `runProve` writes human text or JSON receipt to `stdout`/`stderr`.
