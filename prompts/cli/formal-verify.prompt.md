# Language-agnostic code-bound formal verification

Provides a shared deterministic polyglot test runner registry alongside formal proof discovery, static production-code binding analysis, per-file isolated execution, and mutation-control verification. Consumed by `pdd prove` and test suite recording so formal claims stay bound to production code without busywork on non-formal changes.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): `canonicalRepoPath`, `readSafeUtf8`, `scrubChildEnv`, `formatTeachingDetail`.
- [File owner lookup](file-owner.prompt.md): `isTestOwnedPath`.

## Domain decisions

- **Layer-1 Core boundary:** Import only Layer-1 `src/core/*`, `file-owner.mjs`, and Layer-0 `src/shared/*`; zero `autopilot/` imports.

```mermaid
flowchart TD
  Diff["Inspect touched files, prompts, Stories"] --> Scope{"Formal files or command?"}
  Scope -->|No, no invariants| NA["Report not-applicable"]
  Scope -->|No, invariants only| Adv["Report missing advisory"]
  Scope -->|No, proved claim| Fail["Fail closed"]
  Scope -->|Yes| Bind["Analyze static code bindings"]
  Bind --> Exec["Run each file in isolated subprocess"]
  Exec -->|Fail or skip| Fail
  Exec -->|Pass| Prod{"Imports production code?"}
  Prod -->|No| Spec["Classify proved spec model"]
  Prod -->|Yes| Solv{"Solver and mutation control?"}
  Solv -->|Yes| Proved["Classify proved solver code"]
  Solv -->|No| Bnd["Classify bounded"]
```

### Formal file discovery and invariant triggers

- Discover formal files matching `FORMAL_TEST_FILE_RE`: `*.formal.test.*`, `test_formal_*.py`, `*_formal_test.py`, `formal/test_*.py`, `*_formal_test.go`, `tests/*formal*.rs` (canonical repo-relative regular files; symlinks refused).
- Identify touched production modules (`PRODUCTION_CODE_FILE_RE`, excluding tests, fixtures, docs, prompts, Stories, specs, standalone models via `NON_PRODUCTION_PROOF_PATH_RE` and `isTestOwnedPath`), touched formal files, and repo formal files importing/referencing touched production modules (`linkedFormalFiles`).
- Scan touched `.prompt.md` and Story `.md` files for invariant rules (`## Rules to check` in Stories; `## Domain decisions` matching `INVARIANT_DOMAIN_KEYWORD_RE` in prompts), yielding `invariantRules` and `invariantSources`.

| Condition | Result |
|---|---|
| Zero formal files, zero touched `invariantRules`, no merge-base `verify.formal_command` | `applicable: false`, `state: "not-applicable"`, `tier: "not-applicable"`, `summary: "Formal: not-applicable"` |
| Touched `invariantRules`, zero formal files, no `verify.formal_command`, no `proved`/`proved_solver_code` claim | Non-blocking advisory: `state: "missing"`, `tier: "missing"`, `ok: true`, `summary: "Formal: missing (advisory: ...)"` |
| Positive `proved` or `proved_solver_code` claim with zero formal files | Fail closed (`ok: false`) |

### Static code-binding analysis

- Use single-pass comment-stripping, string-isolating lexers (JS/TS quotes/templates; Python `#`, docstrings, backslash strings; Go raw backticks; Rust raw strings and `'a` lifetimes vs chars) so comments, string literals, TS `import type`/`export type`, and solver strings never spoof binding or solver evidence.
- Never count tests, fixtures, `specs/`, `models/`, docs, prompts, or solver libraries (`z3`, `pytest`, `fast-check`, `hypothesis`, `proptest`, `rapid`) as production modules.
- Detect markers strictly from code and real import specifiers: code-bound solvers (`crosshair`, `hypothesis-crosshair`, `#[kani::proof]`, `kani::any`, `verify.formal_command`), PBT (`fast-check`, `hypothesis`, `proptest`, `rapid`, seeded PRNG loops), standalone Z3 (`import z3` / `from z3 import`).
- **Hard binding rule:** Zero imported/referenced production modules strictly yields `tier: "proved_spec_model"` (`codeBound: false`, `satisfiesCodeVerification: false`), never `proved_solver_code` or `bounded`.

| Language | Production import and reference resolution |
|---|---|
| JS / TS | `import`, `require`, `export ... from` up to `2` hops via repo test helpers (excluding `import type`/`export type`) |
| Python | `import`, `from ... import`, relative imports, `importlib.import_module` against root, `src/`, `lib/` |
| Go | Cross-package imports via `go.mod` module path; same-package tests referencing non-trivial sibling production `.go` symbols |
| Rust | `use <crate>::...`, `use crate::...`, `mod ...` resolved via `Cargo.toml` package name |

### Per-file subprocess isolation and polyglot runners

- Run each formal file in its own isolated subprocess with `scrubChildEnv(env)` and bounded timeout/buffer so Python Z3 never shares global `main_ctx()` or deadlocks across files.
- Parse TAP v13, JUnit XML, `go test -json`, Cargo, or verbose fallback. Fail closed on non-zero exit, failed assertions, zero executed tests, skipped/todo tests, timeouts, or missing binaries.
- `resolvePytestBinary(root)` selects repo-local non-symlink, non-git-tracked `.venv/bin/pytest` or `venv/bin/pytest` (refusing git-tracked venv binaries), else `"pytest"`.

| Runner | Invocation (always `--` separators, `--no-install` for `npx`) |
|---|---|
| JS `node:test` | `node --test-reporter=tap -- <file>` |
| Vitest | `npx --no-install vitest run --reporter=junit --outputFile=<tmp> -- <file>` |
| Python | `<pytestBinary> -v --junitxml=<tmp> -- <file>` (`PYTHONPATH=src` if `src/` exists, `PYTHONDONTWRITEBYTECODE=1`) |
| Go / Rust | `go test -json`; `cargo test` |
| `verify.formal_command` | Optional merge-base trusted command with `PDD_FORMAL_FILE` per file (CrossHair, Kani, Dafny, C++/Java/Ruby/Swift) |

### Tier classification and mutation control

| Tier | Requirements | Code verification |
|---|---|---|
| `proved_solver_code` | All formal files pass (`> 0` executed, `0` skipped); imports cover `targetModules`; code-bound solver or verified `verify.formal_command`; verified failing production-code mutation control (`failedOnMutation: true`, rejecting syntax/import/compile crashes, never substituting scenario `test_vectors`) | `satisfiesCodeVerification: true` |
| `bounded` | Passing formal/PBT tests import real production modules (Tier 1 PBT / bounded grid) without solver + mutation control | `satisfiesCodeVerification: true` |
| `proved_spec_model` | Passing formal files import zero production modules | `satisfiesCodeVerification: false`; refuses `proved_solver_code` or `proved` claims |

- `verifyFormalMutationControl` runs the formal suite in a disposable temp copy with an injected production mutation and verifies at least one assertion fails cleanly (rejecting syntax/import/build crashes).
- Temp-copy hygiene: never mutate caller checkout; reject symlinks/non-regular files; skip `__pycache__`, `.pytest_cache`, `*.pyc` (preventing stale bytecode on same-second same-length mutations); resolve `.venv/bin/pytest` from uncopied real root without symlinking `.venv`.

## Operations

Modules: `src/core/formal-verify.mjs` and `src/core/polyglot-runners.mjs` (consumed by `src/core/prove.mjs`, `src/test-suite-recorder.mjs`).

- Constants (`formal-verify.mjs`): `FORMAL_TEST_FILE_RE`, `PRODUCTION_CODE_FILE_RE`, `NON_PRODUCTION_PROOF_PATH_RE`.
- Polyglot runner registry (`polyglot-runners.mjs`): `detectTestRunner`, `resolvePytestBinary(root)`, `buildRunnerInvocation`, `parseJunitXml`, `parseTapReport`, `parseGoJsonReport`, `parseCargoReport`, `parseTestSummaryOutput`, `extractTestCases`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `resolvePytestBinary` | `root` | Pytest path or `"pytest"` | None | None |
| `discoverFormalScope` | `{ root, touchedFiles, allFiles, formalCommand }` | `{ applicable, touchedFormalFiles, linkedFormalFiles, formalFiles, touchedProdFiles, invariantRules, invariantSources, allRepoFiles }` | `canonicalRepoPath`, `readSafeUtf8`, `isTestOwnedPath`, `inspectFormalFileBinding` | None |
| `inspectFormalFileBinding` | `{ root, filePath, targetModules, allRepoFiles }` | `{ file, language, importedProductionModules, coversTargets, codeBound, hasSolverImport, hasCodeBoundSolver, hasPropertyTesting, isStandaloneZ3, tier, satisfiesCodeVerification, reason }` | `canonicalRepoPath`, `readSafeUtf8`, `isTestOwnedPath` | None |
| `runFormalVerification` | `{ root, touchedFiles, allFiles, baseVerify, claimedTier, mutationControl, targetModules, timeoutMs, env }`, `ports` | `{ applicable, ok, state, tier, satisfiesCodeVerification, files, formalProofs, targetModules, invariantRules, mutationControl, errors, notProvedReasons, advisory, summary }` | `discoverFormalScope`, `inspectFormalFileBinding`, `verifyFormalMutationControl`, `detectTestRunner`, `buildRunnerInvocation`, `scrubChildEnv`, `formatTeachingDetail` | None |
| `verifyFormalMutationControl` | `{ root, targetFile, mutatedContent, formalFiles, baseVerify, timeoutMs, env }`, `ports` | `{ executed, failedOnMutation, syntaxOnlyCrash, mutatedProductionCode, exitCode, summary }` | `canonicalRepoPath`, `resolvePytestBinary`, `detectTestRunner`, `buildRunnerInvocation`, `scrubChildEnv` | None |
