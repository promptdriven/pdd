# Code-bound formal verification and polyglot runner parsers

Own `crates/pdd-core/src/core/prove/formal.rs` and `crates/pdd-core/src/core/prove/polyglot.rs`. Provide deterministic formal test discovery, static comment/string-aware code-binding analysis across JS/TS, Python, Go, and Rust, polyglot test-runner invocation planning, and TAP/JUnit/Go/Cargo/pytest/Vitest output parsing for `pdd-core prove`. Pure module: zero network or AI calls.

## Domain decisions

- **Formal test discovery & scope (`discover_formal_scope`):**
  - Match formal test files strictly on canonical repo-relative regular files (no symlinks): `*.formal.test.*`, `test_formal_*.py`, `*_formal_test.py`, `formal/test_*.py`, `*_formal_test.go`, and `tests/*formal*.rs`.
  - Identify touched production files (`is_production_surface_file`), touched formal files, existing repo formal files that statically import any touched production module (`linked_formal_files`), and touched explicit invariant rules (`## Rules to check` in Stories/prompts or `## Domain decisions` in prompts).
  - When zero formal files apply, zero invariant rules changed, and merge-base `verify.formal_command` is absent, return `applicable: false`, `state: "not-applicable"`, `tier: "not-applicable"`, `summary: "Formal: not-applicable"`.
  - When invariant rules changed with zero formal files and no `verify.formal_command`, return non-blocking advisory `state: "missing"`, `ok: true`, `summary: "Formal: missing (advisory)"`.
- **Comment- and string-aware static code-binding analysis (`inspectFormalFileBinding`):**
  - Strip comments and string literals with single-pass language lexers (JS/TS quotes & templates, Python `#` comments & triple-quoted strings, Go raw backtick strings, Rust raw strings & `'a` lifetimes vs char literals) so comments, docstrings, and string literals never spoof imports or solver markers.
  - Extract real production imports across JS/TS (`import`/`export ... from`/`require`/`import()`), Python (`import`/`from ... import`), Go (package imports via `go.mod` / sibling package symbols), and Rust (`use crate::`/`use <crate>::`/`extern crate`/`mod` via `Cargo.toml`). Never count tests, fixtures, `specs/`, `models/`, docs, prompts, or solver libraries as production modules.
  - Detect code-bound solver markers (`crosshair`, `hypothesis-crosshair`, `#[kani::proof]`, `kani::any`, or `verify.formal_command` invoking `crosshair`/`kani`/`dafny`/`quint`/`tlc`) and property-testing markers (`proptest`, `quickcheck`, `fast-check`, `hypothesis`, `rapid`, `mulberry32`, `xorshift`).
- **Polyglot runner invocations & output parsers (`polyglot_runners.rs`):**
  - Build per-file isolated commands using `scrub_child_env` (stripping `VIRTUAL_ENV`, `PYTHONHOME`, `NODE_OPTIONS`, `NODE_TEST_CONTEXT`, and credentials), setting `CI=true` and `--` operand separators:
    - Rust: `cargo test --test <stem>` (for `tests/*.rs`) or `cargo test`.
    - Go: `go test -json ./...`.
    - Python: untracked non-symlink `.venv/bin/pytest` or `venv/bin/pytest`, else `pytest`, with `-v --junitxml=<tmp>`, `PYTHONDONTWRITEBYTECODE=1`, and `PYTHONPATH=src` if `crates/pdd-core/src/` exists.
    - JS/TS: `node --test-reporter=tap -- <file>` / Vitest / Jest.
  - Parse TAP v13, JUnit XML (using real XML parser `roxmltree`, rejecting `<!DOCTYPE` entity declarations), `go test -json`, `cargo test` summaries, and pytest/Vitest verbose output. Fail closed on non-zero exit, failing assertions, `total == 0`, `skipped > 0`, timeout, or missing runner binary.
- **Tier classification:**

| State / Tier | `satisfies_code_verification` | Meaning |
| --- | --- | --- |
| `proved_solver_code` | `true` | All formal files pass (`total > 0`, `skipped == 0`), code-bound to production modules, code-bound solver evidence + verified non-syntax failing mutation control |
| `bounded` | `true` | All formal files pass (`total > 0`, `skipped == 0`) and bind to real production modules (Tier 1 PBT / seeded PRNG / exhaustive grid) |
| `proved_spec_model` | `false` | Passing formal file imports zero production modules -> emits `[formal-spec-model-only]` `Not proved` reason |
| `missing` | `false` | Invariant rules changed with no formal files or `formal_command` (advisory when unclaimed) |
| `not-applicable` | `true` | Zero formal files, zero touched invariant rules, and no `formal_command` |
| `not-run` / `failed` | `false` | Missing runner or timeout (`not-run` -> `Not proved`); failing/skipped/zero-test run (`failed` -> `Failed`) |

## Public contract

- `inspectFormalFileBinding({ filePath, content, language, targetModules, allRepoFiles }) -> { file: string, language: string, importedProductionModules: string[], coversTargets: boolean, codeBound: boolean, hasCodeBoundSolver: boolean, hasPropertyTesting: boolean, tier: string, satisfiesCodeVerification: boolean }`
- `parse_test_summary_output({ runner_kind, stdout, stderr, exit_code }) -> { ok: boolean, total: integer, passed: integer, failed: integer, skipped: integer }`

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `is_test_owned_path`, `is_production_surface_file`, `scrub_child_env`.
- [Verify config](verify-config.prompt.md): `parse_verify_config`.
