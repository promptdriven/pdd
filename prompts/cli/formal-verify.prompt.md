# Language-agnostic code-bound formal verification

Discovers applicable formal and property test files, inspects whether they statically import real production code, runs each file in its own isolated subprocess, checks a mutation control, and classifies the verified proof tier for `pdd prove`.

A formal model that never imports the real code proves only a toy copy, not the software that ships. Isolating each formal file and checking a deliberate mutation also keeps solver deadlocks, skipped tests, or empty assertions from passing as proof.

**In short**
- Starts when `pdd prove` checks whether formal or property tests apply to a change, runs formal suites, or verifies a claimed proof tier.
- Limits: covers JS/TS, Python, Go, Rust, and Java/Kotlin; each formal file runs in its own isolated subprocess; `proved_solver_code` requires more than 0 executed tests, 0 skipped tests, production binding, solver evidence, and a failing mutation control.
- When it fails: unbound formal files drop to `proved_spec_model` and never satisfy code verification; missing runners, skipped tests, zero executed tests, timeouts, or syntax-only mutation crashes fail closed.

![Inputs, outputs and dependencies of cli/formal-verify](formal-verify.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `discover_formal_scope` | `{ root: text, touched_files: text[], all_files: text[], formal_command? }` | `{ applicable: bool, formal_files: text[], touched_prod_files: text[], invariant_rules: text[] }` | — | `fs.read`, `file-owner.resolve_owners` |
| `inspect_formal_file_binding` | `{ root: text, file_path: text, target_modules: text[], all_repo_files: text[] }` | `{ code_bound: bool, imported_production_modules: text[], has_code_bound_solver: bool, has_property_testing: bool, tier, satisfies_code_verification: bool }` | — | `fs.read` |
| `run_formal_verification` | `{ root: text, touched_files: text[], all_files: text[], base_verify?, claimed_tier?, target_modules?, timeout_ms?, env }` | `{ applicable: bool, ok: bool, state, tier, satisfies_code_verification: bool, files, errors, summary }` | — | `discover_formal_scope`, `inspect_formal_file_binding`, `repo-hygiene-lint.run_offline_lint`, `process.spawn` |
| `verify_formal_mutation_control` | `{ root: text, target_file: text, mutated_content: text, formal_files: text[], timeout_ms?, env }` | `{ executed: bool, failed_on_mutation: bool, syntax_only_crash: bool, exit_code: int, summary }` | — | `fs.write`, `process.spawn` |

## External ports

- `fs.read`
- `fs.write`
- `process.spawn`

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md)
- [File owner lookup](file-owner.prompt.md)
- [ProveReceipt](../../contracts/lint-and-prove.md#provereceipt)
- [VerifyPath](../../contracts/lint-and-prove.md#verifypath)

</details>

## One formal proof check from start to end

Maya edits `pricing.py` and runs `pdd prove`. Formal scope discovery finds `tests/test_formal_pricing.py` and two invariant rules from the paired Story. Static binding inspection strips comments and strings, confirms `test_formal_pricing.py` imports `pricing` and uses `crosshair`, and runs the file in its own clean subprocess where all 14 checks pass with 0 skipped. A mutation control flips a sign inside a temp copy of `pricing.py`, the formal test catches the mutant cleanly, and the run classifies as `proved_solver_code`.

## Discovering formal scope and code bindings

### `discover_formal_scope`

Finds canonical regular formal test files and explicit invariant rules (`## Rules to check` in Stories or invariant domain rules in prompts) so ordinary PRs with no formal tests incur zero busywork. **When no formal files, no invariant rules, and no merge-base `verify.formal_command` apply, the stage stays `not-applicable`.**

Canonical formal test file patterns are:

- `*.formal.test.*`
- `test_formal_*.py`
- `*_formal_test.py`
- `formal/test_*.py`
- `*_formal_test.go`
- `tests/*formal*.rs`

When invariant rules exist with zero formal files:

- no positive `proved` claim is asserted → non-blocking advisory (`state: "missing"`, `ok: true`)
- a positive `proved` claim is asserted → fails closed (`ok: false`)

For example: Dev fixes a typo in a CLI help string in a repo with no formal files and no invariant rules. `discover_formal_scope` returns `applicable: false` and `pdd prove` skips the formal stage cleanly.

### `inspect_formal_file_binding`

Checks statically whether one formal file actually imports or invokes real production code rather than testing a standalone copy. **A formal file importing zero production modules classifies strictly as `tier: "proved_spec_model"` with `code_bound: false` and `satisfies_code_verification: false`, and never satisfies code verification.**

Before reading imports or references, strip comments and string literals. Recognize production bindings across:

- JS and TS: `import` and `require` (excluding `import type`)
- Python: `import` and `from`
- Go: `go.mod` module paths and same-package symbols
- Rust: `use <crate>::...` resolved through `Cargo.toml`
- Java and Kotlin: same-project imports and package declarations
- CLI harnesses: explicit command argv invocations of production entrypoints

Never count test helpers, fixtures, `specs/`, `models/`, or solver libraries (`z3`, `hypothesis`, `fast-check`, `proptest`, `rapid`) as production modules.

For example: `tests/test_formal_model.py` imports only `z3` and `models/pricing_spec.py`. `inspect_formal_file_binding` finds zero production modules and marks it `proved_spec_model` with `satisfies_code_verification: false`.

## Running proofs and mutation controls

### `run_formal_verification`

Runs every applicable formal file in its own isolated subprocess with a scrubbed environment, parses structured test output, and assigns the verified proof tier. **Every formal file runs separately so one passing file can never credit an unexecuted file, and Z3 global context deadlocks cannot cross files.**

- Resolve literal runner operands in merge-base `verify.formal_command` and execute multi-file operands one file at a time. Run merge-base trusted `verify.formal_command` even when touched production files are empty, still requiring attributable code binding for `Proved`.
- Refuse git-tracked `.venv` binaries so untrusted repository environments cannot execute.
- Parse structured TAP, JUnit XML, `go test -json`, or Cargo output. Fail closed on non-zero exit, zero executed tests, any skipped or todo test, timeout, or missing runner.

Proof tier classification follows strict evidence rules:

1. `proved_solver_code`: passing formal tests (`> 0` executed, `0` skipped), production binding covering `target_modules`, code-bound solver evidence (`crosshair`, `hypothesis-crosshair`, or `#[kani::proof]`), and a verified failing mutation control (`failed_on_mutation: true`).
2. `bounded`: passing code-bound property or grid tests without solver and mutation control evidence.
3. `proved_spec_model`: formal tests with zero production code bindings (`satisfies_code_verification: false`).

For example: a Python suite runs `hypothesis` against `pricing.py` and passes 500 generated examples with `0` skipped, but uses no symbolic solver and runs no mutation control. `run_formal_verification` classifies it as `bounded`, not `proved_solver_code`.

### `verify_formal_mutation_control`

Applies `mutated_content` to `target_file` inside a clean temporary copy with bytecode caches stripped and runs `formal_files` to confirm the formal suite genuinely detects broken code. **Only a real assertion or property failure counts as `failed_on_mutation: true`; syntax, import, or compile-only crashes set `syntax_only_crash: true` and do not pass mutation control.**

For example: mutating `amount >= 0` to `amount > 0` in a temp copy causes `test_formal_pricing.py` to fail with an assertion counterexample on `amount = 0`. `verify_formal_mutation_control` returns `executed: true`, `failed_on_mutation: true`, and `syntax_only_crash: false`.
