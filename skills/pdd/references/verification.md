# Verification, native tests, property checks, and `pdd prove`

Prompt checks (`pdd test`) prove the **prompt**. Code-Space readiness requires proving the **real user path** against real code in the repository's own test runner and local environment.

## 1. Real user path & Feature Map (`pdd.json`)

Every behavior change must exercise the real user-facing surface — real CLI invocation, local server/browser flow, or real integration boundary — never mocked-only stubs. Maintain the repository **Feature Map** in `pdd.json` under `verify`:

```json
{
  "verify": {
    "test": "npm test",
    "paths": [
      {
        "id": "orders-cli",
        "name": "Orders CLI end-to-end flow",
        "when": ["src/orders/**", "bin/orders.mjs"],
        "run": "node scripts/verify-orders.mjs",
        "needs": []
      }
    ]
  }
}
```

- `when`: path globs covering files that affect that user path.
- `run`: repo-native verification command (reference verification scripts by repo-relative path).
- `needs`: capability strings (`tty`, `browser`, `docker`, `ios-simulator`, `account:<name>`, custom).
- Update `verify.paths` when adding or changing a user-facing surface. `pdd prove` trusts `verify` recipes from the merge base (`base:pdd.json`), so new recipes run locally on their introducing PR and become trusted once merged.

## 2. Single exit command: `pdd prove`

- **General exit check:** `pdd prove [--base REF] [--timeout MIN] [--json]` runs offline diff lint, the declared repo test command, merge-base trusted `verify.paths` recipes, and auto-discovered formal/property checks, reporting **`Proved`** (exit 0), **`Failed`** (exit 1), or **`Not proved`** (exit 3) alongside a `Formal:` status (`not-applicable` on docs/UI/CRUD PRs).
- **Bug-contrast proof:** `pdd prove --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--json]` verifies the regression test fails with the defect symptom on unpatched base code and passes on head code.

## 3. Native test strategy by work kind

| Work kind | Required native verification |
|---|---|
| **Feature** | Interface and integration tests in the repo's native runner translating every approved Story acceptance criterion **1-to-1**, with unchanged-state / `0`-write assertions on negative rules. |
| **Bug fix** | **Red→Green TDD:** write the failing regression test first against unpatched code → observe the real defect failure → state `Defect:` and `Not caught because:` → apply root fix → observe pass (verify with `pdd prove --base ... --test ... --expect ...`). |
| **Invariants & stateful rules** | Code-bound property/formal checks (§4 below) against real production code. |
| **`kind: native-only` / OS boundaries** | Non-mocked real-host probes exercising the actual boundary: real binaries, DB/transport drivers, local servers, live auth/CSRF/path-traversal checks, sockets, and filesystem/OS boundaries. Mocked-only shells never prove OS or transport boundaries. |
| **CLI apps** | Native integration tests spawning the real entry binary (plus optional `pdd test --target code` configured under `pdd.json` `"code": {"commands": {"prompts/<cmd>.prompt.md": "node bin/<cmd>.mjs"}}`). |

## 4. Code-bound property and formal checks

Run code-bound property checks whenever a PR touches real invariants: state transitions, parsers/validators/serializers, auth/permissions/trust boundaries, money/counts/metrics/math, locking/dedup/scheduling, `## Rules to check`, or modules with existing formal tests. Skip as **`not-applicable`** on docs, copy/layout/UI, pure glue/config, or simple CRUD with no invariants.

- **Tier-1 zero-install default:** Use the repo's installed property library (`fast-check`, `Hypothesis`, `proptest`, `rapid`) if present; otherwise write a deterministic seeded PRNG fuzz loop (200+ generated worlds) or finite small-domain grid directly against real production code.
- **Auto-discovered file names** (run by `pdd prove`): JS/TS `test/*.formal.test.{mjs,js,ts}`, Python `tests/test_formal_*.py` / `*_formal_test.py` / `formal/test_*.py`, Go `*_formal_test.go`, Rust `tests/*formal*.rs`, or merge-base `verify.formal_command` in `pdd.json`.
- **Code-bound rule:** Formal checks must import and execute real production code — never standalone spec models (`proved_spec_model` never satisfies code verification). When using an opt-in solver (CrossHair, Kani, Z3, Quint/TLA+ replay), isolate solver contexts and timeouts per test.
- **Formal mutation control & vector export:** Mutate 1–3 logic conditions in production code, run the formal suite to confirm at least 1 assertion fails (syntax errors don't count), revert, and re-verify green. Export shrunk counterexamples or boundary grids to compact scenario JSON with `pdd vector export --help`.

## 5. Independent verification, Deliberate-Break Probe, and honest disclosure

- **Lint & local smoke:** Run `pdd lint --diff`, recommended advisory `pdd lint --ai --diff`, safe local live checks (ask before touching personal credentials), and the native test suite.
- **Writable Fresh Verifier + Deliberate-Break Probe:** On non-trivial changes, run a fresh writable Verifier (clean file paths only — prompt, Story, `git diff`, harness outputs, zero Builder chat history). Temporarily flip 1–3 changed logic conditions or return values in production code, run the PR's tests, confirm at least 1 assertion fails, then revert and re-verify green.
- **Blind Read-Only Reviewer:** Hand clean file paths and the Verifier's result to a strictly read-only reviewer following [review.md](review.md).
- **Honest `Not proved:` disclosure:** Report exact commands run and real outputs. Explicitly list anything not verified live under `Not proved: <item> (<reason>)` — never imply a simulated or mocked check proved live runtime behavior.
