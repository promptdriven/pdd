# Verification, native tests, property checks, and `pdd prove`

Prompt checks (`pdd test`) prove the **prompt**. Code-Space readiness requires proving the **real user path** against real code in the repository's own test runner and local environment.

## 1. Real user path & Feature Map (`pdd.json`)

Every behavior change must exercise the real user-facing surface — real CLI invocation, local server/browser flow, or real integration boundary — never mocked-only stubs. Maintain the repository **Feature Map** in `pdd.json` under `verify`:

```json
{
  "verify": {
    "test": "npm test",
    "checks": [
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
- `needs`: capability strings (`tty`, `browser`, `docker`, `ios-simulator`, custom).
- Update `verify.checks` when adding or changing a user-facing surface. Proofs use merge-base configuration and `verify.trust_files` by default. Use `--trust-worktree` only to try trusted local changes.

## 2. Single exit command: `pdd prove`

- **General exit check:** `pdd prove [--base REF] [--trust-base | --trust-worktree] [--focused [CMD]] [--isolated] [--require-clean] [--timeout MIN] [--json]` runs diff-scoped offline lint, diff hygiene, matched `verify.checks` recipes, and the selected repository test command. Wall-clock `--timeout` uses `verify.timeout_minutes` or defaults to **10 minutes** per step (`1..120` minutes). Reports **`Proved`** (exit 0), **`Failed`** (exit 1), or **`Not proved`** (exit 3).
- **Bug-contrast proof:** `pdd prove contrast --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--timeout MIN] [--json]` verifies the regression test fails with the defect symptom on unpatched base code and passes on head code.

## 3. Native test strategy by work kind

| Work kind | Required native verification |
|---|---|
| **Feature** | Interface and integration tests in the repo's native runner translating every approved Story acceptance criterion **1-to-1**, with unchanged-state / `0`-write assertions on negative rules. |
| **Bug fix** | **Red→Green TDD:** write the failing regression test first against unpatched code → observe the real defect failure → state `Defect:` and `Not caught because:` → apply root fix → observe pass (verify with `pdd prove contrast --base ... --test ... --expect ...`). |
| **Invariants & stateful rules** | Code-bound property/formal checks (§4 below) against real production code. |
| **`kind: native-only` / OS boundaries** | Non-mocked real-host probes exercising the actual boundary: real binaries, DB/transport drivers, local servers, live auth/CSRF/path-traversal checks, sockets, and filesystem/OS boundaries. Mocked-only shells never prove OS or transport boundaries. |
| **CLI apps** | Native integration tests spawning the real entry binary (plus optional `pdd test --target code` configured under `pdd.json` `"code": {"commands": {"prompts/<cmd>.prompt.md": "node bin/<cmd>.mjs"}}`). |

## 4. Code-bound property and formal checks

Run code-bound property checks whenever a PR touches real invariants: state transitions, parsers/validators/serializers, auth/permissions/trust boundaries, money/counts/metrics/math, locking/dedup/scheduling, `## Rules to check`, or modules with existing formal tests. Skip as **`not-applicable`** on docs, copy/layout/UI, pure glue/config, or simple CRUD with no invariants.

- **Tier-1 zero-install default:** Use the repo's installed property library (`fast-check`, `Hypothesis`, `proptest`, `rapid`) if present; otherwise write a deterministic seeded PRNG fuzz loop (200+ generated worlds) or finite small-domain grid directly against real production code.
- **Where property tests live:** Place them in the repo's native test suite (e.g., `test/*.formal.test.{mjs,js,ts}`, `tests/test_formal_*.py`, `*_formal_test.go`, `tests/*formal*.rs`) or wire a dedicated command via a `verify.checks` recipe in `pdd.json` so `pdd prove` runs it automatically.
- **Code-bound rule:** Formal checks must import and execute real production code — never standalone spec models (`proved_spec_model` never satisfies code verification). When using an opt-in solver (CrossHair, Kani, Z3, Quint/TLA+ replay), isolate solver contexts and timeouts per test.
- **Formal mutation control & vector export:** Mutate 1–3 logic conditions in production code, run the formal suite to confirm at least 1 assertion fails (syntax errors don't count), revert, and re-verify green. Export shrunk counterexamples or boundary grids to compact scenario JSON with `pdd vector export --help`.
- **Anti-tautology formal oracle independence:** Derive format, protocol, and security invariants from the PRD, external RFCs/standards, and the `base` branch's security posture — never solely from newly amended `HEAD` prompts or contracts. Pair positive tests with hostile/negative inputs (such as malformed media or zero-dimension headers, Git submodule isolation, unbracketed control injection, pre-append audit-chain tampering, unauthenticated local-socket or cross-domain token calls, stop/revocation state-drain races, and forged or synthetic receipt payloads). Keep authentication and callback verifiers unmocked, assert exact non-tautological receipt binding fields (such as delivery mode and target identity), and preserve baseline security negative probes whenever updating scenario selectors or delta test suites.

## 5. Independent verification, Deliberate-Break Probe, and honest disclosure

- **Lint & local smoke:** Run `pdd lint --diff`, recommended advisory `pdd lint --ai --diff`, safe local live checks (ask before touching personal credentials), and the native test suite.
- **Writable Fresh Verifier + Deliberate-Break Probe:** On non-trivial changes, run a fresh writable Verifier (clean file paths only — prompt, Story, `git diff`, harness outputs, zero Builder chat history). Temporarily flip 1–3 changed logic conditions or return values in production code, run the PR's tests, confirm at least 1 assertion fails, then revert and re-verify green.
- **Blind Read-Only Reviewer:** Hand clean file paths and the Verifier's result to a strictly read-only reviewer following [review.md](review.md).
- **Honest `Not proved:` disclosure:** Report exact commands run and real outputs. Explicitly list anything not verified live under `Not proved: <item> (<reason>)` — never imply a simulated or mocked check proved live runtime behavior.

## 6. Live testing

1. Put safe local live tests in `verify.checks[]` or the native suite. Use loopback services and temporary state or `HOME`. These checks can run unattended without personal credentials or external spend.
2. Run heavy emulators, specialized hardware, and OS matrices in CI or configure opt-in checks with explicit `needs` capabilities. A matched check missing a capability reports `Not proved`.
3. Keep credentialed, staging, and paid tests in a repo-authored `.pdd/live-test.md`, or declare `test-api` (connected via `pdd connect <need>` with outside-sandbox proxy key-swap and per-run/24h caps) and `real` (opt-in `--real <need>` with fresh biometric/passkey approval) needs in `pdd.json`. Use `pdd auto-approve on --owner <owner>` and `pdd approvals` for passkey-signed skip mode, and `--sandbox vm` for untrusted repos. Standard sandboxing contains PDD-run checks, not an outer coding-agent shell — pair with branch protection on `main` and non-admin tokens unless running inside `--agent-sandbox`.
