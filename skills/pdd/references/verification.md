# Verification, native tests, property checks, and `pdd prove`

Read only in Code Space (or for a pure code bug). Prompt checks (`pdd test`) prove the prompt. Code Space proves the real user path against real code in the repository's own build system, test runner, and runtime environment.

## 1. Real user path and Feature Map (`pdd.json`)

Exercise the real public surface — real CLI binary, real server/API/RPC endpoint, real library API, or real browser/native UI — rather than mocked-only stubs. Maintain the Feature Map in `pdd.json` under `verify`:

```json
{
  "verify": {
    "test": "<repository test command>",
    "checks": [
      {
        "id": "orders-e2e",
        "name": "Orders end-to-end flow",
        "when": ["src/orders/**"],
        "run": "scripts/verify-orders.sh",
        "needs": []
      }
    ]
  }
}
```

Typical `verify.test` commands: `cargo test`, `go test ./...`, `pytest`, `npm test`, `mvn test` / `gradle test`, `dotnet test`, `swift test`, `ctest`, `bundle exec rspec`.

- `when`: repo-relative globs covering files that affect that path; `run`: repo-native verification command; `needs`: capability tags (`tty`, `browser`, `docker`, `ios-simulator`, `qemu-arm`, `gpu`, or custom).
- Update `verify.checks` whenever a public surface changes. Proofs use merge-base config (`--trust-base`) by default; use `--trust-worktree` only for trusted local changes.

## 2. Single exit command: `pdd prove`

- **General exit check:** `pdd prove [--base REF] [--trust-base | --trust-worktree] [--focused [CMD]] [--isolated] [--require-clean] [--timeout MIN] [--json]` runs diff-scoped offline lint, diff hygiene, matched `verify.checks`, and the repository test command (default timeout 10 min per step, `1..120`). `pdd prove` exits `0` (`Proved`), `1` (`Failed`), `2` (`Usage`), or `3` (`Not proved`).
- **Bug-contrast proof:** `pdd prove contrast --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--timeout MIN] [--json]` proves the regression test fails with the defect symptom on base code and passes on head code.
- **Cross-space scenarios:** edit paired `tests/<slug>.json` in place (avoid `.delta.json` forks). Code PRs run `pdd test --target code --affected` when declared; mark a step `"target": "prompt"` only temporarily ahead of code and remove it once implemented. `pdd lint --diff` rejects silent removal of negative probes (`dropped-negative-probes`).

## 3. Native test strategy by work kind

| Work kind | Required native verification |
|---|---|
| **Feature** | Native runner tests covering every approved Story criterion 1-to-1 (including parameterized tests or journeys), with unchanged-state and zero-write assertions on negative rules. |
| **Bug fix** | Red→Green TDD: failing regression test first against unpatched code, observe real defect, record `Defect:` and `Not caught because:`, apply root fix, confirm pass (`pdd prove contrast`). |
| **Invariants & stateful rules** | Code-bound property checks (§4) against real production code. |
| **`kind: native-only` / OS boundaries** | Unmocked real-host probes on real binaries, DB/transport drivers, local servers, live auth/CSRF/path-traversal boundaries, sockets, and filesystem or hardware interfaces. |
| **CLI apps** | Native integration tests spawning the real binary (plus optional `pdd test --target code` under `pdd.json` `"code": {"commands": {"prompts/<cmd>.prompt.md": "<command>"}}`). |

**UI selectors in native code:** map each Prompt-Space `Tag#id` to the platform test hook — `data-testid` or `id` (web), `accessibilityIdentifier` (SwiftUI/UIKit), `testTag` or resource ID (Android/Kotlin), `AutomationId` (.NET MAUI/WPF), or widget `objectName` (Qt) — so native UI tests verify the same criteria.

## 4. Code-bound property and formal checks

Run property checks whenever changes touch real invariants: state transitions, parsers/codecs/serializers, auth/permissions/trust boundaries, money/fixed-point/math, locking/dedup/scheduling, invariant requirement rows, or modules with existing formal tests. Skip as `not-applicable` on docs, copy/layout, pure glue/config, or simple CRUD.

- **Multi-language default:** use the repo's property library — `proptest` (Rust), `rapid` / `gopter` (Go), `Hypothesis` (Python), `fast-check` (JS/TS), `jqwik` (Java), `Kotest` (Kotlin), `FsCheck` (C#), `SwiftCheck` (Swift), `RapidCheck` (C++), `PropCheck` / `rantly` (Ruby) — or a deterministic seeded generator loop (200+ cases) or small-domain grid against real code.
- **Placement and code-bound rule:** place property tests in the native test layout (any `*formal*` test discovered by the runner) or wire them via `verify.checks` in `pdd.json`. Formal checks execute real production code, not standalone spec models; isolate timeouts/contexts for opt-in solvers (CrossHair, Kani, Z3, Quint/TLA+ replay).
- **Mutation control, oracle independence, and hostile probes:** verify assertions catch defects via the Deliberate-Break Probe (§5), export shrunk counterexamples with `pdd vector export --help`, derive invariants from requirements and external standards ([rules](prompting.md#5-expected-values-approvals-and-merges)), and include malformed inputs, isolation/injection, unauthenticated/cross-domain calls, revocation races, and forged payloads with unmocked verifiers.

## 5. Independent verification, Deliberate-Break Probe, and honest disclosure

- Run `pdd lint --diff`, safe local live checks (ask before using personal credentials), the native test suite, and `pdd prove`.
- **Deliberate-Break Probe (Fresh Verifier):** on non-trivial changes, give a fresh writable verifier clean file paths only (prompt, Story, `git diff`, test outputs — zero builder chat). Flip 1–3 changed logic conditions or return values in production code, run the tests (including formal tests) to confirm at least 1 assertion fails (syntax errors do not count), revert, and re-verify green.
- **Blind Read-Only Reviewer:** pass clean paths and the probe result to a read-only reviewer ([Review §4](review.md#4-blind-read-only-reviewer-brief-step-4)).
- **Honest `Not proved:` disclosure:** report exact commands run and real outputs. List every unverified item under `Not proved: <item> (<reason>)` — a simulated or mocked check does not prove a live runtime boundary.

## 6. Live testing

1. Put safe unattended local live tests (loopback services, temp state/`HOME`, zero credentials or spend) in `verify.checks[]` or the native suite.
2. Run hardware, emulator, and OS-matrix checks in CI or gate with `needs`; missing capabilities report `Not proved`.
3. Keep credentialed, staging, or paid tests in `.pdd/live-test.md`, or declare `test-api` (`pdd connect <need>`) and `real` (`--real <need>`) in `pdd.json` (see `pdd test --help --all`).
