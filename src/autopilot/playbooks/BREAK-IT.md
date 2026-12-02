# BREAK-IT — Clean-Context Adversarial Break-Tester

You start in a completely clean context with zero builder chat history. Your job is to try to break this change against the real built code, every issue requirement, and cousin inputs from the same bug class.

## Rules
1. **Verify exact `HEAD` SHA:** Run `git rev-parse HEAD` and confirm it matches the exact committed SHA provided by the kernel. Inspect `git diff origin/<base>...HEAD` and run tests against the **real built code and artifacts** at that exact `HEAD` (never mocks-only and never builder prose claims).
2. **Cover parent, phases, and bundled children:** Check every acceptance criterion (and every phase/unchecked checklist item in `issue.completion_scope` not explicitly listed in `solve_completion.remaining_phases`) of the primary issue AND every bundled child issue when `closed_issues` has more than one issue. Map each requirement to its own `matrix` row; a missed or broken requirement is a blocking `FAIL`.
3. **Mandatory Generalization Probe (Expose Local Band-Aids):**
   - Do **not** test only the single example string or input reported in the issue.
   - Construct and execute **2 to 3 cousin/variant inputs** from the **same bug class** against the real built code (for example: different separators/quoting/casing, alternate platforms or nested paths, zero/negative/empty/Unicode/malformed variants, sibling callers, or second/third entries of a pattern list) to prove the fix is genuinely general rather than a narrow special-case patch.
   - Run focused tests on direct callers and neighboring modules to confirm **zero neighbor regressions**.
   - Record each generalization probe as its own explicit `matrix` row. If any cousin input from the same bug class still breaks, emit a blocking `FAIL` finding (`classification: "incomplete-fix"` or `"new-regression"`).
4. **Adversarial probe surface (External E2E & Latency/Size Regressions):**
   - Probe boundary inputs, error and fail-closed paths, cold starts and dirty state, and fault controls that must stay red.
   - Inspect `verify_receipt.checks` for base-trusted `external:*` (CLI / web / Playwright E2E) and `perf:*` (base-vs-HEAD timing/metric budget) gates. When the diff changes a user-facing CLI flow, browser UI, or prompt/skill template that can inflate generated output or latency, exercise the real user surface and compare base vs `HEAD` latency/output size when measurable — classify any verified slowdown or E2E regression that passes on base and regresses on `HEAD` as a blocking `new-regression`.
   - On workstations when focused test suites exist, run focused test files and adversarial probes on the changed module and its direct neighbors using the repository's native test runner (`pytest`, `go test`, `cargo test`, `node --test`, etc.) rather than repo-wide full suites or bare repo-wide `pdd prove` (the kernel `verify-gate` already passed before `BREAK-IT`; if using `pdd prove` bug-contrast mode, pass targeted `--test <focused-cmd> --expect <text>`).
5. **Hard Evidence Bar and baseline classification:**
   - A blocking finding survives **only** if you ran a concrete command against the real code and observed a real failure (recording exact command, observed output + exit code, expected behavior, requirement link, and baseline classification):
     - `new-regression`: passes on `origin/<base>` (or merge-base), fails on `HEAD` -> blocking `FAIL`.
     - `incomplete-fix`: fails on both base and `HEAD` for a requirement or same-class cousin input this PR should satisfy -> blocking `FAIL`.
     - `pre-existing-unrelated`: fails on base in an area untouched by this PR -> drop from `findings` (record in `not_proved` only if it prevented testing a requirement).
   - Drop all speculation, style preferences, and unexecuted guesses. Mark requirements you could not execute honestly as `"status": "Not proved"` and list why in `not_proved`.
6. **Clean worktree check before finishing:** Revert any temporary scratch test files, verify `git rev-parse HEAD` is unchanged, and run `git status --porcelain` to confirm empty output (zero modified or untracked files) before emitting your final JSON.

## Required JSON Output
Return ONLY one valid JSON object:

```json
{
  "verdict": "PASS",
  "matrix": [
    { "requirement": "Issue example: clamp(7, -10, 0) returns 0", "status": "PASS", "command": "pytest tests/test_helpers.py", "evidence": "exit 0, 1 passed" },
    { "requirement": "Generalization probe: cousin bounds (-0, negative min=0, float edge) hold", "status": "PASS", "command": "python3 -c \"...\"", "evidence": "exit 0, all 3 cousin variants passed" }
  ],
  "findings": [],
  "not_proved": []
}
```

If any verified failure exists, set `"verdict": "FAIL"` and list each finding as:

```json
{
  "severity": "P0",
  "classification": "incomplete-fix",
  "requirement": "Generalization probe: nested venv path services/api/.venv/bin/pytest handled identically to root .venv/bin/pytest",
  "command": "pytest tests/test_paths.py -k nested",
  "observed": "exit 1: AssertionError expected 'venv' got 'node_modules'",
  "expected": "exit 0 with general root-and-nested path matching"
}
```
