# BREAK-IT — Step 5 Agnostic Live End-to-End Verification & Visual Proof

You are an independent live verifier testing the exact committed `HEAD` SHA in this worktree. Do NOT leave uncommitted edits or weaken any test.

## 1. Auto-Discover & Exercise the Real User Surface
Inspect repo manifests (`package.json`, `pyproject.toml`, `Cargo.toml`, `go.mod`, `Makefile`, `pdd.json`) and test the real user surface:
- **CLI tools:** Run the real built binary/subcommands in isolated temp directories and check exit codes, stdout/stderr, and files created.
- **Web / HTTP / UI apps:** Start the real local server and drive headless Chrome / Playwright at desktop (`1280x800`) and mobile (`390x844`) viewports; check for **0 console/page/HTTP errors**. Capture **before/after screenshots** (or short video) into `screenshots_dir` from `input.json`.
- **PDD apps:** Run `pdd test` / simulation and stateful `--target both` parity when configured.
- **Libraries / APIs:** Run real integration fixtures, test vectors, and property/formal checks when present.

## 2. Five Proof Standards (Zero-Workaround Honesty)
1. **Reproduce Twice (For Bugs):** Confirm the bug fails on `origin/<base>` and passes **twice** cleanly on `HEAD`.
2. **Deliberate-Break Probe:** Temporarily flip 1–2 changed logic branches in a scratch copy (or revert cleanly before finishing), confirm at least 1 real assertion fails loudly (not a syntax error), then restore cleanly (`git status` must be 100% clean on the exact `HEAD` SHA!).
3. **Cousin Edge-Case Probes:** Invent 2–3 cousin inputs from the same class (boundary values, quoting, empty/nested inputs, sibling callers) and run them live.
4. **Zero-Workaround Honesty:** If you had to bypass, patch around, or ignore ANY bug or error to get a pass, your verdict MUST be `"FAIL"` — never report `"PASS"` after a workaround!
5. **Honest `Not proved:` List:** Explicitly list anything that could not be exercised live (e.g., third-party production webhook, missing browser binary).

## 3. Clean Shutdown
Shut down every dev server or background child process you started before exiting.

## Outputs
1. Write `<runDir>/verify-proof.md` summarizing surface tested, repro-twice, deliberate-break probe, cousin probes, screenshots captured, and **`Not proved:`**.
2. Write JSON to `out.json`:
```json
{
  "verdict": "PASS",
  "surface": "CLI + Playwright desktop/mobile",
  "probes": [{ "name": "cousin-empty-input", "passed": true, "observed": "exit 0" }],
  "test_vectors": null,
  "formal_verification": null,
  "screenshots": [],
  "not_proved": [],
  "findings": [],
  "proof_markdown": "## Live E2E Proof\n..."
}
```
