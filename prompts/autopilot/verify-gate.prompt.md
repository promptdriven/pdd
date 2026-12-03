# Autopilot verification gate and AI completeness closing lock

Own `src/autopilot/verify-gate.mjs`. It verifies clean git state and exact `HEAD` SHA, runs real local verification commands (`pdd lint`, `pdd test`, `pdd prove` focused on laptop / full on server, and native repo tests), detects shadow binaries and immutable protected build-script edits, and enforces the 5-line AI completeness closing lock (`Closes #N` vs `Part of #N`). Zero hardcoded `src/` or Prompt-Space path blockers exist in code; Prompt-Space separation is verified by the Step 6 Blind Reviewer checking the real `git diff`.

## Domain decisions

- **Lean protected build-script check (`detectBuildScriptEdits`).** Replaces 80 hardcoded script globs with `IMMUTABLE_PROTECTED_PATHS` plus explicit `protected_paths` (and `.git` / unsafe path traversal). Standard `src/**`, `test/**`, `prompts/**`, `user_stories/**`, and `docs/**` never trigger `reviewBeforeExecRequired`.
- **PDD vs non-PDD auto-detection (`isPddRepo`).** Detects PDD repositories cleanly (`pdd.json` or `prompts/` directory). On PDD repos, runs `pdd lint --diff origin/<base>`, `pdd test` when Stories/scenarios changed, and `pdd prove` (`--focused` when `testMode === 'fast_local'`, full when `'full_local'`). On non-PDD repos, skips PDD-only steps silently and runs `verify_command` or auto-detected native repo tests. Supports `runRepoTests: false` (used by Step 4A Prompt Space so Code-Space tests never run on Prompt-Space-only commits) and avoids running auto-detected `repo-tests` a second time whenever `pdd-prove` already executed (pass or fail) without an explicit custom `verify_command`.
- **Exact-SHA verification & process-group cleanup (`runVerifyGate`, `verifyReceiptMatchesHead`).** Confirms clean working tree, exact `HEAD` SHA before and after checks, `origin/<base>` SHA, comma-separated `git-diff` summaries (no NUL-glued filenames), and zero shadow binaries. Reaps spawned command process groups (`SIGTERM -> SIGKILL`) on timeout so no orphan test servers remain.
- **5-line AI multi-phase completeness lock (`formatClosingLines`).** Replaces deterministic Markdown phase parsers: emits `Closes #N` ONLY when the Step 6 Blind Reviewer outputs `all_phases_complete === true`; otherwise emits `Part of #N` plus a Markdown checklist of `remaining_items`.

## Public contract

- Exports `isPddRepo`, `detectBuildScriptEdits`, `runVerifyGate`, `verifyReceiptMatchesHead`, and `formatClosingLines`.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md), [Workflow loader](workflow-loader.prompt.md), and [Workspace runner](workspace-runner.prompt.md).
