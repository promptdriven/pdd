# Compare the app only after its Screen is ready

As a developer checking a Prompt Interpreter Screen against its `.ui.svg` drawing with `pdd test --screen`, I want the actual app to be ready before a drawing verdict, so that loading or setup requirements do not look like missing app parts.

## Acceptance criteria

1. A Prompt Interpreter Screen that becomes ready before the 10-second readiness deadline is compared inside its declared app surface (for HTML, SVG, text, and grid Screens) after fonts and layout settle, within the 60-second browser limit, measuring positions relative to the app area so shell labels and offsets cannot affect the verdict.
2. A Prompt Interpreter Screen still loading at the deadline exits with code 6 (`code: "screen-not-ready"`, `state: "loading"`, `reason: "timeout"`) without a drawing table or missing-part verdict; an unopened Screen exits with code 6 (`state: "not-open"`, `reason: "not-open"`) and explains that opening must be deliberate because it can spend AI calls.
3. A failed state read, failed render, or unknown action exits with code 6 (`state: "error"`, `reason` of `state-read-failed`, `render-failed`, or `action-unknown`); an older painted frame cannot turn pending or unknown work into ready.
4. A legacy or unsupported Prompt Interpreter viewer exits with code 6 (`state: "unknown"`, `reason: "viewer-update-required"`); a ready viewer with a missing, ambiguous, or inaccessible app surface exits with code 6 (`state: "ready"`, `reason: "surface-unavailable"`).
5. A missing required part inside a ready app exits with code 1 with the failed drawing rows, while a matching ready app exits with code 0; ordinary pages keep their existing pass, mismatch, invalid-input, and browser-error behavior, and comparison never clicks Open, sends an action, or spends AI calls.
6. In `--json` mode, a not-ready result contains `drawing`, `url`, `outcome: "not-ready"`, `code: "screen-not-ready"`, `state`, `reason`, `message`, and `exit_code: 6`, with no `rows` or `passed` field; ordinary comparison JSON stays unchanged.

## Rules to check

- Comparison is strictly read-only. Forbidden: clicking Open or app controls, posting actions, spending AI calls, or letting shell labels, duplicate IDs, or stale frames alter the app verdict.
- Native browser verification lives in `crates/pdd-lint` (`crates/pdd-lint/tests/screen_door_readiness.rs` and `crates/pdd-lint/src/ui/screen_compare.rs`), serving synthetic Screen protocol pages and verifying real DOM capture, stdout, JSON output, exit code 6, and zero action POSTs.
