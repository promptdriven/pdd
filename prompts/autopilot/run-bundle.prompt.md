# Autopilot run bundle and zero-spam no-PR audit trail

Own `src/autopilot/run-bundle.mjs`. It creates per-run local artifact directories under `~/.cache/pdd/runs/<repo>/<run-id>/`, writes clean file handoffs between AI stages (`issue.json`, `triage.json`, `brief.md`, `verify-proof.md`, `review.json`, `pr-body.md`, `out.json`, `screenshots/`), records intercepted GitHub mutations in `--no-pr` / `dry_run` mode, and lists/reads logs for `pdd autopilot logs`.

## Domain decisions

- **Cache root and repo slug.** Resolves runs root to `$PDD_AUTOPILOT_RUNS_DIR` if set, otherwise `<XDG_CACHE_HOME or ~/.cache>/pdd/runs/<repo-slug>/<run-id>/` where `<repo-slug>` replaces non-`[A-Za-z0-9._-]` characters with `-`. Rejects symlinks and path traversal fail-closed.
- **Zero-spam `--no-pr` / `dry_run` guard.** `isNoPrMode({ flags, env })` returns `true` when `--no-pr`, `--dry-run`, `dry_run: true`, or `PDD_AUTOPILOT_NO_PR=1` is set. In no-PR mode, Autopilot executes every real stage locally (reading GitHub issues, running triage, deep investigation, Prompt Space + Code Space edits in local worktrees, live E2E + Playwright screenshots, blind review, and PR body generation) while recording every would-be branch push, PR open/update, comment, label, or reaction into `would-be-github-writes.jsonl` with zero outbound GitHub write calls.
- **Secret-stripped file handoffs.** Every JSON and Markdown artifact (`issue.json`, `brief.md`, `verify-proof.md`, `review.json`, `pr-body.md`, `summary.json`, `events.jsonl`, `would-be-github-writes.jsonl`) passes through `redactOutbound` / `redactJsonLine` before writing (`0o600`).
- **Live run log inspection.** `listRunBundles` and `readRunEvents` let `pdd autopilot logs` inspect the latest or named run cleanly without private databases.

## Public contract

- `isNoPrMode({ flags, env } = {})`: returns boolean.
- `resolveRunsRoot({ env, home } = {})`: returns absolute runs cache root.
- `createRunBundle({ repoFullName, runId, noPr, env, home, fs, now } = {})`: creates directory layout (`stages/`, `screenshots/`) and returns handle `{ runId, runDir, screenshotsDir, stagesDir, noPr, writeJson, writeText, appendEvent, recordWouldBeWrite, stagePaths, readStageOut }`.
- `listRunBundles({ repoFullName, env, home, fs, limit = 20 } = {})`: returns newest-first array of `{ runId, runDir, updatedAt, summary }`.
- `readRunEvents({ runDir, fs, tail = 100 } = {})`: returns parsed array of event objects from `events.jsonl`.

## Dependencies

- [Secret redaction](secret-redaction.prompt.md) for fail-closed artifact redaction.
