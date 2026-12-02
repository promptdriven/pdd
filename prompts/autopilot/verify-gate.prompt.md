# Autopilot external verification gate

Runs external exact-SHA verification outside the builder session, detects untrusted build or test script edits before running repository code, and invokes the repository's local PDD CLI binary and shell-free tests under an allowlisted environment. Re-checks `HEAD` for post-run drift and returns deeply frozen redacted receipts verified strictly against the expected commit SHA.

## Dependencies

- Node built-ins: `node:child_process`, `node:fs`, `node:path`, `node:url`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md) — supplies `registerEnvSecrets` and `redactOutbound`.
- [Autopilot workspace runner and child execution boundary](./workspace-runner.prompt.md) — supplies `buildChildEnv`.
- [Unified stateless proof and feature map verification](../cli/prove.prompt.md) — supplies `loadVerifyConfig` and `detectRepoTestCommand`.
- [Story quality lint](../cli/story-lint.prompt.md) — supplies `isLintableStoryPath`.

## Domain decisions

The rules below reference options passed to `detectBuildScriptEdits`, `runVerifyGate`, and `verifyReceiptMatchesHead`.

```mermaid
flowchart TD
    Pre["Validate inputs and inspect worktree .git"] --> Git["Run git status, HEAD, origin/base, and -z diff"]
    Git --> Untrust{"Untrusted build or test script edited"}
    Untrust -->|"Yes and unapproved"| Hold["Return frozen receipt with reviewBeforeExecRequired"]
    Untrust -->|"No or approved"| Checks["Run shell-free pdd lint, test, prove, and repo tests"]
    Checks --> Post["Re-verify HEAD SHA unchanged"]
    Post --> Freeze["Redact summaries and return deeply frozen receipt"]
```

### Untrusted build and test script detection (`detectBuildScriptEdits`)

- Fail closed on non-array input, non-string or empty paths, control bytes, git-quoted escapes (`"`), absolute or UNC paths, Windows drive prefixes, raw `..` segments before normalization, or any `.git` path segment.
- Normalize `\` to `/`, strip leading `./` and duplicate slashes; when an entry contains `\`, also test its slash-collapsed raw-backslash POSIX candidate against globs so literal-`\` filenames (like `test/setup.a\b.mjs` or `vitest.config.a\b.mjs`) cannot bypass review-before-exec while innocent `src\app.mjs` stays safe.
- Match lowercased paths via a dotfile-safe, case-insensitive wrapper over `path.posix.matchesGlob` against frozen `UNTRUSTED_SCRIPT_GLOBS`.
  - Covers build, manifest, test-runner, linter, hook, CI, PDD control (`pdd.json`, `WORKFLOW.md`, `.pdd/autopilot/**`), polyglot manifests (`**/gemfile`, `**/package.swift`, `**/gradlew`, `**/run-test.rb`, `**/ctesttestfile.cmake`), monorepo `**/scripts/**` and `**/tools/**`, hidden shell scripts (`.evil.sh`), and root/nested test-helper/setup/preload/hook globs.
- Standard `src/**`, `test/*.test.*`, `prompts/**`, `user_stories/**`, `docs/**`, and `fixtures/**` files do not trigger review-before-exec holds.

### Preflight, review-before-exec, and external checks (`runVerifyGate`)

- Register host secrets via `registerEnvSecrets` and validate inputs before spawning any subprocess: `worktreePath` (resolved via `path.resolve` so trailing slashes cannot bypass symlink checks; refuse non-directories under default `execFile`), optional plain-object `config`, and optional function `gitExec`.
- Also validate strict `baseRef` (`origin/<branch>`, no metacharacters), 40-hex `expectedHeadSha`, valid `now`, and absolute `pddBinPath` (default `../../bin/pdd.mjs`, never bare PATH `pdd`).
- Inspect `join(resolve(worktreePath), ".git")` via `lstatSync` whenever `worktreePath` is an existing directory, failing closed (`preflight-worktree`, zero subprocesses) if `.git` is a symlink or unreadable.
- When `.git` is a regular file or directory, set `hasRealGit: true` and run the five git preflight/post-flight commands via `opts.gitExec` (default `defaultExecFn` if `hasRealGit`, else `execImpl`), while running `pdd` and repo test commands via `opts.execFn` (default `defaultExecFn`).
- **Git preflight (strict order, `GIT_TERMINAL_PROMPT=0` + `buildChildEnv`):**
  - `git status --porcelain` (any tracked or untracked output fails closed).
  - `git rev-parse --verify HEAD` (must match `expectedHeadSha`) and `git rev-parse --verify origin/<base>`.
  - `git diff --no-renames --name-only -z origin/<base>...HEAD` (preserving source paths on renames; NUL-delimited with LF/CRLF fallback for line mocks; `detectBuildScriptEdits` still rejects `"`).
- Run `detectBuildScriptEdits` immediately after diffing: if untrusted edits exist and `reviewBeforeExecApproved` is not strictly `true`, return a frozen fail-closed receipt (`passed: false`, `reviewBeforeExecRequired: true`) with zero `pdd` or repo test runs.
- **Shell-free verification checks (allowlisted `buildChildEnv`, `shell: false`; never coerce `null` exit, timeout, signal, or error to `0`):**
  - `pdd lint --diff origin/<base>`.
  - Conditional `pdd test`: runs when `runPddTest` is `true`, or when `runPddTest` is not `false` and diff touches Stories (`isLintableStoryPath` or `stories/*.md`) or candidate runtime scenario JSON (`isCandidateScenarioJsonPath` in `src/shared/test-paths.mjs`, verified on real git worktrees via bounded safe `isPddScenarioJsonFile`).
  - Conditional `pdd prove --base origin/<base>` (adding `--focused` when merge-base `pdd.json` defines `verify.paths[]`; only exit `0` passes): runs when `runPddProve` is `true`, or when `runPddProve` is not `false` and either `hasRealGit` is `false` or `loadVerifyConfig(worktreePath, {gitRef: trustedBaseRef}).loadStatus` is not `"absent"`.
    - Skips cleanly on non-PDD repos lacking trusted `verify` config while failing closed on `ok`/`invalid`/`unreadable` configs.
  - `repo-tests`: uses explicit `config.verify_command`, or (when omitted and `pdd-prove` did not run on a real git repo with trusted `verify` config) `detectRepoTestCommand(worktreePath, {env: childEnv})`.
    - Reject unquoted shell metacharacters, backticks, `$(`/`${`, unclosed quotes, control bytes, or disallowed inline `KEY=VAL` prefixes (allowing only safe keys like `PYTHONPATH`, `NODE_ENV`, `CI`, `TZ`, `LANG`, `GOFLAGS`, `RUST_BACKTRACE`, `CARGO_TERM_COLOR`) without executing.
- Re-verify `git rev-parse --verify HEAD` after all checks to fail `git-head-post` on drift. Redact summaries via `redactOutbound` (`summarizeOutput` keeps the last non-empty redacted line capped at `500` chars on pass, or up to the last `12` redacted lines capped at `1,500` chars on failure), and deeply freeze the receipt.

### Exact-SHA receipt verification (`verifyReceiptMatchesHead`)

- Use own-property lookups throughout: require 40-hex `headSha`, plain-object `receipt`, own 40-hex `receipt.headSha` matching `headSha` (case-insensitive), `passed: true`, and `reviewBeforeExecRequired` either `false` or omitted (rejecting `true` or non-booleans).
- When optional fields appear, require `checks` to be an array (empty `[]` allowed; each entry a plain object with non-empty `name`, boolean `passed` not `false` when defined, and `exitCode` equal to `0` when defined), 40-hex `baseSha` (if non-null), parseable ISO `checkedAt`, and string-array `untrustedScriptEdits`.

## Operations

Export `UNTRUSTED_SCRIPT_GLOBS`, `detectBuildScriptEdits`, `runVerifyGate`, and `verifyReceiptMatchesHead` from `src/autopilot/verify-gate.mjs`.

- `VerifyCheck`: `{name, command, exitCode, durationMs, passed, summary}`.
- `VerifyReceipt` (deeply frozen): `{headSha, baseSha, checkedAt, passed, reviewBeforeExecRequired, untrustedScriptEdits, checks}`.

| Operation | Input | Output | Calls |
|---|---|---|---|
| `detectBuildScriptEdits` | `changedFiles` (list of paths) | `{hasUntrustedScriptEdits, matchedFiles}` | None |
| `runVerifyGate` | `{worktreePath, baseRef?, expectedHeadSha, config?, pddBinPath?, reviewBeforeExecApproved?, execFn?, gitExec?, env?, now?, timeoutMs?, runPddTest?, runPddProve?}` | Promise of `VerifyReceipt` | `registerEnvSecrets`, `buildChildEnv`, `loadVerifyConfig`, `detectRepoTestCommand`, `isLintableStoryPath`, `redactOutbound` |
| `verifyReceiptMatchesHead` | `receipt`, `headSha` | `{valid, reason}` | None |
