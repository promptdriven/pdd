# Autopilot external verification gate

Own `src/autopilot/verify-gate.mjs`. It runs external exact-SHA verification
outside the builder session, detects untrusted build or test script edits before
executing repository code, invokes the repository's own `bin/pdd.mjs` binary and
shell-free test commands under an allowlisted environment, re-checks `HEAD` for
post-run drift, and returns deeply frozen, redacted receipts verified strictly
against an expected commit SHA.

## Domain decisions

- **Build and test script edit detection (`detectBuildScriptEdits`).** Fails
  closed on non-array input, non-string entries, empty paths, control bytes,
  git-quoted escapes (`"`), absolute or UNC paths, Windows drive prefixes,
  raw `..` segments before normalization, or any `.git` path segment. Normalizes
  `\` to `/`, strips leading `./` and duplicate slashes, and when an entry
  contains `\`, also evaluates a slash-collapsed raw-backslash POSIX candidate
  (keeping literal `\`) against globs so POSIX filenames with literal `\` (such
  as `test/setup.a\b.mjs` or `vitest.config.a\b.mjs`) cannot bypass
  review-before-exec while innocent `src\app.mjs` stays safe. Matches lowercased
  paths against exported frozen `UNTRUSTED_SCRIPT_GLOBS` covering build, manifest,
  test-runner, linter, hook, CI, PDD control (`pdd.json`, `WORKFLOW.md`,
  `.pdd/autopilot/**`), polyglot manifests (including `**/gemfile`,
  `**/package.swift`, `**/gradlew`, `**/run-test.rb`, `**/ctesttestfile.cmake`),
  monorepo scripts/tools (`**/scripts/**`, `**/tools/**`), and root or
  monorepo-nested test-helper/setup/preload/hook globs using a dotfile-safe,
  case-insensitive wrapper over `path.posix.matchesGlob` (covering hidden shell
  scripts such as `.evil.sh` and exact directory segments). Standard `src/**`,
  `test/*.test.*`, `prompts/**`, `user_stories/**`, `docs/**`, and `fixtures/**`
  files do not trigger holds.
- **Strict preflight and review-before-exec ordering (`runVerifyGate`).**
  Registers host secrets via `registerEnvSecrets` and validates `worktreePath`
  (normalizing via `path.resolve` so trailing slashes cannot bypass symlink
  rejection, and under default `execFile`, refusing non-directories), optional
  plain-object `config`, optional function `gitExec`, strict `baseRef` (stripped
  to one `origin/<branch>` form without metacharacters), 40-hex
  `expectedHeadSha`, valid `now`, and absolute `pddBinPath` (defaulting to the
  repo's `../../bin/pdd.mjs`, never bare PATH `pdd`) before spawning any
  subprocess. Inspects `join(resolve(worktreePath), '.git')` via `lstatSync`
  whenever `worktreePath` is an existing directory, failing closed immediately
  (`preflight-worktree`, zero subprocesses) if `.git` is a symlink or unreadable;
  otherwise marks `hasRealGit` when `.git` is a regular directory or file and
  runs the five git preflight and post-flight steps via
  `opts.gitExec ?? (hasRealGit ? defaultExecFn : execImpl)` while running `pdd`
  and repository test commands via `opts.execFn ?? defaultExecFn`. Runs git
  preflight in strict order with
  `GIT_TERMINAL_PROMPT=0` and `buildChildEnv`: `git status --porcelain` (any
  tracked or untracked output fails closed), `git rev-parse --verify HEAD` (must
  match `expectedHeadSha`), `git rev-parse --verify
  origin/<base>`, and `git diff --no-renames --name-only -z origin/<base>...HEAD`
  (preserving source paths on renamed files and reading raw NUL-delimited
  unquoted paths with `\r?\n` fallback for line-delimited mocks, while
  `detectBuildScriptEdits` keeps rejecting `"` fail-closed). Runs
  `detectBuildScriptEdits` immediately after diffing: if untrusted edits exist
  and `reviewBeforeExecApproved !== true` (strict boolean), returns a frozen
  fail-closed receipt (`passed: false`, `reviewBeforeExecRequired: true`) with
  zero `pdd` or repository test invocations.
- **Shell-free verification and post-run drift lock.** On real Git worktrees, checks for shadow binaries via `detectShadowBinaries` from `src/core/gate/prove-guards.mjs` (recording a failed `shadow-binaries` check and refusing repository test execution if any tracked/untracked/on-disk shadow binary is present). Executes `pdd lint
  --diff origin/<base>`, conditional `pdd test` (when `runPddTest === true`, or
  `runPddTest !== false` with changed Stories via `isLintableStoryPath`,
  `stories/*.md`, or candidate runtime scenario JSON classified by shared
  `isCandidateScenarioJsonPath` in `src/shared/test-paths.mjs` and—when
  `hasRealGit` is true on a real worktree—verified as a PDD scenario via
  bounded safe `isPddScenarioJsonFile`), conditional
  `pdd prove --base origin/<base>` (appending `--focused` when merge-base
  `pdd.json` defines `verify.paths[]` recipes; only exit `0` passes; runs when
  `runPddProve === true`, or when `runPddProve !== false` and either
  `!hasRealGit` or `loadVerifyConfig(worktreePath, { gitRef: trustedBaseRef }).loadStatus !== 'absent'`,
  skipping cleanly on real non-PDD repos lacking a trusted `verify` config
  while still failing closed on `ok`/`invalid`/`unreadable` configs), and
  `repo-tests` from explicit `config.verify_command` or (when no explicit
  `verify_command` is set and `pdd-prove` did not already run on a real git
  repo with trusted `verify` config) `detectRepoTestCommand(worktreePath, { env: childEnv })` via
  `shell: false` and allowlisted `buildChildEnv`. When merge-base trusted
  `pdd.json` (or injected plain-object `opts.verifyConfig`, never a disk path
  string) is `invalid` or `unreadable`, fails closed with a `verify-config`
  check. When it defines `verify.external[]` or `verify.perf[]`, matches recipes
  against `changedFiles` via `matchExternalChecks`/`matchPerfChecks`, probes
  required `needs[]` host capabilities fail-closed via `detectHostCapabilities`
  (passing host `env` and optional `opts.capabilities` while keeping `childEnv`
  strictly for spawned subprocesses) and `matchCapabilities`, and parses every
  `run` command through `parseSafeCommand`: each matched `verify.external[]`
  runs under `shell: false` and `childEnv` as `external:<id>`; matched
  `verify.perf[]` runs `samples` iterations on BOTH a disposable detached base
  worktree at `baseSha` (created under `tmpdir()`, optionally symlinking
  unchanged `node_modules` only when neither manifests/lockfiles nor
  `node_modules/**` changed, verifying symlink before unlink and pruning stale
  worktree metadata unconditionally in `finally`; injectable via validated
  `opts.baseWorktreePath` that fails closed when invalid) and the HEAD worktree,
  extracting each metric via `extractPerfMetric` and enforcing
  `evaluatePerfBudget` as `perf:<id>` (preserving sample exit codes and catching
  latency/size regressions before merge). Rejects unquoted shell metacharacters, backticks, `$(`/`${`, unclosed
  quotes, control bytes, or disallowed inline `KEY=VAL` prefixes (allowing only
  safe test-runner env keys such as `PYTHONPATH`, `NODE_ENV`, `CI`, `TZ`,
  `LANG`, `GOFLAGS`, `RUST_BACKTRACE`, `CARGO_TERM_COLOR`) without executing.
  Never coerces `null` exit codes, timeouts, signals, or errors to `0`.
  Re-verifies `git rev-parse --verify HEAD` after all checks to catch HEAD
  drift, redacts all check summaries via `redactOutbound` (`summarizeOutput`
  keeps the last redacted non-empty line capped at 500 chars on passing checks,
  and up to the last 12 redacted non-empty lines from stdout/stderr capped at
  1,500 chars on failed checks so repair rounds see which test failed), and
  deeply freezes receipts.
- **Exact-SHA receipt verification (`verifyReceiptMatchesHead`).** Uses
  `Object.hasOwn` checks throughout. Requires a 40-hex `headSha`, plain-object
  `receipt`, own 40-hex `receipt.headSha`, `passed === true`, matching
  lowercased SHAs, and `reviewBeforeExecRequired` either `false` or omitted
  (`undefined`; rejecting `true` or non-boolean values). When optional fields
  are present, strictly validates `checks` as an array (empty `[]` permitted;
  rejects non-arrays and any malformed or failing check entry, requiring plain
  objects with non-empty `name`, boolean `passed !== false` when defined, and
  `exitCode === 0` when defined), 40-hex `baseSha` (if non-null), parseable ISO
  `checkedAt`, and string-array `untrustedScriptEdits`.

| Stage | Guard / invariant | Failure outcome |
|---|---|---|
| Input preflight | Valid worktree, `baseRef`, 40-hex SHA, absolute `pddBinPath` | Frozen failed receipt; zero subprocesses spawned |
| Git preflight | Clean porcelain status, exact `HEAD` SHA, valid `origin/<base>` | Short-circuits immediately; zero `pdd`/test runs |
| Review-before-exec | `detectBuildScriptEdits` before any `pdd` or repo test | `reviewBeforeExecRequired: true`, `passed: false` |
| External checks | `shell: false`, allowlisted env, safe `verify_command`, exit `0` | Failed check with redacted summary; `passed: false` |
| Post-run lock | Re-verify `HEAD` SHA equals preflight `HEAD` SHA | `git-head-post` fails; receipt `passed: false` |
| Receipt check | Own-property 40-hex SHA match, `passed: true`, valid checks | `{ valid: false, reason }` fail-closed result |

## Public contract

- `UNTRUSTED_SCRIPT_GLOBS` — frozen string array of canonical build/test script globs requiring review-before-exec.
- Check entry (`VerifyCheck`): `{ name: string, command: string, exitCode: number|null, durationMs: number, passed: boolean, summary: string }`.
- Receipt (`VerifyReceipt`): deeply frozen `{ headSha: string|null, baseSha: string|null, checkedAt: string, passed: boolean, reviewBeforeExecRequired: boolean, untrustedScriptEdits: string[], checks: VerifyCheck[] }`.
- `detectBuildScriptEdits(changedFiles) -> { hasUntrustedScriptEdits: boolean, matchedFiles: string[] }`
- `runVerifyGate({ worktreePath, baseRef?, expectedHeadSha, config?, pddBinPath?, reviewBeforeExecApproved?, execFn?, gitExec?, env?, now?, timeoutMs?, runPddTest?, runPddProve?, verifyConfig?, capabilities?, baseWorktreePath? }) -> Promise<VerifyReceipt>`
- `verifyReceiptMatchesHead(receipt, headSha) -> { valid: boolean, reason: string }`

In the native verify gate, child checks can use Git’s local `file` transport so suites with bare repository fixtures can run. The inherited environment blocks network Git transports as a best-effort guard.

## Dependencies

- Node built-ins: `node:child_process`, `node:fs`, `node:path`, `node:url`.
- [Autopilot outbound secret redaction](./secret-redaction.prompt.md)
- [Autopilot workspace runner and child execution boundary](./workspace-runner.prompt.md)
- [Unified stateless proof and feature map verification](../cli/prove.prompt.md)
- [Story quality lint](../cli/story-lint.prompt.md)
