# Changed-file ownership map

Own `src/core/changed-map.mjs`. Export `analyzeChangedMap`, `evaluateChangedMap`, `extractDiffSummary`, `reminderForModule`, `formatChangedMapText`, and `formatChangedMapJson`.

Map touched repository files (explicit paths, a Git `--from RANGE`, `--branch`, `--all`, or working-tree changes) to their owning `.prompt.md` contracts through [File owner lookup](file-owner.prompt.md), summarize unified diff line counts and changed top-level symbols across JS/TS, Python, Go, and Rust, report genuine unowned product source files without noisy non-product clutter, and perform instant offline structural checks with zero file writes and zero AI or network calls.

## Domain decisions

- **Strictly read-only offline core.** Inspect local Git metadata and working-tree files only. Spawn zero AI subprocesses, make zero network or interpreter calls, and never write `.pdd/sync/` sidecars, `.prompt.md` files, source headers, or `pdd-bindings.json`.
- **Scoped target selection (mutually exclusive modes).**
  - Explicit `files`: scope strictly to those repository-relative regular files. Reject combining `files` with `--from`, `--branch`, or `--all` (`exit 2`). Reuse the repository's working-tree Git status (`status`, `renamedFrom`, `untracked`) for queried files, discovered modules, and needed owning prompts (without inspecting unrelated dirty paths in the repository) so newly staged, intent-to-add, untracked, renamed, and 0-byte added files match `working-tree` scope (including full line additions and symbols on unborn repositories).
  - Range `from`: accept `<base>..<head>` or `<base>` (normalized to `<base>..HEAD`). Reject empty strings, length `> 256`, whitespace, ASCII control characters, `...`, multiple `..`, or any segment starting with `-` (`exit 2`) before calling Git. Resolve touched paths with `--literal-pathspecs`, `core.quotepath=false`, and `--no-ext-diff`.
  - Branch mode (`branch: true` / `--branch`): resolve the local default base ref (`origin/HEAD`, `origin/main`, `origin/master`, `main`, or `master`), compute `merge-base(defaultBranch, HEAD)..HEAD` merged with working-tree changes, and compute unified diff stats against that merge base.
  - Full-repo mode (`all: true` / `--all`): inspect all Git-tracked non-secret regular files merged with working-tree status (distinguishing unmodified tracked entries from working-tree changes) so every prompt-owned module is audited without silent skips.
  - Default working-tree mode: resolve modified, staged, renamed, deleted, and untracked non-ignored files from `git diff --name-status -z -M HEAD` merged with `git status --porcelain=v1 -z -uall` (falling back cleanly on unborn branches), ignoring `.pdd/**`. When working-tree has 0 touched files on a clean committed branch ahead of the default branch (`merge-base(defaultBranch, HEAD) !== HEAD`), automatically widen to `branch` (`scope.widened_from = "working-tree"`).
  - Outside a Git repository, exit `2`. Empty scope exits `0` with empty arrays and `ok: true`.
- **Security, secret isolation, binary probing, and fail-closed bindings.**
  - Reject paths starting with `-`, containing control characters or `\`, using `..` traversal, resolving outside the canonical Git root, or traversing symlinks (`lstat` + `O_NOFOLLOW`, `exit 2`).
  - Reject secret-looking paths (`isSecretPath` or `.env*`, `credentials*`, `.aws-credentials`) before reading them (`exit 2`); in `--all` mode skip non-canonical/secret paths safely, fail closed (`exit 2`) if a bound module in `pdd-bindings.json` is a symlink or non-regular entry, and record eligible unowned symlinks/non-regular entries as `symlink (skipped)` / `non-regular entry (skipped)` while filtering out non-product paths.
  - Fail closed (`exit 2`) if `pdd-bindings.json` exists and is a symlink, unreadable, exceeds the size limit, is invalid JSON, or fails the `pdd.bindings.v1` schema. The default Rust route allows up to 1 MiB, the same as runtime-client 2.1.0. The JS fallback (`PDD_USE_JS=1`) keeps 64 KiB. Also refuse symlinked `pdd-workspace.json` or `pdd.json` (`exit 2`).
  - Probe binary content with a bounded 8 KiB prefix read: reject explicit or owned binary files (`exit 2`) and report eligible unowned binary files under `unowned` with reason `binary file (skipped)`. Bound full text reads to 10 MiB.
- **Fixture/example exclusion before ownership scan.**
  - On non-explicit repo scans (`working-tree`, `from`, `branch`, `all`), skip `FIXTURE_EXAMPLE_DIR` (`fixtures/`, `examples/`) paths **before** calling `findOwners` (unless explicitly bound in `pdd-bindings.json`) so self-contained example or test-fixture files referencing fixture-local prompts (such as `test/fixtures/.../calc.py` referencing `prompts/calc.prompt.md`) never trigger false missing-prompt errors or abort repo-wide scans.
- **Owner mapping, prompt touches, and structural status classification.**
  - Delegate ownership lookup to `findOwners` (`pdd-bindings.json` and `Prompt:` / `Generated from` headers, treating both identically for comment-less languages).
  - In `--all` scope, and whenever `pdd-bindings.json` is touched in implicit scopes (`working-tree`, `from`, `branch`), audit every `pdd-bindings.json` module entry (failing closed with `exit 2` on non-canonical/secret/symlink/non-regular targets, and adding missing/committed-deleted bound targets with `status: 'deleted'`) so dangling or newly broken bindings never pass silently.
  - When a touched path is a `.prompt.md`, refuse active misplaced test prompts (`isTestPromptPath`, `exit 1`) and gather owned modules from bindings, `promptClaims`, and eligible non-secret production code files.
  - Refuse invalid or non-`.prompt.md` prompt paths, prompt-less `pdd-bindings.json` entries, and misplaced test prompt owners (`exit 1`), and refuse symlinked, binary, secret, or oversized (`> 10 MiB`) owning prompts (`exit 2`).
  - When a real code file references a missing or non-file owning `.prompt.md`, do NOT throw or abort the whole scan: report that module row as `status: 'prompt-missing'` (`prompt_sha256: null`, `certain: false`) so all other modules in the repository still appear and `--check` reports it cleanly in `drifted` with `exit 1`.
  - Extract `+added`/`-removed` line counts and changed top-level symbols across JS/TS, Python, Go, and Rust (`added`, `removed`, `updated`).
  - Track which owning prompts actually changed in the inspected scope (`changedPromptTargets`: touched/renamed prompts in `working-tree`, `from`, and `branch` scopes; working-tree-modified prompts in `all` scope; working-tree-touched or diff-touched queried/owning prompts in `files` scope). In `files` scope, also preserve working-tree Git status (staged-added, intent-to-add, untracked, renamed) for discovered modules when a touched prompt pulls in owned code files.
  - Classify each `(module, owner)` pair in strict precedence order:
    1. `deleted`: a bound module path is missing/deleted on disk while still bound in `pdd-bindings.json`.
    2. `prompt-missing`: the module exists on disk and its owning `.prompt.md` file is missing or unreadable on disk.
    3. `prompt-stale`: strictly when a leftover legacy `(sha256: ...)` / `sha256=` code header exists and its hash disagrees with the current prompt (`headerState === 'stale'`).
    4. `reconciled`: the code module changed in scope (`diff.added > 0 || diff.removed > 0 || renamedFrom || untracked || status === 'A'`) AND its owning prompt also changed in the same scope (`changedPromptTargets.has(owner)`).
    5. `changed`: the code module changed in scope AND its owning prompt did NOT change in scope. This is an informational advisory status (valid for pure code bugfixes or 2-PR prompt/code workflows), NEVER a hard `--check` failure.
    6. `prompt-changed`: the code module did NOT change in scope AND its owning prompt changed in scope (`changedPromptTargets.has(owner)`), with a valid hashless header, `pdd-bindings.json` binding, or non-stale legacy hash. This is an informational advisory status (valid when a prompt edit does not change behavior or in prompt-first PRs), NEVER a hard `--check` failure.
    7. `current`: valid modern hashless `// Prompt:` / `Generated from` headers (`headerState === 'none'`), matching legacy hashes (`headerState === 'current'`), and `pdd-bindings.json` entries (`headerRow === null && promptText !== null`) pointing to an existing prompt when neither the code module nor its owning prompt changed in scope. Never emit failing `unpinned`.

  | Condition (in precedence order) | Module `status` | `--check` | Reminder message (`reminderForModule`) |
  |---|---|---|---|
  | Bound module missing/deleted on disk | `deleted` | fail (`exit 1`) | `null` (added to `drifted`) |
  | Owning `.prompt.md` missing/unreadable on disk | `prompt-missing` | fail (`exit 1`) | `null` (added to `drifted`) |
  | Legacy `sha256` header disagrees (`headerState === 'stale'`) | `prompt-stale` | fail (`exit 1`) | `null` (added to `drifted`) |
  | `codeChanged && promptChanged` | `reconciled` | pass (`exit 0`) | `null` |
  | `codeChanged && !promptChanged` | `changed` | pass (`exit 0`) | `Verify <owner> still matches <path> (OK for pure bugfixes or split prompt/code PRs).` |
  | `!codeChanged && promptChanged` | `prompt-changed` | pass (`exit 0`) | `<owner> changed; regenerate or verify <path> (OK when the edit does not change behavior).` |
  | `!codeChanged && !promptChanged` | `current` | pass (`exit 0`) | `null` |

  - Aggregate each prompt group's `status` by precedence `prompt-missing` > `prompt-stale` > `deleted` > `changed` > `prompt-changed` > `reconciled` > `current`, and include `prompt_changed: boolean`.
  - Keep `reminderForModule({ path, owner, status })` in `src/core/changed-map.mjs` as the single source of truth for advisory reminders.
- **Clean `unowned` filtering.**
  - In implicit scopes (`working-tree`, `from`, `branch`, `all`), exclude intentionally non-prompt-owned files from `unowned`: test files (`isTestOwnedPath`), `docs/**` / `doc/**`, `user_stories/**`, `prompts/**`, `fixtures/**`, `examples/**`, `.github/**`, `.pdd/**`, dotfiles and files inside dot-directories (such as `.local/config`), `pdd*.json`, `package*.json`, manifests/lockfiles/build configs (`Makefile`, `Dockerfile`, `tsconfig*.json`, etc.), non-code doc/data/config/asset extensions, paths excluded by `pdd-workspace.json` (`allowed_paths`), and configured ignore globs in `pdd.json` (`ignore`, `workspace.ignore`, `update.ignore`).
  - Still report genuine unowned product source code files (for example `src/legacy.py`) and eligible unowned binary files, and in explicit `files` scope report queried unowned files directly.
  - Keep `scope.files` listing all touched paths in scope so `pdd status --changed` remains accurate.
- **Offline `--check` evaluation (`evaluateChangedMap`).**
  - Forward `{ cwd, files, from, all, branch, check }`.
  - In default working-tree `--check` mode (`check: true`, no `files`/`--from`/`--all`/`--branch`), whenever `modules.length === 0 && prompts.length === 0` (regardless of whether `scope.files` contains untracked non-module files such as `.local/config`), automatically widen to `all: true` (`scope.widened_from = "working-tree"`) and propagate any widening error (`exit 1` / `exit 2`) fail-closed instead of swallowing it.
  - Populate `drifted` ONLY with objectively broken/stale module entries (`status === 'prompt-missing' || status === 'prompt-stale' || status === 'deleted'`). Populate `reminders` from `reminderForModule(mod)` for advisory code-only (`status === 'changed'`) and prompt-only (`status === 'prompt-changed'`) entries, and include those messages in per-prompt `instructions` and human text `reminder:` lines.
  - In `--check` mode, return `ok: false, exitCode: 1` ONLY when `drifted.length > 0` (or on structural ownership errors such as invalid prompt path or misplaced test prompt); return `ok: true, exitCode: 0` for valid hashless/binding `current`, co-changed `reconciled`, code-only `changed`, and prompt-only `prompt-changed` reminders.
  - In non-`--check` (`plan`) mode, return `ok: true, exitCode: 0` with zero writes while still exposing `drifted` and `reminders` in the report.

## Public contract

- `analyzeChangedMap({ cwd, files, from, all, branch }, ports) -> { ok, exitCode, error, root, report }` (`schema_version: "pdd.changed-map.v1"`, `report: { schema_version, ok, scope, prompts, modules, unowned }`)
- `evaluateChangedMap({ cwd, files, from, all, branch, check }, ports) -> { ok, exitCode, error, root, report }` (`schema_version: "pdd.changed-map.v1"`, `report: { schema_version, ok, mode, scope, prompts, modules, unowned, drifted, reminders }`)
- `extractDiffSummary(diffText) -> { added, removed, changed_symbols }`
- `reminderForModule({ path, owner, status }) -> string | null`
- `formatChangedMapText(report, heading?) -> string`
- `formatChangedMapJson(report) -> string`

## Dependencies

- [File owner lookup](file-owner.prompt.md): `findOwners`, `headerEntries`, `headerHashState`, `isTestOwnedPath`, `isTestPromptPath`, `promptClaims`, and `promptHeaderHash`.
- Layer-0 shared primitives: `src/shared/git-context.mjs` (`gitFiles`), `src/shared/safe-read.mjs` (`isSecretPath`), and `src/shared/workspace-policy.mjs` (`allowsRuntimePath`).
- Layer-1 core helpers: `src/core/lint/diagnostics.mjs` (`resolveDefaultBaseRef`) and `src/shared/glob-match.mjs` (`compileGlobMatcher`).
