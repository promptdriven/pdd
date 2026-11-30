# Changed-file ownership map

Map touched repository files across explicit paths, Git ranges, branches, full-repo audits, or working-tree changes to their owning `.prompt.md` contracts and summarize diff line counts and changed top-level symbols. Perform instant offline structural ownership checks and emit advisory reminders without modifying repository files or calling AI or the network.

## Dependencies

- [File owner lookup](file-owner.prompt.md): `findOwners`, `headerEntries`, `headerHashState`, `isTestOwnedPath`, `isTestPromptPath`, `promptClaims`, `promptHeaderHash`.
- Layer-0 shared primitives: `src/shared/git-context.mjs` (`gitFiles`), `src/shared/safe-read.mjs` (`isSecretPath`), `src/shared/workspace-policy.mjs` (`allowsRuntimePath`), `src/shared/glob-match.mjs` (`compileGlobMatcher`).
- Layer-1 core helpers: `src/core/lint/diagnostics.mjs` (`resolveDefaultBaseRef`).

## Domain decisions

### Offline read-only invariant

- Inspect local Git metadata and working-tree files only.
- Spawn zero AI subprocesses, make zero network or interpreter calls, and never write `.pdd/sync/` sidecars, `.prompt.md` files, source headers, or `pdd-bindings.json`.

### Scoped target selection

Target modes are mutually exclusive; combining explicit `files` with `--from`, `--branch`, or `--all` fails with `exit 2`. Outside a Git repository exits `2`; an empty scope exits `0` with empty arrays and `ok: true`.

| Mode | Trigger | Scope resolution |
|---|---|---|
| `files` | Explicit `files` | Repository-relative regular files only; reuse working-tree Git status (`status`, `renamedFrom`, `untracked`) for queried files, discovered modules, and needed owning prompts without inspecting unrelated dirty paths, matching `working-tree` scope on staged, intent-to-add, untracked, renamed, 0-byte added, and unborn-repo files |
| `from` | `from` / `--from RANGE` | Accept `<base>..<head>` or `<base>` (normalized to `<base>..HEAD`); reject empty, length `> 256`, whitespace, ASCII control chars, `...`, multiple `..`, or segments starting with `-` (`exit 2`) before calling Git; resolve with `--literal-pathspecs`, `core.quotepath=false`, `--no-ext-diff` |
| `branch` | `branch: true` / `--branch` | Resolve local default base ref (`origin/HEAD`, `origin/main`, `origin/master`, `main`, or `master`), compute `merge-base(defaultBranch, HEAD)..HEAD` merged with working-tree changes, and diff stats against that merge base |
| `all` | `all: true` / `--all` | All Git-tracked non-secret regular files merged with working-tree status, distinguishing unmodified tracked entries from working-tree changes so every prompt-owned module is audited |
| `working-tree` | Default | Modified, staged, renamed, deleted, and untracked non-ignored files from `git diff --name-status -z -M HEAD` merged with `git status --porcelain=v1 -z -uall` (clean fallback on unborn branches), ignoring `.pdd/**` |

- Auto-widening in default `working-tree` mode: when 0 files are touched on a clean committed branch ahead of the default branch (merge-base differs from `HEAD`), automatically widen to `branch` with `scope.widened_from = "working-tree"`.

### Security, secret isolation, binary probing, and fail-closed bindings

- Reject paths starting with `-`, containing control characters or `\`, using `..` traversal, resolving outside the canonical Git root, or traversing symlinks (`lstat` with `O_NOFOLLOW`) with `exit 2`.
- Reject secret-looking paths (`isSecretPath`, `.env*`, `credentials*`, `.aws-credentials`) before reading (`exit 2`).
- In `--all` mode, skip non-canonical and secret paths safely, fail closed (`exit 2`) if a bound module in `pdd-bindings.json` is a symlink or non-regular entry, and record eligible unowned symlinks or non-regular entries as `symlink (skipped)` or `non-regular entry (skipped)` while filtering non-product paths.
- Fail closed (`exit 2`) if `pdd-bindings.json` exists and is a symlink, unreadable, exceeds 64 KiB, is invalid JSON, or fails `pdd.bindings.v1` schema. Refuse symlinked `pdd-workspace.json` or `pdd.json` (`exit 2`).
- Probe binary content with a bounded 8 KiB prefix read: reject explicit or owned binary files (`exit 2`) and report eligible unowned binaries under `unowned` as `binary file (skipped)`. Bound full text reads to 10 MiB.

### Owner mapping and status classification

```mermaid
flowchart TD
  A["Inspect module and owning prompt"] --> B{"Bound target missing on disk?"}
  B -->|Yes| S1["Fail check for missing bound target"]
  B -->|No| C{"Legacy header hash disagrees?"}
  C -->|Yes| S2["Fail check for stale legacy hash"]
  C -->|No| D{"Code and prompt both changed?"}
  D -->|Yes| S3["Pass as reconciled change"]
  D -->|No| E{"Only code or only prompt changed?"}
  E -->|Yes| S4["Pass with advisory reminder"]
  E -->|No| S5["Pass with no changes"]
```

- Delegate ownership lookup to `findOwners` (`pdd-bindings.json` and `Prompt:` / `Generated from` headers, treated identically for comment-less languages).
- In `--all` scope, and whenever `pdd-bindings.json` is touched in implicit scopes (`working-tree`, `from`, `branch`), audit every `pdd-bindings.json` module entry: fail closed (`exit 2`) on non-canonical, secret, symlink, or non-regular targets, and include missing or committed-deleted bound targets with `status: 'deleted'`.
- When a touched path is a `.prompt.md`, refuse active misplaced test prompts (`isTestPromptPath`, `exit 1`) and gather owned modules from bindings, `promptClaims`, and eligible non-secret production code files.
- Refuse missing or unreadable owning prompts for active modules, invalid or non-`.prompt.md` prompt paths, prompt-less `pdd-bindings.json` entries, and misplaced test prompt owners (`exit 1`).
- Extract `+added`/`-removed` line counts and changed top-level symbols (`added`, `removed`, `updated`) across JS/TS, Python, Go, and Rust.
- Track `changedPromptTargets`: touched or renamed prompts in `working-tree`, `from`, and `branch`; working-tree-modified prompts in `all`; working-tree-touched or diff-touched queried or owning prompts in `files`.
  - In `files` scope, preserve working-tree Git status (staged-added, intent-to-add, untracked, renamed) for discovered modules pulled in by a touched prompt.
- A code module counts as changed in scope when `diff.added > 0`, `diff.removed > 0`, `renamedFrom` is set, `untracked` is `true`, or `status` is `'A'`. A prompt counts as changed when `owner` is in `changedPromptTargets`. Never emit failing `unpinned`.

| Precedence & condition | Module `status` | `--check` | Reminder (`reminderForModule`) |
|---|---|---|---|
| 1. Bound module missing/deleted on disk while still in `pdd-bindings.json` | `deleted` | Fail (`exit 1`) | `null` (added to `drifted`) |
| 2. Leftover legacy `(sha256: ...)` / `sha256=` header disagrees (`headerState` is `'stale'`) | `prompt-stale` | Fail (`exit 1`) | `null` (added to `drifted`) |
| 3. Code changed and owning prompt changed | `reconciled` | Pass (`exit 0`) | `null` |
| 4. Code changed and owning prompt did not change (advisory, valid for pure bugfixes or split PRs) | `changed` | Pass (`exit 0`) | `Verify <owner> still matches <path> (OK for pure bugfixes or split prompt/code PRs).` |
| 5. Code did not change and owning prompt changed, with valid hashless header, binding, or non-stale legacy hash (advisory) | `prompt-changed` | Pass (`exit 0`) | `<owner> changed; regenerate or verify <path> (OK when the edit does not change behavior).` |
| 6. Neither changed, with valid hashless header (`headerState` is `'none'`), matching legacy hash (`'current'`), or binding (`headerRow` is `null` and `promptText` is non-null) | `current` | Pass (`exit 0`) | `null` |

- Aggregate each prompt group's `status` by precedence `prompt-stale` > `deleted` > `changed` > `prompt-changed` > `reconciled` > `current`, including `prompt_changed: boolean`.
- `reminderForModule({ path, owner, status })` in `src/core/changed-map.mjs` is the single source of truth for advisory reminders, shared by `formatChangedMapText` and `src/update-sync.mjs`.

### Unowned file filtering

- In implicit scopes (`working-tree`, `from`, `branch`, `all`), exclude intentionally non-prompt-owned files from `unowned`:
  - Test files (`isTestOwnedPath`), `docs/**`, `doc/**`, `user_stories/**`, `prompts/**`, `fixtures/**`, `examples/**`, `.github/**`, `.pdd/**`, and dotfiles or files inside dot-directories (e.g., `.local/config`).
  - `pdd*.json`, `package*.json`, manifests, lockfiles, build configs (`Makefile`, `Dockerfile`, `tsconfig*.json`, etc.), non-code doc/data/config/asset extensions, paths excluded by `pdd-workspace.json` (`allowed_paths`), and `pdd.json` ignore globs (`ignore`, `workspace.ignore`, `update.ignore`).
- Still report genuine unowned product source files (such as `src/legacy.py`) and eligible unowned binaries; in explicit `files` scope, report queried unowned files directly.
- Keep `scope.files` listing all touched paths in scope so `pdd status --changed` stays unaffected.

### Compatibility wrapper and check mode (`src/update-sync.mjs`)

- Forward `{ cwd, files, from, all, branch, check, write }`.
- Refuse `--write` (`write: true`) or `--check --write` with `exit 2`, zero writes, and a 4-part diagnostic naming location, read-only invariant, fix, and rerun command.
- In default working-tree `--check` mode (`check: true` without `files`, `--from`, `--all`, or `--branch`), when `modules` and `prompts` are both empty (even if `scope.files` has untracked non-module files such as `.local/config`), widen automatically to `all: true` (`scope.widened_from = "working-tree"`).
  - Propagate any widening error (`exit 1` or `exit 2`) fail-closed instead of swallowing it.
- Populate `drifted` ONLY with `prompt-stale` or `deleted` module entries. Populate `reminders` via `reminderForModule` for advisory `changed` and `prompt-changed` entries, and surface them in per-prompt `instructions` and human text `reminder:` lines.
- In `--check` mode, return `ok: false` and `exitCode: 1` ONLY when `drifted` is non-empty or on structural ownership errors; return `ok: true` and `exitCode: 0` for `current`, `reconciled`, `changed`, and `prompt-changed`.
- In plan mode (`check: false`, `write: false`), return `schema_version: "pdd.update-sync.v1"`, `ok: true`, `exitCode: 0`, `updated: []`, and zero writes.

## Operations

Modules: `src/core/changed-map.mjs` and compatibility wrapper `src/update-sync.mjs`

| Operation | Module | Input | Output | Calls | Errors |
|---|---|---|---|---|---|
| `analyzeChangedMap` | `src/core/changed-map.mjs` | `{ cwd, files?, from?, all?, branch? }`, `ports?` | `{ ok, exitCode, error, root, report }` (`schema_version: "pdd.changed-map.v1"`, `report`: `{ schema_version, ok, scope, prompts, modules, unowned }`) | `findOwners`, `headerEntries`, `headerHashState`, `isTestOwnedPath`, `isTestPromptPath`, `promptClaims`, `promptHeaderHash` | Exit `1`, Exit `2` |
| `extractDiffSummary` | `src/core/changed-map.mjs` (re-exported by `src/update-sync.mjs`) | `diffText` (string) | `{ added, removed, changed_symbols }` | — | None |
| `reminderForModule` | `src/core/changed-map.mjs` | `{ path, owner, status }` | `string` or `null` | — | None |
| `formatChangedMapText` | `src/core/changed-map.mjs` | `report`, `heading?` | `string` | `reminderForModule` | None |
| `formatChangedMapJson` | `src/core/changed-map.mjs` | `report` | `string` | — | None |
| `analyzeUpdate` | `src/update-sync.mjs` | `{ cwd, files?, from?, all?, branch?, check?, write? }`, `ports?` | `{ ok, exitCode, error, root, report }` (`schema_version: "pdd.update-sync.v1"`, `report`: `{ schema_version, ok, mode, scope, prompts, modules, unowned, drifted, reminders, updated }`) | `analyzeChangedMap`, `reminderForModule` | Exit `1`, Exit `2` |
| `runUpdate` | `src/update-sync.mjs` | `{ cwd, files?, from?, all?, branch?, check?, write?, json? }`, `streamsAndPorts?` | `exitCode` (`0`, `1`, or `2`) | `analyzeUpdate`, `formatUpdateText`, `formatUpdateJson` | Exit `1`, Exit `2` |
| `formatUpdateText` | `src/update-sync.mjs` | `report` | `string` | — | None |
| `formatUpdateJson` | `src/update-sync.mjs` | `report` | `string` | — | None |
