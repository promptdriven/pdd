# Offline repository status, files inventory, and changed-code inspection

Own `src/core/status.mjs`. Export `inspectStatus({ cwd, paths, files, changed, from, branch, all, check }, ports)` and `runStatus({ cwd, paths, files, changed, from, branch, all, check, json }, ports)`.

Provide a fast, 100% offline, zero-AI overview merging PDD inventory (`prompts`, `stories`, `tests`, `orphans`), file ownership (`findOwners`), repository init block state (`has_pdd_block`), `pdd.json` verify paths (`verify.test`, `verify.paths[]`), repository file listing (`--files [--all]`), and read-only changed-code-vs-prompt inspection (`--changed [--from RANGE] [--branch] [--all] [--check]`).

## Domain decisions

- **Offline & read-only:** never touch network, tokens, AI models, or repository files. Never call `preflight()`.
- **Project root resolution:** inside Git, resolve the canonical Git repository root via Layer-0 `resolveRepoRoot(cwd)`. Outside Git, use the canonical current directory as the project root so the overview, `--files`, and explicit-path inventory keep working in a plain project folder. Changed-code mode still needs Git history: outside Git, write `pdd status needs a Git repository.\nFix: run it inside your project, or run \`git init\`.` to stderr and return exit code `2` for `--changed`, `--from`, `--branch`, or `--check`.
- **Mode & option validation (fail closed, exit `2`):**
  - Passing `--from`, `--branch`, or `--check` implies `--changed`.
  - Reject combining `--files` with `--changed`, `--from`, `--branch`, `--check`, or explicit file paths (`exit 2`).
  - Reject `--all` when neither `--files` nor `--changed` (explicit or implied) is active (`exit 2`).
  - In overview mode (neither `--files` nor `--changed`), resolve explicit `paths` relative to `cwd` and reject paths escaping the repository with exit code `2`.
- **Overview mode (`pdd status [PATH...] [--json]`):**
  - Calm `Repo init` line: when `has_pdd_block` is `true`, print `Repo init: ready (<instruction_file>)`; when `false`, print `Repo init: optional (run pdd init to add the 4-line PDD block)`.
  - `Verify paths (pdd.json):` line: safely read root `pdd.json` with `readBoundedUtf8` (`noFollow: true`) via `loadVerifyConfig`. Parse optional `verify.test` and `verify.paths[]` (`id`, `name`, `when`, `run`, `needs`) and match queried/changed paths against `when` globs. Print `Verify paths (pdd.json): N path(s)...` only when `verify.paths.length > 0`, `verify.test` is set, or `verify.errors` is non-empty; hide that line completely when `verify.paths.length === 0` and no `verify.test` is set (and no config errors).
  - Instruction block detection: report `has_pdd_block` (`true` when repo-root `CLAUDE.md` or `AGENTS.md` — including an in-repo symlink such as `CLAUDE.md -> AGENTS.md` resolving to a regular file inside `root` — contains both `<!-- pdd:start -->` and `<!-- pdd:end -->`) and `instruction_file`.
  - Discovery warnings visibility: `pdd status` collects only project discovery warnings (never full offline lint warnings). In `pdd.status.v1` JSON, expose the full `discovery_warnings` string array and `counts.discovery_warnings` alongside the backward-compatible `counts.warnings` alias (both equal to `discovery_warnings.len()`). In human overview output, when `discovery_warnings` is non-empty, print `Discovery warnings (N):`, up to 20 warning lines (plus `... +M more (run pdd status --json for all N discovery warnings)` when `N > 20`), and `(run pdd lint for full prompt/Story warnings)`; omit this section when `N === 0`.
- **Files listing mode (`pdd status --files [--all] [--json]`):**
  - Discover `prompts`, `stories`, `tests`, and `orphans` via `findTests({ root, excludeFixtureProjects: true })` ONLY — zero `preflight()` calls.
  - In text mode, print sections for `Prompts (N)`, `Stories (N)`, `Tests (N)`, and (only when `orphans.length > 0`) `Orphans (N)`.
  - For each non-empty section: when `all === true` or `items.length <= 20`, list every repo-relative path; when `!all && items.length > 20`, group by parent folder with counts (for example `prompts/cli/ (58)`, using `./` for repo-root files) sorted alphabetically by folder, followed by the 1-line note `(run pdd status --files --all or --json for all N paths)`.
- **Changed-code mode (`pdd status --changed [PATH...] [--from RANGE] [--branch] [--all] [--check] [--json]`):**
  - Delegate directly to [Changed-file ownership map](changed-map.prompt.md) `evaluateChangedMap({ cwd, files: paths, from, all, branch, check }, ports)` (preserving all security, secret, symlink, binary, range, branch-widening, `--check` widening, fixture-skipping, and `prompt-missing` drift reporting rules).
  - Keep `pdd.status.v1` JSON backward-compatible: retain all overview fields (`schema_version`, `root`, `instruction_file`, `has_pdd_block`, `counts`, `prompts`, `stories`, `tests`, `orphans`, `verify`, `files`), include `changed` (string array from `changed_map.scope.files`), add `changed_map` (the evaluated `pdd.changed-map.v1` report), and when `check: true` add `check: { ok, exit_code, drifted, reminders }`.
  - In text mode, print the compact status header (plus `Touched verify paths:` when matched) followed by `formatChangedMapText(view.changed_map, heading)`.
  - Return exit code `1` when `check: true` and `changed_map.drifted.length > 0`, `0` otherwise (or the error exit code `1`/`2` on structural or input refusal).
- **EPIPE safety:** guard stdout against `EPIPE` (both synchronous throws and async stream errors) and exit `0` with empty stderr when stdout closes early (for example `pdd status --files --all | head -1` or `pdd status --changed | head -1`).

## Public contract

- `inspectStatus({ cwd, paths, files, changed, from, branch, all, check }, ports) -> Promise<StatusView>` (`schema_version: 'pdd.status.v1'`, attaching non-enumerable or explicit `exitCode` / throwing with `exitCode` on input/git errors)
- `runStatus({ cwd, paths, files, changed, from, branch, all, check, json }, ports) -> Promise<number>` (`0` on success, `1` on `--check` drift or structural error, `2` outside Git for changed-code mode or on invalid flags/paths)

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- [Changed-file ownership map](changed-map.prompt.md): `evaluateChangedMap` and `formatChangedMapText`.
- [File owner lookup](file-owner.prompt.md): `findOwners`.
- Layer-0 `src/shared/git-context.mjs` and `src/shared/safe-read.mjs`; Layer-1 `src/runtime-seam.mjs` (`runtimePreflightSlice`) and `src/core/verify-paths.mjs`.
