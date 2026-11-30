# Offline repository status and Feature Map overview (`pdd-core status`)

Own `crates/pdd-core/src/core/status.rs`. Export `inspectStatus` and `runStatus` to deliver a fast, 100% offline, read-only repository summary combining PDD inventory (`prompts`, `stories`, `tests`, `orphans`), init-block readiness (`CLAUDE.md` / `AGENTS.md`), file ownership, and the `pdd.json` Feature Map (`verify.test`, `verify.paths[]`, `verify.matched`).

## Domain decisions

- **Strictly offline & read-only:** never modify repository files, never access network services, and never invoke AI models.
- **Git root & path validation (before any inventory read):**
  - Resolve canonical Git root via `repo.resolveRoot`. When outside a Git repository (`null`), write `"pdd status works inside a Git repository.\n"` to stderr and return exit code `2` with zero discovery calls.
  - Validate every explicit `PATH` via `resolve_user_path`. Any non-canonical or escaping path immediately writes `"<typed> is not a file path inside this repository.\n"` to stderr and returns exit code `2` with zero discovery calls.
- **`--changed` detection union:**
  - When `changed` is `true`, collect repository-relative canonical paths via `git.changedFiles` (natively the sorted deduplicated union of: (1) `git status --porcelain -z --untracked-files=all`, skipping the second rename/copy token when status starts with `R`/`C`; (2) `git diff --name-only -z HEAD`; and (3) automatic branch-diff widening `git diff --name-only -z <mergeBase>...HEAD` when `resolve_default_base_ref` resolves a local base ref whose `merge-base(HEAD, baseRef)` differs from `HEAD`).
  - Merge `changed` paths with any explicit `paths` into sorted deduplicated `target_paths`.
- **Instruction block detection (`CLAUDE.md` then `AGENTS.md`):**
  - Inspect repo-root `CLAUDE.md` first, then `AGENTS.md`, stopping at the first existing entry via `fs.readInstruction` (natively regular file or in-repo symlink canonicalizing strictly inside repo root, bounded to `262,144` bytes).
  - `has_pdd_block` is `true` **only** when the file contains **exactly one** line `<!-- pdd:start -->` strictly before **exactly one** line `<!-- pdd:end -->`. Unreadable, escaping, non-regular, or unbalanced files return `{ instruction_file: name, has_pdd_block: false }`. If neither file exists, return `{ instruction_file: null, has_pdd_block: false }`.
- **Feature Map (`pdd.json` `verify`):**
  - Read repo-root `pdd.json` safely (`noFollow` symlink check) via `verify.loadConfig` and parse/match using [Verify config](verify-config.prompt.md).
  - Match `target_paths` against `verify.paths[].when` globs into `verify.matched`.
  - Project `verify` with `project_status_verify`, strictly **omitting `"run"`** from every `verify.paths[]` entry in `pdd.status.v1` JSON. Include `verify.errors` only when non-empty.
- **Inventory & ownership:**
  - Discover prompts (`discoveryVisible`), Stories, tests, orphans, and warnings via `preflight.findTests` (delegating natively to [Discovery](discovery.prompt.md)).
  - For each path in `target_paths`, resolve ownership via `owner.findOwners` (delegating natively to [Owner lookup](owner.prompt.md)) into `files[]`.
- **JSON & human output formats:**
  - JSON (`--json`): single-line `"pdd.status.v1"` JSON + `\n` on stdout. Emit exact `pdd.status.v1` keys matching living `pdd`: `schema_version`, `root` (canonical Git root string, no duplicate `repo` key), `instruction_file`, `has_pdd_block`, `counts` (including `prompts`, `stories`, `tests`, `orphans`, `warnings`, `verify_paths`), `prompts`, `stories`, `tests`, `orphans`, `verify`, optional `changed` (only when `changed === true`), and `files`.
  - Human text (`json: false`): concise summary staying `<= 12` lines when no explicit `paths` list is passed:
    1. `PDD status: <P> prompt(s), <S> Story|Stories, <T> test(s)[, <O> orphan(s)]`
    2. `Repo init: ready (<instruction_file>)` or `Repo init: not initialized`
    3. `Feature Map: <N> path(s)[ · test: <verify.test>]` (plus optional `  paths: ...` up to 4 items + `+<K> more`)
    4. Optional `Changed files (<N>):` / `none`, per-path `  <path>: <owner> (<source>)|unowned`, and `Touched verify paths: <ids>`.
  - Handle `EPIPE` on stdout cleanly with exit code `0`.

| Condition | Output stream | Exit code |
| --- | --- | --- |
| Valid repo overview, explicit `paths`, or `--changed` | `stdout` (<= 12-line summary or `pdd.status.v1` JSON) | `0` |
| `EPIPE` on `stdout` | Silent close, empty `stderr` | `0` |
| Outside a Git repository | `stderr`: `"pdd status works inside a Git repository.\n"` | `2` |
| Explicit path escapes repo or is non-canonical | `stderr`: `"<typed> is not a file path inside this repository.\n"` | `2` |

## Public contract

- `inspectStatus({ cwd, paths, changed }) -> StatusView`:
  - `schema_version`: `"pdd.status.v1"`
  - `root`: `string` (canonical Git root)
  - `repo`: `string` (identical canonical Git root)
  - `instruction_file`: `"CLAUDE.md" | "AGENTS.md" | null`
  - `has_pdd_block`: `boolean`
  - `counts`: `{ prompts: integer, stories: integer, tests: integer, orphans: integer, warnings: integer, verify_paths: integer }`
  - `prompts`: `string[]`, `stories`: `string[]`, `tests`: `string[]`, `orphans`: `string[]`
  - `verify`: `{ test: string | null, paths: { id: string, name: string, when: string[], needs: string[] }[], matched: string[], errors?: string[] }`
  - `changed?`: `string[]` (present only when `changed === true`)
  - `files`: `{ path: string, owner: string | null, owners: string[], source: "binding" | "header" | null, certain: boolean, note: string }[]`
- `runStatus({ cwd, paths, changed, json }) -> { exit_code: 0 | 2, stdout: string, stderr: string }`:
  - Uses injected read ports `repo.resolveRoot`, `preflight.findTests`, `git.changedFiles`, `fs.readInstruction`, `verify.loadConfig`, and `owner.findOwners`.

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `resolve_user_path`, `resolve_default_base_ref`.
- [Discovery and scenario preflight](discovery.prompt.md): `match_tests`.
- [File owner lookup](owner.prompt.md): `resolveOwners`.
- [Verify config](verify-config.prompt.md): `parse_verify_config`, `match_verify_paths`, `project_status_verify`.
