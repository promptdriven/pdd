# Offline repository status and Feature Map overview

Provide a fast, offline, read-only overview of a repository's PDD inventory, file ownership, instruction block status, and `pdd.json` Feature Map. Give developers and skills an instant local summary with zero network, token, or AI calls.

## Dependencies

None. Uses Layer-0 `src/shared/git-context.mjs` (`resolveRepoRoot`), `src/shared/safe-read.mjs` (`readBoundedUtf8`), Layer-1 `src/file-owner.mjs` (`findOwners`), `src/runtime-seam.mjs` (`runtimePreflightSlice`), and optional `src/core/changed-map.mjs`.

## Domain decisions

### Offline scope and path validation

- Never touch the network, tokens, AI models, or repository files.
- Resolve the canonical Git repository root via `resolveRepoRoot(cwd)`; outside a Git repository, write a finite diagnostic to stderr and return exit code `2`.
- Resolve explicit `paths` relative to `cwd`; reject any path escaping the repository root with exit code `2`.

### Inventory, changed files, and Feature Map

- Merge PDD inventory (`prompts`, `stories`, `tests`, `orphans` via `runtimePreflightSlice`), file ownership (`findOwners`), instruction block state (`has_pdd_block`, `instruction_file`), and the `pdd.json` Feature Map (`verify.test`, `verify.paths[]`).
- When `changed` is `true` (`--changed`), inspect changes via `src/core/changed-map.mjs` when present, including automatic branch-diff widening on clean committed branches ahead of the default branch.
- If `src/core/changed-map.mjs` is absent, fall back to the union of `git status --porcelain -z --untracked-files=all` and `git diff --name-only -z HEAD`, merged with any explicit `paths`.
- Report each inspected path with its honest owner (`binding`, `header`, or unowned) and matching `verify.paths` Feature Map entries.
- Read root `pdd.json` safely with `readBoundedUtf8` (`noFollow: true`), parse optional `verify.test` and `verify.paths[]` (`id`, `name`, `when`, `run`, `needs`), and match queried or changed paths against `when` globs (`*`, `**`, `?`).
- Set `has_pdd_block` to `true` when repo-root `CLAUDE.md` or `AGENTS.md` contains both `<!-- pdd:start -->` and `<!-- pdd:end -->`, including an in-repo symlink (such as `CLAUDE.md` pointing to `AGENTS.md`) that resolves to a regular file inside `root`; record `instruction_file` so `/pdd` can offer `pdd init` once after a first prompt-backed win.

### Output format

- Print a concise human overview (`<= 12` lines when no explicit path list is passed), or valid `pdd.status.v1` JSON when `json` is `true` (`--json`).
- Handle `EPIPE` cleanly with exit code `0`.

## Operations

Module: `src/core/status.mjs`

| Operation | Input | Output | Errors |
|---|---|---|---|
| `inspectStatus` | `{ cwd, paths?, changed? }`, `ports?` | `Promise<StatusView>` (`schema_version: 'pdd.status.v1'`) | `exit 2` |
| `runStatus` | `{ cwd, paths?, changed?, json? }`, `ports?` | `Promise<number>` (`0` on success) | `exit 2` |
