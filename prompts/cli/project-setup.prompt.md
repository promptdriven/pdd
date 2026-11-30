# Project setup and per-repo initialization

Opt a repository into Prompt-Driven Development by inserting or updating the canonical four-line PDD block in `CLAUDE.md` or `AGENTS.md` and detecting its language and test command. `pdd init` never edits `.gitignore` (`.pdd/.gitignore` is managed automatically when `.pdd/` is created) and never touches global laptop skills or MCP configs.

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- Follow the [public boundary](public-boundary.prompt.md).
- Layer-0 `src/shared/git-context.mjs` (`resolveRepoRoot`) and `src/shared/atomic-fs.mjs`.

## Domain decisions

### Canonical PDD block (`PDD_BLOCK`)

Owned directly in `src/project-setup.mjs` (no external `pdd-setup` skill dependency); never include `pdd workflow run` or `RUNBOOK.md`:

- Line 1: `<!-- pdd:start -->`
- Line 2: tells agents to edit the owning `.prompt.md` before changing owned code and verify with `pdd status`, `pdd lint`, and `pdd test`.
- Line 3: names `/pdd` (Claude Code) and `$pdd` (Codex) with bootstrap hint `npm i -g @promptdriven/pdd && pdd setup` for fork contributors.
- Line 4: `<!-- pdd:end -->`

### Target file, symlink, and marker updates

```mermaid
flowchart TD
  A["Pick CLAUDE or AGENTS"] --> B{"Safe file or in-repo symlink?"}
  B -- "No" --> C["Refuse without writing"]
  B -- "Yes" --> D{"Markers valid?"}
  D -- "No" --> C
  D -- "Yes" --> E{"Bytes changed?"}
  E -- "No" --> F["Return unchanged"]
  E -- "Yes" --> G["Atomic sibling write"]
```

- **Target choice:** pick `CLAUDE.md` in `cwd` if it exists, else `AGENTS.md` (creating `AGENTS.md` with `PDD_BLOCK` and trailing newline).
- **Symlinks:** inspect with `lstatSync` first; update an in-repo symlink resolving to a regular file in `cwd` (e.g. `CLAUDE.md -> AGENTS.md`) while keeping the symlink.
- **Refusal:** reject out-of-repo symlinks, broken symlinks, and non-regular files with a 4-part error (path, invariant, 1-line fix, rerun `pdd init`).
- **Line endings:** split on `/\r?\n/` so CRLF never misses markers or duplicates the block; keep dominant ending (`\r\n` if present, else `\n`).

| Markers | Behavior |
|---|---|
| None | Append one blank line and `PDD_BLOCK` |
| One `<!-- pdd:start -->` before one `<!-- pdd:end -->` | Replace inclusive span in place, keeping surrounding text |
| Other count or order | Throw without writing |

- **Atomic write:** if bytes match existing content, write nothing (`changed: false`); else write temp sibling file and rename, keeping permissions (`0o644` for new files).

### Stack detection and repo init

- `detectProjectStack` reads root manifests (`package.json`, `tsconfig.json`, lockfiles, `pyproject.toml`, `pytest.ini`, `go.mod`, `Cargo.toml`, `Gemfile`, `pom.xml`, `build.gradle*`), ignoring npm's `"no test specified"` placeholder (`null` if unknown).
- `initProject` resolves Git root via `resolveRepoRoot(cwd)` (fallback `cwd` outside Git) and runs `setupProject({ cwd: root, packageRoot })` plus `detectProjectStack(root)`.

## Operations

Module: `src/project-setup.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `PDD_BLOCK` | — | `string` (4-line block) | None | None |
| `detectProjectStack` | `root` | `{ language: string \| null, testCommand: string \| null }` | None | None |
| `setupProject` | `{ cwd, packageRoot }` | `{ file: string, changed: boolean }` | `atomic-fs` | Symlink, file-type, marker errors |
| `initProject` | `{ cwd, packageRoot }` | `Promise<{ root: string, inGit: boolean, file: string, changed: boolean, language: string \| null, testCommand: string \| null }>` | `resolveRepoRoot`, `setupProject`, `detectProjectStack` | `setupProject` errors |
