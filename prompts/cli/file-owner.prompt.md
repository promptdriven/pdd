# File owner lookup

Determine which `.prompt.md` owns a repository file using local Git-visible files only, with zero network, auth, or interpreter calls. Grant ownership strictly from explicit bindings and top-of-file headers while surfacing prose mentions and path matches only as advisory hints.

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- Layer-0 `src/shared/git-context.mjs` (`gitFiles`) and `src/shared/workspace-policy.mjs` (`interfaceBlocks`).

## Domain decisions

### Honest ownership rules

```mermaid
flowchart TD
  A["Read bindings and heads"] --> B{"Binding or header?"}
  B -- "Yes" --> C{"All Git-visible?"}
  C -- "Yes" --> D["Owned, certain"]
  C -- "No" --> E["Owned, uncertain"]
  B -- "No" --> F["Unowned + hint"]
```

- **Explicit only:** only Git-visible `pdd-bindings.json` (`pdd.bindings.v1`) and top-of-file headers (`header`) set `owner`, `owners`, and `source`.
- **Advisory hints:** prose mentions (`promptClaims`) and mirrored path/stem matches never populate `owner`/`owners` or set `certain: false`; they emit `note` advising `add a // Prompt: header or a pdd-bindings.json entry`.
- **Precedence:** `owners` lists deduplicated `binding` prompts then `header` prompts in line order; `owner` is `owners[0]` or `null`; `source` is `'binding'` or `'header'` when owned (or `'binding'` for a prompt-less binding), else `null`.
- **Certainty:** `certain` is `false` only when a binding/header names a non-Git-visible prompt, `pdd-bindings.json` is unreadable/malformed/`> 64 KiB`, or an unbound file head cannot be read.

### Top-of-file header parser (<a id="generated-from-header"></a>`Generated from` / `Prompt:` headers)

- **4 KiB window:** scan complete lines in first `4,096` UTF-8 bytes (drop a cut final line when size `> 4,096`; skip lines `> 1,100` chars).
- **Fences:** skip Markdown fenced blocks tracking exact opening delimiter (`` ` `` or `~`) and length (`>= 3`) so outer four-backtick fences with nested three-backtick examples never close early and doc examples never claim ownership.
- **Forms:** match `Prompt: <path>.prompt.md` and legacy `Generated from <path>.prompt.md` in comment forms (`//`, `#`, `--`, `;`, `/* ... */`, `*`, `<!-- ... -->`, `{/* ... */}`, `"""..."""`, `'''...'''`, optional `(sha256: HEX)` or `sha256=HEX`) and leading `---` YAML frontmatter `prompt: <path>.prompt.md`, in linear non-backtracking time.
- **Canonical paths:** drop absolute, backslash, control-char, `.`, `..`, empty, or `.git` path segments.

### Single-scan loader and test-ownership invariants

- **Shared `loadOwnerContext`:** share one scan of `gitFiles`, `pdd-bindings.json`, and `*.prompt.md` across `findOwners`, `findTestPromptViolations`, and `runOwner`.
- **Bindings cap:** enforce Git visibility for `pdd-bindings.json` and read `65,537` bytes (`64 KiB + 1`) so oversized bindings fail closed as unreadable (`false`) instead of truncating.
- **Mixed-owner & violations:** never suppress misplaced-owner diagnostics on a test file that also carries an `isTestPromptPath` owner. `findTestPromptViolations` reports blocking `test-file-claim` strictly for explicit `binding`/`header` test ownership (never prose); `runOwner` may warn on stderr for prose test mentions with exit `0`.

## Operations

Module: `src/file-owner.mjs` (retains pure compatibility helpers `promptHeaderHash`, `headerHashState`, `moduleContentHash`, `updateHeaderHash`, `promptClaims`).

| Operation | Input | Output | Calls |
|---|---|---|---|
| `headerEntries`, `headerPrompts` | `content` | Entries / prompt paths | None |
| `promptHeaderHash`, `headerHashState`, `moduleContentHash`, `updateHeaderHash` | `(content)` / `(hash, promptContent)` / `(codeText, promptPath, hash)` | Hash, state, or code | None |
| `promptClaims` | `promptPath`, `content` | Prose claim hints | `interfaceBlocks` |
| `isTestOwnedPath`, `isTestPromptPath` | `path` | `boolean` | None |
| `resolveOwners` | `{ paths, allPaths, bindings, heads, prompts }` | `{ schema_version: 'pdd.owner.v1', files }` | None |
| `findOwners` | `{ root, paths }`, `ports` | Owner lookup result | `gitFiles` |
| `findTestPromptViolations` | `{ root, promptPaths, checkPaths }`, `ports` | `{ ok, violations }` | `gitFiles` |
| `runOwner` | `{ cwd, paths, json }`, `ports` | `exitCode` | `gitFiles` |
