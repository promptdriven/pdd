# Repo hygiene and offline PDD lint

Run deterministic, offline structural PDD lint in under one second with zero AI calls, zero network calls, zero batch-state writes, zero `autopilot/` imports, and zero `runtime-seam` imports. Enforce workspace safety, structural prompt/Story/scenario/app-map invariants, and base-trusted diff hygiene, leaving semantic prose and port-parity review to AI lint (`pdd lint --ai`).

## Dependencies

- [Story quality lint](story-lint.prompt.md): `isLintableStoryPath` and `lintStory`.
- [Scenario size hygiene](scenario-hygiene.prompt.md): `collectScenarioHygieneFindings` and `evaluateScenarioHygiene`.
- [File owner lookup](file-owner.prompt.md): `findTestPromptViolations`, `headerEntries`, `isTestOwnedPath`, and `resolveOwners`.
- [SVG layout lint](svg-layout.prompt.md): `lintSvgLayouts`.
- [Product plans and progress](product.prompt.md): `auditProductPlan`.

## Domain decisions

### Layering and workspace safety

- **Strict Layer-1 DAG:** `src/core/lint/*.mjs` imports only peer `src/core/lint/*`, Layer-1 helpers (`file-owner`, `story-lint`, `product-documents`, `svg-layout`), and Layer-0 `src/shared/*`.
- **Shared scenario classifier:** reuse `isCandidateScenarioJsonPath` and `NON_SCENARIO_JSON_NAME_RE` from `src/shared/test-paths.mjs` (shared with `test-selection`, `scenario-hygiene`, `lint-scope`, `pdd-cli`, `autopilot/verify-gate`).
- **Shared glob matching:** `compileGlobMatcher`, `matchGlobSegments`, `normalizeGlob`, and `MAX_GLOB_WILDCARDS` live in Layer-0 `src/shared/glob-match.mjs` (linear DP) for reuse by `changed-map`, `prove`, and `verify-paths`.
- **Workspace scope:** resolve `realRoot` (`realpathSync(root)`), list Git-visible paths once via `gitFiles(realRoot)` unless `files` is supplied, resolve `workspacePolicy` from `workspacePolicy`/`workspaceRoot`/`realRoot`, drop `isSecretPath` and paths outside `workspace.allows`, and skip `fixtures/` unless explicitly selected.
- **Safe reads:** open regular in-root files with `O_NOFOLLOW | O_NONBLOCK` and check `dev`/`ino` parity without throwing on unreadable, escaping, symlinked, binary, or oversized files.

### Upfront scope resolution and single-pass I/O (`src/core/lint/lint-scope.mjs`)

```mermaid
flowchart TD
  A["Resolve scope mode"] --> B["Build full lookup index"]
  B --> C{"Diff mode?"}
  C -- "Yes" --> D["Drop deleted; trace old rename paths"]
  C -- "No" --> E["Keep live lookup index"]
  D --> F["Run scoped checks with shared cache"]
  E --> F
```

- **Full lookup index:** resolve one upfront `LintScope` while always retaining the full repo lookup index for links, headers, dependencies, scenarios, and ownership so unchanged linked files never trigger false missing-dependency or broken-header errors.
- **Single-pass I/O:** share file caches across `lintRepoProject` and `lintSvgLayouts`; read only 4 KiB headers of eligible production code files for `broken-prompt-header` and ownership.

| Mode | Scope |
|---|---|
| Bare `pdd lint` | Full repository |
| `pdd lint <targets...>` | Targeted files plus directly linked prompt/Story/scenario/owned-code/app-map closure; excludes unrelated sibling Stories and untouched broken files |
| `pdd lint --diff [BASE]` | `BASE..WORKTREE` (committed, staged, unstaged, untracked, renames, deletions; fail closed if base unavailable); drops deleted paths from live index and traces old paths on renames/deletions so referencing callers, headers, dependencies, app-maps, and scenarios enter scope |

### Built-in deterministic structural rules

| Rule IDs | Default | Target | Invariant |
|---|---|---|---|
| `lint-config-invalid` | `error` | `pdd.json`, `rules/lint/*.json` | Valid JSON and schema (`disable`, `rules`, `scenario`, base-trusted `commands` up to `16`, `mutation_command`), no symlinks |
| `broken-prompt-header` | `error` | Code headers in scope | Every `// Prompt: <path>` or `// Generated from <path>` resolves to an existing Git-visible `.prompt.md` (path-only; ignores sha256 staleness) |
| `broken-dependency-link` | `error` | Prompt `## Dependencies` in scope | Relative Markdown link resolves to existing Git-visible file/dir with exact letter case (catches Linux CI case mismatches) |
| `broken-relative-link` | `error` | Prompt links outside `## Dependencies`, fences, inline code | Relative CommonMark link resolves to existing Git-visible file/dir with exact letter case (catches Linux CI case mismatches) |
| `truncated-markdown-fence` | `error` | `.prompt.md` and lintable Stories | Every opened fence (```` ``` ```` or `~~~`) closes before EOF |
| `truncated-markdown-table` | `error` | `.prompt.md` and lintable Stories | Every data row in a closed-pipe GFM table (`| ... |`) ends with `|` |
| `app-map-whole-event-ref` | `error` | `app-map.json`, `app/maps/*.json`, scenario `app_maps` | Handler/timer `input` bindings reject `{"$ref": "/event"}`; use `"/event/value"`, `"/event/key"`, or literals |
| `prompt-malformed-operations-cell` | `error` | `.prompt.md` `## Operations` tables, `Calls:` lines | No trailing parenthetical prose in `Calls` cells/lines (e.g. `None (...)`, `mod.op (...)`) or after `None`/`N/A` in `Error codes` |
| `story-missing-criteria` | `error` | Story in scope | `## Acceptance criteria` has at least `1` item outside fences and HTML comments |
| `diff-focus-only`, `diff-conflict-marker`, `diff-shadow-bin`, `misplaced-test-prompt` (in `--diff`) | `error` | `BASE..WORKTREE` diff | No focused-test markers, conflict markers, shadow binaries, or newly added/modified misplaced test prompts |
| Advisory structural/graph rules | `warn` | PDD files in scope | Configurable to `"off"`, `"warn"`, `"error"` via `pdd.json`; merge-base governs `--diff` and `pdd prove` (untrusted overrides emit `lint-config-untrusted`) |

Advisory `warn` rule IDs:

- `duplicate-owner`: 2+ Git-visible prompts explicitly own the same non-test file via `Prompt:` / `Generated from` headers or `pdd-bindings.json` (including `.json` in `pdd-bindings.json`, never prose mentions).
- `misplaced-test-prompt` (repo-wide), `lint-config-untrusted`, `prompt-missing-title`, `prompt-missing-dependencies`.
- `inverted-native-only-dependency` (checkable prompt linking `kind: native-only` under `## Dependencies`) and `prompt-dependency-cycle` (non-fenced relative `.prompt.md` links outside `## Caller navigation` / `## Consumer navigation`).
- `story-unbound-criteria` (filename stems + explicit `story_path` in `story-criteria-parity.mjs`) and `scenario-oversized` (default `max_steps: 15`, `max_world_bytes: 16384` via [Scenario size hygiene](scenario-hygiene.prompt.md)).
- `product-prompt-inventory-drift`, `product-boundary-unwired`, `product-boundaries-unparseable`.

### Project lint config (`src/core/lint/project-config.mjs`)

- `loadProjectLintConfig` loads workspace-local `rules/lint/*.json` before `pdd.json` `"lint"`: `disable`, `rules`, and optional positive-integer `scenario` (`{ max_steps, max_world_bytes }`; invalid values fail closed with `lint-config-invalid`).
- `commands` (up to `16` repo-native commands) and optional nonblank `mutation_command` (formal mutation-control command) are allowed only in merge-base `pdd.json`, never `rules/lint/*.json`. Ignore legacy `custom_rules` regex DSL entries without compiling regexes.
- `loadBaseTrustedLintOverrides` reads merge-base `rules/lint/*.json` and `pdd.json` so `pdd lint --diff` and `pdd prove` ignore untrusted working-tree/branch disables, weakenings, or `lint.scenario` relaxations.

### Structural `--diff [BASE]` checks (`src/core/lint/test-inventory.mjs`)

- Diff `BASE..WORKTREE` (fail closed if base unavailable; tracked changes + untracked non-ignored files), flagging newly added/modified `misplaced-test-prompt` and advisories for `*.snap`, test-harness, `pdd.json`, `rules/lint/*.json`, `scripts.test`, and CI edits.
- `diff-focus-only`: executable focused-test markers (`test.only`, `it.only`, `describe.only`, `suite.only`, `context.only`, `fit`/`fdescribe` with comment/string/regex masking, `@pytest.mark.only`) in touched test files.
- `diff-conflict-marker`: leftover merge conflict markers in non-doc files via line scan and `git diff --check`.
- `diff-shadow-bin`: tracked, untracked, or on-disk shadow binaries under `node_modules/.bin/`, `.venv/bin/`, or `venv/bin/` (root or nested) via `matchShadowBinPath` and `formatShadowBinaryError`; never flag deleted shadow binaries.
- Cite the actual matched prefix (never hardcoding `node_modules/.bin/`); guide adding `.venv/` or `venv/` to `.gitignore` when untracked (or untrack + ignore when git-tracked), and always require removing core runtime binaries under `node_modules/.bin/`.

### Diagnostics, CLI handler, and output (`runLocalLint`)

- **4-part diagnostics:** every `error` (and every `warn` with a fix hint) gives location (`path:line [code]`), violated invariant, 1-line `Fix:` (citing `pdd` skill guide names or `pdd help prompting`, never fake repo-relative `skills/pdd/references/` paths), and `Rerun:` (default `pdd lint`).
- **Execution (`runLocalLint`):** compute `--diff [BASE]` first when requested, build one `LintScope`, run `lintRepoProject`, and run scoped `.ui.svg`/app-map/scenario checks (`lintSvgLayouts`, forwarding `promptPaths`, `appMapPaths`, `scenarioPaths`, `includeShortDiagnostics: true`).
- **Configured & upstream linters:** run base-trusted `lint.commands` strictly from `git show <baseSha>:pdd.json` (skipping untrusted working-tree edits unless `--trust-working-tree` is set) and opt-in `upstream-linters.mjs` (`includeUpstream: false` default).
- **Compact scenarios:** promote compact-scenario compile refusals to `problems` as 4-part `Error: scenario: <path>:1 [compact-scenario-compile] ... Fix: ... Rerun: pdd lint` so broken compact scenarios exit `1`.
- **Summary lines:** zero problems prints `Lint OK: N prompt(s), M story/scenario(s), K app-map(s), J drawing(s) validated offline (0 errors, W warning(s))` (`0 warnings` / `1 warning` / `W warnings`) to `stdout`, empty `stderr`, exit `0`; problems print errors to `stderr`, `Lint FAILED: ... (E error(s), W warning(s))` to `stdout`, exit `1`.
- **JSON (`--json`):** `{ schema_version: 'pdd.local-lint.v1', ok, exit_code, local_only: true, summary_line, counts: { prompts, stories, scenarios, app_maps, drawings }, problems, warnings, findings, diff?, commands?, upstream_linters? }`.

## Operations

Modules: `src/repo-hygiene-lint.mjs` (facade), `src/core/lint/*.mjs`, `src/shared/glob-match.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runLocalLint` | CLI options, ports | Exit `0`/`1` + summary or `pdd.local-lint.v1` | `lintRepoProject`, `lintSvgLayouts` | Exit `1` |
| `lintRepoProject` | Root, scope, config, cache | `{ problems, warnings, findings, ... }` | `isLintableStoryPath`, `lintStory`, `collectScenarioHygieneFindings`, `evaluateScenarioHygiene`, `findTestPromptViolations`, `headerEntries`, `isTestOwnedPath`, `resolveOwners`, `auditProductPlan` | None |
| `loadProjectLintConfig`, `loadBaseTrustedLintOverrides` | Root, files / base ref | Config or base overrides | None | `lint-config-invalid` |
| `matchShadowBinPath`, `formatShadowBinaryError` | Path, git status | Match descriptor / diagnostic | None | None |
| `compileGlobMatcher`, `matchGlobSegments`, `normalizeGlob`, `MAX_GLOB_WILDCARDS` | Glob pattern/segments | Matcher, bool, glob, constant | None | None |
