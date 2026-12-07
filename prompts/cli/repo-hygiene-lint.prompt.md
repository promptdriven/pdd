# Repo hygiene and offline PDD lint

Own `src/repo-hygiene-lint.mjs` (thin facade), `src/core/lint/*.mjs` (including `scenario-compile-lint.mjs`), and `src/shared/glob-match.mjs`. Run 100% offline, deterministic, structural PDD lint in `<1s` with zero AI calls, zero network calls, zero repository writes, zero `autopilot/` imports, and zero `runtime-seam` imports. Semantic prose, clarity, and port-parity review belong in AI lint (`pdd lint --ai`), not offline regexes.

Own the Rust prompt-health rules in `crates/pdd-lint/src/rules/prompt_health.rs` and their integration with native lint configuration and scope.

## Domain decisions

- **Native CLI lint:** The Rust plain lint route runs its structural rules, then uses the existing workspace file list for the Rust test client's local preflight, with interfaces optional. Select tests by the lint scope and skip fixtures. Report runtime refusal codes as errors and runtime warnings as `runtime-warning`. Apply the existing rule configuration. Group repeated causes and suppress a refusal located on a test that already has a structural error. Interface staleness and Story discovery use preflight. The buffered structural route used for AI lint and proof skips preflight.
- **Native structural rules:** Reuse the scenario compiler's integer-expression validator for compiled scenarios as well as compact scenarios. Rust lints direct inverted native-only links and reports one warning per dependency cycle group. Rust uses runtime size warnings and ignores the legacy `lint.scenario` setting with a note.
- **Native command failures:** If discovery fails, exit 2. Print the diagnostic on stderr in text mode. For `--json`, emit the normal failure payload with the diagnostic in `problems` and `summary_line`, zero counts, and empty findings and warnings.
- **Native prompt sizes:** With hidden `--metrics` and `--json`, include `metrics.prompts` with each scoped prompt's path, UTF-8 byte size, and line count. This is informational and does not affect the exit code.

- **Strict Layer-1 DAG:** `src/core/lint/*.mjs` imports only peer `src/core/lint/*`, Layer-1 core helpers (`file-owner`, `story-lint`, `product-documents`, `svg-layout`, `scenario-compile`), and Layer-0 `src/shared/*` (including `src/shared/test-paths.mjs` for the canonical `isCandidateScenarioJsonPath` / `NON_SCENARIO_JSON_NAME_RE` filter shared with `test-selection`, `scenario-hygiene`, `lint-scope`, `pdd-cli`, and `autopilot/verify-gate`). Linear DP glob matching (`compileGlobMatcher`, `matchGlobSegments`, `normalizeGlob`, `MAX_GLOB_WILDCARDS`) lives in Layer-0 `src/shared/glob-match.mjs` so `changed-map`, `prove`, and `verify-paths` reuse it cleanly.
- **Workspace scope and safety:** Resolve `realRoot = realpathSync(root)`, list Git-visible paths once via `gitFiles(realRoot)` unless `files` is supplied, and when outside a Git repository (no `.git`) or when `--no-git` is passed without `--diff`, fall back cleanly to a `.gitignore`-aware, symlink-safe filesystem walk (`walkWorkspaceFiles`, skipping `.git/`, `node_modules/`, `build/`, `dist/`, `__pycache__/`, `.pytest_cache/`, `.venv/`, `venv/`, and `target/`). Combining `--no-git` with `--diff` exits `2`. Resolve `workspacePolicy` from `workspacePolicy` / `workspaceRoot` / `realRoot`, exclude secret paths (`isSecretPath`) and paths outside `workspace.allows`, and skip `fixtures/` unless explicitly selected. Open regular in-root files with `O_NOFOLLOW | O_NONBLOCK` and verify `dev`/`ino` parity without throwing on unreadable, escaping, symlinked, binary, or oversized files. Flag non-UTF-8 / NUL-byte (e.g., UTF-16) prompts and Stories explicitly with `file-not-utf8` instead of silently skipping them.
- **Single-pass I/O and upfront scope resolution (`src/core/lint/lint-scope.mjs`):** Build ONE upfront reporting scope before running checks while ALWAYS keeping the full repository lookup index for resolving prompt links, headers, dependencies, scenarios, and ownership (so unchanged linked prompts or files never trigger false missing-dependency or broken-header errors). Bare `pdd lint` uses full-repository scope. `pdd lint <targets...>` scopes strictly to targeted files plus their directly linked prompt/Story/scenario/owned-code/drawing closure without pulling in unrelated sibling Stories or untouched broken files. `pdd lint --diff [BASE]` computes `BASE..WORKTREE` changes FIRST (committed + staged + unstaged + untracked + renames/deletions), removes working-tree deleted paths from the live lookup index, follows **old paths on renames and deletions** so callers/headers/dependencies/scenarios referencing a deleted or renamed file ARE included in scope and flagged, and scopes ALL checks strictly to that closure. Share single-pass file caches across `lintRepoProject` and coded `.ui.svg` checks.
- **Polyglot `broken-prompt-header` discovery:** Discover files carrying `Prompt: ` or `Generated from ` headers across all languages (including `.asm`, `.s`, `.hs`, `.zig`, `.ex`, `.sql`, etc.) via `git grep -I -l --untracked -e 'Prompt: ' -e 'Generated from '` (falling back to a non-binary 4 KiB head scan when Git grep is unavailable or a custom `files` list is supplied), checking only the first 4 KiB header window of non-test, non-fixture, non-doc files.
- **Unified offline core (`runOfflineLintCore`):** `pdd lint`, `pdd lint --ai`, and `pdd prove` all call the same unified offline lint core (`runOfflineLintCore` / `lintRepoProject`), which runs all structural rules, coded `.ui.svg` checks (`svg-invalid-xml`, `svg-unsafe-content`, `svg-invalid-viewbox`), compact-scenario compilation (`src/core/lint/scenario-compile-lint.mjs`), and `invalid-json` checks directly — with zero regex warning scraping and zero legacy `app-map-lint.mjs` or `scenario-lint.mjs` rules.
- **4-part agent-teaching diagnostics:** Every `error` finding — and every `warn` finding that supplies a fix hint — includes location (`path:line [code]`), invariant violated, a concrete 1-line `Fix:` (citing `pdd` skill guide names or `pdd help prompting`, never fake repo-relative `skills/pdd/references/` paths), and a `Rerun:` command (default `pdd lint`).
- **Clean offline summary matching `pdd status`:**
  - Use real plurals and separate Stories and tests (`Lint OK: 3 prompts, 2 Stories, 2 tests, 1 drawing (0 errors, 0 warnings)`), omitting `drawings` when `0` and omitting `app-map(s)` completely. When `--diff` ran, note the resolved base or fallback note cleanly.
  - When `problems.length === 0`: print warnings (if any) and summary to `stdout` with empty `stderr` and exit `0`.
  - When `problems.length > 0`: print errors to `stderr`, print summary (`Lint FAILED: ...`) to `stdout`, and exit `1`.
  - Invalid explicit `--diff <BAD_REF>`, unmatched targets, or non-Git `--diff` exit `2`.
  - `--json` emits `{schema_version: 'pdd.local-lint.v1', ok, exit_code, local_only: true, summary_line, counts: {prompts, stories, tests, drawings, scenarios}, problems, warnings, findings, diff?, notes?}` (`scenarios` aliases `tests` for compatibility with existing JSON readers).

## Built-in deterministic structural rules (100% coded, configurable via `lint.rules`)

| Rule ID | Default | Target | Invariant |
| --- | --- | --- | --- |
| `broken-dependency-link` | `error` | Prompt `## Dependencies`, `.prompt.md`, or `.ui.svg` links | Relative Markdown link (including `<my file.prompt.md>` spaces and NFC-normalized names on macOS) resolves to an existing Git-visible file or directory with exact letter case. |
| `broken-relative-link` | `error` | Other relative links in prompt prose (outside code fences and inline code spans) | Relative CommonMark link resolves to an existing Git-visible file or directory with exact letter case (allowing `<...>` spaces, NFC comparison on macOS `readdirSync`, and skipping GitHub shorthand `../../pull/` and `../../issues/`). |
| `broken-prompt-header` | `error` | Production code headers in scope (polyglot via `git grep -I -l --untracked` + head-scan fallback) | Every `Prompt: <path>` or `Generated from <path>` header points to an existing Git-visible `.prompt.md` file. |
| `truncated-markdown-fence` | `error` | `.prompt.md` and lintable Stories in scope | Every opened Markdown fenced code block (```` ``` ```` or `~~~`) has a matching closing fence before EOF. |
| `conflict-marker` / `diff-conflict-marker` | `error` | `.prompt.md`, lintable Stories (in plain `pdd lint` and `--diff`), and non-fixture text files in `--diff` | No complete `<<<<<<<` ... `=======` ... `>>>>>>>` merge conflict block (skipping Markdown code fences; never false-failing `.rst` `=======` underlines). |
| `story-missing-criteria` | `error` | Story in scope paired with a scenario JSON | Story targeted by a scenario JSON yields >= 1 criterion via `extractStoryCriteria` (the single parser shared with `scenario-compile.mjs`). |
| `compact-scenario-compile` | `error` | Candidate scenario JSON in scope (`scenario-compile-lint.mjs`) | Compact scenario JSON compiles cleanly through `compileScenario` without refusals, and every `integer_relation` check body matches the strict expression grammar (`left`/`compare`/`right`, RFC 6901 `/` pointers on `field`, base-10 string `integer` within signed 64-bit bounds, `sum`/`product` of 2–8 operands, depth `<= 8`, nodes `<= 64`). |
| `pdd-no-story` | `error` | Nested `<dir>/tests/<slug>.json` candidate scenario JSON (both Short JSON and compiled v1) | Nested test scenarios paired with a Story outside root `user_stories/` declare an explicit non-blank `"story_path"` so runtime preflight can resolve the Story. |
| `interface-stale` | `error` | `.prompt.md` in scope carrying an embedded `<details><summary>Runtime interface</summary>` JSON block | Embedded `Runtime interface` `prose_sha256` matches the SHA-256 of the prompt prose (with `Runtime interface` blocks stripped). |
| `invalid-json` | `error` | `pdd.json`, `pdd-bindings.json`, candidate scenario JSONs, and `app-map.json` / `app/maps/*.json` when present | Every PDD JSON file lint reads parses as valid JSON. |
| `file-not-utf8` | `error` | `.prompt.md` and lintable Stories in scope | File contains valid UTF-8 text without NUL bytes / UTF-16 encoding. |
| `lint-config-invalid` | `error` | `pdd.json` `"lint"` | Valid configuration for `lint.rules`, `lint.disable`, and the native `lint.prompt_health` thresholds. |
| `svg-invalid-xml` | `error` | Linked `.ui.svg` drawings in scope | Well-formed inert XML (allowing inert entity-free `<!DOCTYPE svg>`). |
| `svg-unsafe-content` | `error` | Linked `.ui.svg` drawings in scope | No `<script>`, `on*`, `<iframe>`, `<object>`, `<embed>`, `<foreignObject>`, or external URLs (allowing `data:image/*;base64,` URIs). |
| `diff-focus-only` | `error` | `--diff` touched test files | No executable focus-only test markers: JS/TS `.only(` and statement-start `fit`/`fdescribe` with a string/template first argument (`const m = fit(x, y)` passes), Python `@pytest.mark.only`, and Ruby RSpec `focus: true` or statement-start string-arg `fit`/`fdescribe`/`fcontext`. |
| `truncated-markdown-table` | `warn` | `.prompt.md` and lintable Stories in scope | Fires only when the last non-blank line of the file is an unclosed pipe-table row in a closed-pipe table. |
| `story-no-criteria` | `warn` | Story in scope with NO paired scenario JSON | Story yields 0 criteria via `extractStoryCriteria` (prevents `user_stories/NOTES.md` from hard-failing). |
| `story-unbound-criteria` | `warn` | Story in scope paired with scenario JSON | Every Story acceptance criterion has >= 1 check in paired scenario JSON (`story-criteria-parity.mjs`). |
| `duplicate-owner` | `warn` | Owned production files in scope | At most one Git-visible prompt explicitly owns each non-test file via header or `pdd-bindings.json`. |
| `misplaced-test-prompt` | `warn` | Prompts in scope (single owner across `pdd lint` and `--diff`) | Prompts own production modules, not test files. |
| `prompt-dependency-cycle` | `warn` | Prompt `## Dependencies` links in scope | No cycle across `## Dependencies` (`link.inDependencies`) edges (prose navigation links outside `## Dependencies` never create false cycles). |
| `inverted-native-only-dependency` | `warn` | Prompt `## Dependencies` graph in scope (single deduplicated owner with transitive DFS) | Checkable prompt does not depend directly or transitively on a `kind: native-only` prompt via `## Dependencies`. |
| `scenario-oversized` | `warn` | Candidate scenario JSON in scope | Scenario stays within `max_steps` (default `15`) and `max_world_bytes` (default `16384`) via [Scenario size hygiene](scenario-hygiene.prompt.md). |
| `svg-invalid-viewbox` | `warn` | Linked `.ui.svg` drawings in scope | Valid finite `viewBox` (positive dims, `>= 1e-3`, `<= 1_000_000`, aspect ratio `<= 50:1`). |
| `product-prompt-inventory-drift` | `warn` | `product/plan.md` when present | `product/plan.md ## Prompts` agrees with disk. |
| `product-boundary-unwired` | `warn` | `product/plan.md` when present | Declared boundary operation in `product/plan.md ## Boundaries` has a consumer prompt. |
| `prompt-missing-title` | `warn` | `.prompt.md` in scope | Prompt starts with a top-level `# <Title>` heading. |

## Offline prompt health

Apply these advisory rules to readable UTF-8 `.prompt.md` files in lint scope, including `prompts/modules/`, using the existing safe read limits. Thresholds are strict upper limits except for the minimum number of sibling files. Report at most one finding per rule per prompt. A finding uses the usual `warn` severity and leaves the exit code unchanged unless configured as `error`.

| Rule ID | Trigger and guidance | `lint.prompt_health` keys |
| --- | --- | --- |
| `prompt-oversized` | More than 32,768 UTF-8 bytes or 500 lines. Call out prompts at or above 64 KiB. Suggest decomposing the module into a pure decision core or linking shared records from `contracts/<topic>.md#section`. | `max_bytes`, `max_lines` |
| `prompt-dense-prose` | A prose paragraph or list item exceeds 1,500 Unicode characters, or a prompt over 16,384 bytes averages over 220 UTF-8 bytes per nonblank prose line. Exclude ATX headings, explicitly delimited Markdown tables, and fenced code from prose. Count wrapped prose within each paragraph or list item, joining trimmed lines with a space. Suggest shorter prose, Markdown tables, or Mermaid diagrams. | `max_prose_chars`, `dense_min_bytes`, `max_mean_prose_bytes` |
| `prompt-minified-json` | A line in a `json` fence exceeds 500 Unicode characters after trimming indentation and trailing whitespace. Suggest a concise Markdown table or a linked contract section. | `max_json_line_chars` |
| `prompt-duplicated-block` | At least three distinct prompts in the same directory share three consecutive nonblank prose or field-list lines after whitespace normalization, or the same set of two or more fields in fenced top-level closed JSON Schema records (`additionalProperties: false`). Ignore prose in dependency sections, headings, and `$contract` references. Compare visible sibling prompts even for targeted lint and report only in-scope prompts. Suggest extracting a `### record_name` section in `contracts/<domain>.md`, linking to its heading under `## Dependencies`, and declaring cross-part boundaries under `## Boundaries` in `product/plan.md` for multi-part repos. | `min_duplicate_files` |

Use `lint.disable` to suppress rules and `lint.rules` to set `off`, `warn`, or `error`. Threshold overrides in `lint.prompt_health` are positive integers, with `min_duplicate_files` at least two. Missing values use the rule defaults. Unknown keys and invalid values produce `lint-config-invalid`. When lint enforces base trust, apply thresholds from the merge base and report differing working-tree thresholds as untrusted overrides.

## Project lint config (`src/core/lint/project-config.mjs`)

`loadProjectLintConfig` reads `pdd.json` `"lint"` only:
- Keep `lint.rules` (`{ "<code": "off" | "warn" | "error" }`), `lint.scenario` (`{ max_steps?, max_world_bytes? }`), and 7-line `lint.disable` read-compat.
- Gracefully ignore removed legacy keys (`commands`, `mutation_command`, `custom_rules`) with a 1-line note instead of breaking existing repositories.
- `loadBaseTrustedLintOverrides` reads merge-base `pdd.json` `"lint"` ONLY when `enforceBaseTrust: true` is explicitly requested (used by `pdd prove`; disabled in everyday `pdd lint --diff` so developers' local `pdd.json` edits work as expected).

## Everyday `--diff [BASE]` checks (`src/core/lint/test-inventory.mjs`)

- **Graceful base resolution (`resolveDiffBase`):**
  - Explicit `--diff <REF>`: resolve `<REF>^{commit}`; if invalid or in a 0-commit repo, return `invalidExplicitBase: true` so the CLI exits `2` (usage error, not `Lint FAILED`).
  - Implicit `--diff`: search `origin/HEAD`, `origin/main`, `origin/master`, `main`, `master`, branch upstream (`@{upstream}`), then `HEAD`.
  - 0-commit repo (unborn `HEAD`): compare against Git empty tree (`4b825dc642cb6eb9a060e54bf8d69288fbee4904`) + 1-line note (`Note: repository has no commits yet; linting all working-tree files.`).
  - 1-commit local repo / custom branch / detached `HEAD` with clean working tree and no parent commit: compare against Git empty tree + 1-line note (`Note: no default base branch found; linting initial commit files.`).
  - Shallow clone without common ancestor (`git merge-base` fails): fall back to comparing directly against the resolved base commit tip + 1-line note.
- Check only `diff-focus-only` and `diff-conflict-marker` (complete `<<<<<<<` / `=======` / `>>>>>>>` blocks, skipping Markdown code fences, covering `.prompt.md` and `user_stories/*.md`).
- Everyday `pdd lint --diff` contains ZERO Autopilot anti-tamper guards (shadow binaries live in `src/core/gate/prove-guards.mjs` for `pdd prove` and Autopilot `verify-gate.mjs`; no harness/snapshot edit nags, no `lint-config-untrusted`, no duplicate `misplaced-test-prompt`, and no empty stub arrays).

## Dependencies

- [Story structural lint](story-lint.prompt.md): `isLintableStoryPath` and `lintStory`.
- [Short scenario compiler](scenario-compile.prompt.md): `compileScenario`, `extractStoryCriteria`, `isShortScenarioDoc`, `needsScenarioCompile`, `parseExactScenarioJson`.
- [Scenario size hygiene](scenario-hygiene.prompt.md): `collectScenarioHygieneFindings` and `evaluateScenarioHygiene`.
- [File owner lookup](file-owner.prompt.md): `findTestPromptViolations`, `headerEntries`, `isTestOwnedPath`, and `resolveOwners`.
- [SVG layout lint](svg-layout.prompt.md): `collectSvgLayoutFindings` and `lintSvgLayouts`.
- [Product plans and progress](product.prompt.md): `auditProductPlan`.
