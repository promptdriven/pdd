# Repo hygiene and offline PDD lint

Own `src/repo-hygiene-lint.mjs` (thin facade), `src/core/lint/*.mjs` (including `scenario-compile-lint.mjs`), and `src/shared/glob-match.mjs`. Run offline, deterministic, structural PDD lint with zero AI calls, zero network calls, zero repository writes, zero `autopilot/` imports, and zero `runtime-seam` imports. Lint works the same for every PDD project: fixed rules report only file facts and what the PDD runtime refuses. They never judge wording or style. Semantic prose, clarity, and port-parity review belong in AI lint (`pdd lint --ai`), not offline regexes.

## Domain decisions

- **Native CLI preflight:** The Rust plain lint route uses its existing workspace file list to discover tests through `pdd_core::discovery`. Use the same preflight as the Rust test client, with interfaces optional. Select tests by the lint scope and skip fixtures. Report runtime refusal codes as errors and runtime warnings as `runtime-warning`. Apply the existing lint rule configuration. Group identical causes across tests and suppress errors on a test file that already has a structural error. On discovery failure, keep the structural result and add a note. The buffered structural route used for AI lint does not run preflight. Interface staleness comes from preflight.

- **Strict Layer-1 DAG:** `src/core/lint/*.mjs` imports only peer `src/core/lint/*`, Layer-1 core helpers (`file-owner`, `story-lint`, `product-documents`, `svg-layout`, `scenario-compile`), and Layer-0 `src/shared/*` (including `src/shared/test-paths.mjs` for the canonical `isCandidateScenarioJsonPath` / `NON_SCENARIO_JSON_NAME_RE` filter shared with `test-selection`, `lint-scope`, `pdd-cli`, and `autopilot/verify-gate`). Linear DP glob matching (`compileGlobMatcher`, `matchGlobSegments`, `normalizeGlob`, `MAX_GLOB_WILDCARDS`) lives in Layer-0 `src/shared/glob-match.mjs` so `changed-map`, `prove`, and `verify-paths` reuse it cleanly.
- **Workspace scope and safety:** Resolve `realRoot = realpathSync(root)`, list Git-visible paths once via `gitFiles(realRoot)` unless `files` is supplied, and when outside a Git repository (no `.git`) or when `--no-git` is passed without `--diff`, fall back cleanly to a `.gitignore`-aware, symlink-safe filesystem walk (`walkWorkspaceFiles`, skipping `.git/`, `node_modules/`, `build/`, `dist/`, `__pycache__/`, `.pytest_cache/`, `.venv/`, `venv/`, and `target/`). Combining `--no-git` with `--diff` exits `2`. Resolve `workspacePolicy` from `workspacePolicy` / `workspaceRoot` / `realRoot`, exclude secret paths (`isSecretPath`) and paths outside `workspace.allows`, and skip `fixtures/` unless explicitly selected. Open regular in-root files with `O_NOFOLLOW | O_NONBLOCK` and verify `dev`/`ino` parity without throwing on unreadable, escaping, symlinked, binary, or oversized files. Flag non-UTF-8 / NUL-byte (e.g., UTF-16) prompts and Stories explicitly with `file-not-utf8` instead of silently skipping them.
- **No-Git note:** When no Git file list is used, report that lint used files found on disk.
- **Single-pass I/O and upfront scope resolution (`src/core/lint/lint-scope.mjs`):** Build ONE upfront reporting scope before running checks while ALWAYS keeping the full repository lookup index for resolving prompt links, headers, dependencies, scenarios, and ownership (so unchanged linked prompts or files never trigger false missing-dependency or broken-header errors). Bare `pdd lint` uses full-repository scope. `pdd lint <targets...>` scopes strictly to targeted files plus their directly linked prompt/Story/scenario/owned-code/drawing closure without pulling in unrelated sibling Stories or untouched broken files. `pdd lint --diff [BASE]` computes `BASE..WORKTREE` changes FIRST (committed + staged + unstaged + untracked + renames/deletions), removes working-tree deleted paths from the live lookup index, follows **old paths on renames and deletions** so callers/headers/dependencies/scenarios referencing a deleted or renamed file ARE included in scope and flagged, and scopes ALL checks strictly to that closure. Share single-pass file caches across `lintRepoProject` and coded `.ui.svg` checks.
- **Polyglot `broken-prompt-header` discovery:** Discover files carrying `Prompt: ` or `Generated from ` headers across all languages (including `.asm`, `.s`, `.hs`, `.zig`, `.ex`, `.sql`, etc.) via `git grep -I -l --untracked -e 'Prompt: ' -e 'Generated from '` (falling back to a non-binary 4 KiB head scan when Git grep is unavailable or a custom `files` list is supplied), checking only the first 4 KiB header window of non-test, non-fixture, non-doc files.
- **Unified offline core (`runOfflineLintCore`):** `pdd lint`, `pdd lint --ai`, and `pdd prove` all call the same unified offline lint core (`runOfflineLintCore` / `lintRepoProject`), which runs all structural rules, coded `.ui.svg` checks (`svg-invalid-xml`, `svg-unsafe-content`, `svg-invalid-viewbox`, `svg-link-syntax`), compact-scenario compilation (`src/core/lint/scenario-compile-lint.mjs`), and `invalid-json` checks directly — with zero regex warning scraping and zero legacy `app-map-lint.mjs` or `scenario-lint.mjs` rules.
- **Runtime preflight parity (`ports.runtimePreflight`):** Plain `pdd lint` also reports what `pdd test` refuses before it sends anything. The CLI passes the Runtime client's local preflight in as a port, `ports.runtimePreflight = { findTests, preflight }` from [Runtime seam](runtime-seam.prompt.md); the core never imports the seam. Without the port (`pdd prove`, `pdd lint --ai`, and direct library callers) the core skips this step.
  - Call `findTests({ root, files, excludeFixtureProjects: true })` with the lint file list, then one `preflight({ root, found, selected, allowMissingInterfaces: true })`. `selected` holds the found tests outside `fixtures/`; for `pdd lint <targets>` and `--diff`, only tests whose scenario or Story is in the reporting scope.
  - Map each refusal to an `error` finding that keeps the runtime's own code (category `runtime preflight`). Map each runtime warning, which has no code, to a `warn` finding with code `runtime-warning`. Report one finding per cause. A cause is the code plus the message with its subject (the test and its Story) taken out, plus the location when the message names another file. Each finding names how many tests share it; different messages stay different findings. A refusal located at the refused test's own file is not repeated when offline lint already reports an `error` on that file.
  - The location is the first repository file that the message names, else the test path, at line `1`.
  - `lint.rules` severities and `lint.disable` apply to these codes like any other rule.
  - When the port throws, add one note (`Note: runtime preflight unavailable: <reason>`) and keep the offline findings.
- **4-part agent-teaching diagnostics:** Every `error` finding — and every `warn` finding that supplies a fix hint — includes location (`path:line [code]`), invariant violated, a concrete 1-line `Fix:` (citing `pdd` skill guide names or `pdd help prompting`, never fake repo-relative `skills/pdd/references/` paths), and a `Rerun:` command (default `pdd lint`).
- **Clean offline summary matching `pdd status`:**
  - Use real plurals and separate Stories and tests (`Lint OK: 3 prompts, 2 Stories, 2 tests, 1 drawing (0 errors, 0 warnings)`), omitting `drawings` when `0` and omitting `app-map(s)` completely. When `--diff` ran, note the resolved base or fallback note cleanly.
  - When `problems.length === 0`: print warnings (if any) and summary to `stdout` with empty `stderr` and exit `0`.
  - When `problems.length > 0`: print errors to `stderr`, print summary (`Lint FAILED: ...`) to `stdout`, and exit `1`.
  - Invalid explicit `--diff <BAD_REF>`, unmatched targets, or non-Git `--diff` exit `2`.
  - `--json` emits `{schema_version: 'pdd.local-lint.v1', ok, exit_code, local_only: true, summary_line, counts: {prompts, stories, tests, drawings, scenarios}, metrics?: {prompts: [{path, bytes, lines}]}, problems, warnings, findings, diff?, notes?}` (`scenarios` aliases `tests` for compatibility with existing JSON readers).
  - `metrics` appears only with the opt-in `--metrics` flag. `metrics.prompts` lists each prompt in scope, sorted by path, with its UTF-8 byte size and line count. It is information only: no warning, no limit, and no effect on the exit code.

## Built-in deterministic structural rules (100% coded, configurable via `lint.rules`)

| Rule ID | Default | Target | Invariant |
| --- | --- | --- | --- |
| `broken-dependency-link` | `error` | Prompt `## Dependencies`, `.prompt.md`, or `.ui.svg` links | Relative Markdown link (including `<my file.prompt.md>` spaces and NFC-normalized names on macOS) resolves to an existing Git-visible file or directory with exact letter case. |
| `broken-relative-link` | `error` | Other relative links in prompt prose (outside code fences and inline code spans) | Relative CommonMark link resolves to an existing Git-visible file or directory with exact letter case (allowing `<...>` spaces, NFC comparison on macOS `readdirSync`, and skipping GitHub shorthand `../../pull/` and `../../issues/`). |
| `broken-prompt-header` | `error` | Production code headers in scope (polyglot via `git grep -I -l --untracked` + head-scan fallback) | Every `Prompt: <path>` or `Generated from <path>` header points to an existing Git-visible `.prompt.md` file. |
| `truncated-markdown-fence` | `error` | `.prompt.md` and lintable Stories in scope | Every opened Markdown fenced code block (```` ``` ```` or `~~~`) has a matching closing fence before EOF. |
| `conflict-marker` / `diff-conflict-marker` | `error` | `.prompt.md`, lintable Stories (in plain `pdd lint` and `--diff`), and non-fixture text files in `--diff` | No complete `<<<<<<<` ... `=======` ... `>>>>>>>` merge conflict block (skipping Markdown code fences; never false-failing `.rst` `=======` underlines). |
| `story-missing-criteria` | `error` | Story in scope paired with a scenario JSON | Story targeted by a scenario JSON yields >= 1 criterion via `extractStoryCriteria` (the single parser shared with `scenario-compile.mjs`). |
| `compact-scenario-compile` | `error` | Candidate scenario JSON in scope (`scenario-compile-lint.mjs`) | Compact scenario JSON compiles cleanly through `compileScenario` without refusals. |
| `invalid-json` | `error` | `pdd.json`, `pdd-bindings.json`, candidate scenario JSONs, and `app-map.json` / `app/maps/*.json` when present | Every PDD JSON file lint reads parses as valid JSON. |
| `file-not-utf8` | `error` | `.prompt.md` and lintable Stories in scope | File contains valid UTF-8 text without NUL bytes / UTF-16 encoding. |
| `lint-config-invalid` | `error` | `pdd.json` `"lint"` | Valid JSON object shape for `lint.rules` and `lint.disable`. |
| `svg-invalid-xml` | `error` | Linked `.ui.svg` drawings in scope | Well-formed inert XML (allowing inert entity-free `<!DOCTYPE svg>`). |
| `svg-unsafe-content` | `error` | Linked `.ui.svg` drawings in scope | No `<script>`, `on*`, `<iframe>`, `<object>`, `<embed>`, `<foreignObject>`, or external URLs (allowing `data:image/*;base64,` URIs). |
| `diff-focus-only` | `error` | `--diff` touched test files | No executable focus-only test markers: JS/TS `.only(` and statement-start `fit`/`fdescribe` with a string/template first argument (`const m = fit(x, y)` passes), Python `@pytest.mark.only`, and Ruby RSpec `focus: true` or statement-start string-arg `fit`/`fdescribe`/`fcontext`. |
| Runtime refusal codes (for example `interface-stale`, `entry-missing`, `invalid-calls-syntax`, `unknown-target`) | `error` | Tests in scope, only when the CLI supplies `ports.runtimePreflight` | `pdd test` would not refuse the test before it sends anything (the runtime's own local preflight decides). |
| `runtime-warning` | `warn` | Tests in scope, only when the CLI supplies `ports.runtimePreflight` | Shows each warning of the runtime's local preflight once (for example oversized Story or large Story closure). |
| `truncated-markdown-table` | `warn` | `.prompt.md` and lintable Stories in scope | Fires only when the last non-blank line of the file is an unclosed pipe-table row in a closed-pipe table. |
| `story-no-criteria` | `warn` | Story in scope with NO paired scenario JSON | Story yields 0 criteria via `extractStoryCriteria` (prevents `user_stories/NOTES.md` from hard-failing). |
| `story-unbound-criteria` | `warn` | Story in scope paired with scenario JSON | Every Story acceptance criterion has >= 1 check in paired scenario JSON (`story-criteria-parity.mjs`). |
| `duplicate-owner` | `warn` | Owned production files in scope | At most one Git-visible prompt explicitly owns each non-test file via header or `pdd-bindings.json`. |
| `misplaced-test-prompt` | `warn` | Prompts in scope (single owner across `pdd lint` and `--diff`) | Prompts own production modules, not test files. |
| `prompt-dependency-cycle` | `warn` | Prompt `## Dependencies` links in scope | No cycle across `## Dependencies` (`link.inDependencies`) edges. Report one finding per cycle group (a strongly connected set of prompts) that holds a prompt in scope, at its first in-scope member by path, listing every member. Prose navigation links outside `## Dependencies` never create cycles. |
| `inverted-native-only-dependency` | `warn` | Prompt `## Dependencies` links in scope | A checkable prompt does not list a `kind: native-only` prompt directly under `## Dependencies`. Report each direct link once, at the link line. Do not report transitive paths: the direct link is the one cause to fix. |
| `svg-invalid-viewbox` | `warn` | Linked `.ui.svg` drawings in scope | Valid finite `viewBox` (positive dims, `>= 1e-3`, `<= 1_000_000`, aspect ratio `<= 50:1`). |
| `svg-link-syntax` | `warn` | Prompts linking `.ui.svg` drawings | `.ui.svg` linked via `![...]` or under `## Dependencies` so scoped uploads include it. |
| `product-prompt-inventory-drift` | `warn` | `product/plan.md` when present | `product/plan.md ## Prompts` agrees with disk. |
| `product-boundary-unwired` | `warn` | `product/plan.md` when present | Declared boundary operation in `product/plan.md ## Boundaries` has a consumer prompt. |
| `prompt-missing-title` | `warn` | `.prompt.md` in scope | Prompt starts with a top-level `# <Title>` heading. |

## Project lint config (`src/core/lint/project-config.mjs`)

`loadProjectLintConfig` reads `pdd.json` `"lint"` only:
- Keep `lint.rules` (`{ "<code": "off" | "warn" | "error" }`) and 7-line `lint.disable` read-compat.
- Gracefully ignore removed keys (`commands`, `mutation_command`, `custom_rules`, `scenario`) with a 1-line note instead of breaking existing repositories. Lint has no scenario size limits of its own: the runtime's own warnings (`runtime-warning`) show oversized scenarios.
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
- [File owner lookup](file-owner.prompt.md): `findTestPromptViolations`, `headerEntries`, `isTestOwnedPath`, and `resolveOwners`.
- [SVG layout lint](svg-layout.prompt.md): `collectSvgLayoutFindings` and `lintSvgLayouts`.
- [Product plans and progress](product.prompt.md): `auditProductPlan`.
