# Test selection by PDD file names and affected dependency graph

Pair PDD Stories with scenario JSON files by filename, resolve CLI selector words for `pdd test`, `pdd lint`, and direct `pdd <PROMPT.md|STORY>`, select affected native test files from changed files, and explain empty-repository discovery results. Name pairing opens zero `*.json` files, while affected native test selection reads source imports and scenario links only through repository or injected ports.

## Dependencies

Node `node:path` (`basename`, `posix`), `node:fs`, and `node:child_process` (`execFileSync`) supply path operations and default local repository file/diff ports when callers omit injected `ports`.

## Domain decisions

### Test name rule

The tests of Story `S` (`user_stories/**/S.md`) are Git-visible regular files `S.json` and `S.<variant>.json` in any folder named `test` or `tests` at any depth (`tests/S.json`, `tests/runtime/S.json`, `runtime/tests/S.json`, `tests/S.empty-shop.json`).

- **Story file (`isStoryPath`):** Path ending in `.md` with `user_stories` in its directory components whose basename is neither `PLAN.md` nor `README.md` (case-insensitive).
- **Acceptance heading (`hasAcceptance`):** Delegated to `hasAcceptanceHeading` (`src/shared/story-criteria.mjs`), detecting line-starting `## Acceptance` or `## Acceptance Criteria` (case-insensitive, horizontal spaces or tabs only) across LF, CRLF, lone CR, mixed endings, or optional leading UTF-8 BOM.
  - A Story without an acceptance heading still claims tests matching its basename (avoiding orphans) while never receiving a `has no test` warning.
- **Candidate test-folder JSON (`isCandidateScenarioJsonPath` in `src/shared/test-paths.mjs`):** Path ending in `.json` with `test` or `tests` as any directory component, excluding:
  - non-scenario subdirectories beneath the innermost `test`/`tests` directory: `fixtures`, `__fixtures__`, `mocks`, `__mocks__`, `snapshots`, `__snapshots__`, `data`, `testdata`, `golden`, `cassettes`;
  - dotfiles, native case manifests (`cases.json`, `*-cases.json`, `*.cases.json`), app-maps (`app-map.json`, `*.app-map.json`), and `pdd.json`;
  - project/tooling configs: `tsconfig*.json`, `jsconfig.json`, `package.json`, `package-lock.json`, `npm-shrinkwrap.json`, `composer.json`, `biome.json`, `deno.json`, `jsr.json`, `eslint.json`, `prettier.json`, `vitest.json`, `jest.json`, `babel.json`, `firebase.json`, `firestore.indexes.json`, `vercel.json`, `netlify.json`, `wrangler.json`.
  - Nested projects with their own inner `test/` or `tests/` directory still pair normally.
- **`expectedTestPath(storyPath)`:** Returns `<dir>tests/<S>.json`, where `<dir>` is the path prefix before the Story's nearest `user_stories` directory (empty at repo root) and `<S>` is the Story basename without `.md`.
- **Pairing and orphan check (`matchTests`):** Test-folder file `N.json` fits Story `N` and every Story `S` where `N` is `S.<variant>`. One fit pairs by name alone (never opening matched files to hide broken/oversized scenarios); two or more fits (`tests/a.b.json` with Stories `a` and `a.b`) is a conflict and PDD never picks one.
- For zero fits, when `options.root` or `options.readFile` is supplied, inspect via `isPddScenarioJsonFile` (bounded safe `O_NOFOLLOW` and `O_NONBLOCK` read in `src/shared/test-paths.mjs`).
  - Mark as orphan only if it has PDD scenario structure (`prompt-runtime.program-scenario.*` / `pdd.scenario.*` schema, PDD `steps`, or `story_path` without native `cases: [...]` or `app-map` schema); else keep pure path-based orphan classification.

| Names found | Result | Line (without `Warning: ` prefix unless noted) |
|---|---|---|
| A Story and its files, each basename used once | Paired tests | none |
| A Story name with no matching file and not claimed by a multi-Story conflict | Untested | `<story> has no test: expected <expectedTestPath(story)> (or <S>.json in any test or tests folder).` |
| Test-folder JSON files fitting no Story name | Orphans | Per file: `<file> matches no Story (user_stories/**/N.md).` Summary (`orphanSummary(orphans)`): for 1 file `Warning: <line>`; for `K > 1`, `Warning: K JSON files in test folders match no Story (the tests of user_stories/**/S.md are S.json and S.<variant>.json). pdd test --files lists them.` |
| Two or more files sharing `<name>.json` for one Story | Conflict | `<story> has N files named <name>.json: <files>. Keep one.` |
| A file fitting two or more Story names, or multiple Story files sharing a Story name that has test files | Conflict | `<files> match[es] N Stories: <stories>. Rename one.` |

- Sort lists ASCII-lexicographically; join three or more items with `, ` and final ` and `.
- `matchTests` returns `{ tests, untested, orphans }`: `untested` sorted by `storyPath` (`{ story, storyPath, line }`); `orphans` sorted by `path` (`{ path, line }`).
  - `tests` is sorted by `path` (`{ path, files, story, storyPath, storyPaths, problem }` where `path` is `files[0]`, `storyPath` is the single Story path or `null` on multi-Story collision, and `problem` is the conflict sentence or `null`).

### Selector words and native Story descriptors (`selectTests`)

- Empty `words` returns `{ selected: [...found.tests], unknown: [], untested: [] }` (without `nativeSelections`).
- Strip leading `./` from each word and preserve `found.tests` order without duplicates.
  - Match a discovered test on `test.path`, any member of `test.files`, `test.storyPath`, any member of `test.storyPaths`, `test.story`, test basename without `.json`, any `test.storyPaths` basename without `.md`, `.` (all tests), or a non-escaping directory prefix (`word` neither `..` nor `../...`, path starting with trimmed dir + `/`).
- When `native` is `true`, also match `found.nativeSelections` (`{ storyPath, story, section }`) by `storyPath`, `story`, `.`, or bounded directory prefix.
  - Resolve each unique native Story's single local `[...](REL#native-validation-profile-ID)` link relative to `storyPath`, require a `.prompt.md` target, and capture `{ tests: [storyPath, promptPath] }` via injected `captureSource` (throwing an unbound-port `Error` if omitted).
  - Rethrow source/workspace boundary errors (`PreflightError` or numeric `exitCode`); convert missing/ambiguous links, non-prompt targets, or ordinary capture errors into `{ storyPath, promptPath, profileId, reason }`; return `{ storyPath, promptPath, profileId, sourceReferences: captured.files }` on success.
- Words with neither test nor native hits check `found.untested` by `storyPath` or `story`: matches append `item.line` to `untested` (never `unknown`); otherwise append original `raw` word to `unknown`. Return `{ selected, nativeSelections, unknown, untested }` for nonempty `words`.

### Empty-repository explanation (`whyNoTests`)

- Require `ports.allowsPath(root, path)` (and `ports.discoverTests(root, [...visible])` when `found` is omitted), throwing a clear unbound-port `Error` if missing.
- Filter `visible` via `ports.allowsPath(root, path)` and sort. Collect lines in order: `found.untested` lines, `found.orphans` lines, and `PDD prompts must end in .prompt.md: rename <path> to <path>.md.` for each `*.prompt` file. Plain `*.prompt.md` files without Runtime interface blocks emit no diagnostic.
- Return at most `5` lines; when more exist, return the first `5` followed by `…and N more`. Open zero JSON files.

### Affected native test selection

```mermaid
flowchart TD
  Chg["Changed files"] --> Trig{"Global suite trigger?"}
  Trig -- "Yes" --> Full["Run full test suite"]
  Trig -- "No" --> Map["Direct, stem, import, and contract mapping"]
  Map --> Prod{"Any changed prod file unmapped?"}
  Prod -- "Yes" --> Full
  Prod -- "No" --> Sel["Return selected tests and summary"]
```

- **Runnable test entries (`isRunnableTestPath`):** Normalize `\` to `/` and reject absolute, drive-letter, UNC, and `..` paths.
  - Accept safe repo-relative paths outside `src/`, `node_modules/`, `.git/`, `dist/`, `build/`, `vendor/`, `fixtures/`, and `helpers/` matching `*.test.*` or `*.spec.*` across `js`, `mjs`, `cjs`, `jsx`, `ts`, `mts`, `cts`, `tsx`.
- **Global full-suite fallback (`classifyGlobalSuiteTrigger`):** Normalize `\` to `/` and return `mode: "full"` (`selectedTests = totalTests`) ONLY when changed files cannot be determined safely, contain unsafe traversal, or touch:
  - `global-test-helper`: `test/helpers/**`, `tests/helpers/**`, `__tests__/helpers/**`, `test/fixtures/**`, `tests/fixtures/**`, `__tests__/fixtures/**`, or root test setup preload files;
  - `package-config`: `package.json`, lockfiles (`package-lock.json`, `npm-shrinkwrap.json`, `pnpm-lock.yaml`, `yarn.lock`, `bun.lock`, `bun.lockb`), `pdd.json`, `pdd-bindings.json`, `tsconfig*.json`, `jsconfig.json`, `.npmrc`, `.nvmrc`, `.node-version`, or test runner configs;
  - `core-shared-infrastructure`: `bin/**`, shared suite runners (`src/test-suite-*.mjs` and their prompts), `src/runtime-seam.mjs` and its prompt, or caller-declared `coreInfrastructure` paths.
- **Affected graph resolution (`selectAffectedTests`):** Normalize `\` across `files` and `changedFiles` (defaulting to Git branch diff against `baseRef` plus working-tree changes via `ports.readChangedFiles`), discover `totalTests` from `options.files` or `ports.listFiles`, and inspect files via `ports.readFile`:
  - *Direct and stem matches:* Select changed existing runnable tests directly; for changed code (`src/**`, `lib/**`, `app/**`), prompts (`prompts/**/*.prompt.md`), Stories (`user_stories/**/*.md`), and scenarios, select runnable tests matching `<stem>.test.*`, `<stem>.<variant>.test.*`, or `<stem>-<suffix>.test.*` (normalizing `_` and `-`).
  - *Reverse-import lexing:* Lex JS/TS with comment, string, `/…/` regex-literal, and nested `` `…${…}…` `` template-interpolation awareness across code and non-global test helpers.
  - Extract relative `import`, `export * from`, `export { … } from`, two-statement `import … from` + `export { … }` re-exports, dynamic `import()`, `require()`/`req()`, and `new URL(..., import.meta.url)` specifiers.
  - *Transitive propagation and hubs:* Propagate across affected code and local test helpers to runnable `test/` files; track unresolved relative targets so deleted modules still select importers.
  - Bound fan-out at untouched dispatcher hubs (`outgoingSrcImports >= dispatcherImportThreshold`, default `12`) while bridging `export *`, aliased 1- or 2-statement re-exports, and shared symbols through hubs and helpers.
  - *Zero-test production fallback:* When a changed production module still yields `0` tests, bridge through reached dispatcher hubs (matching specific stem-part tests and hub-importing tests referencing its stem/subcommand, else direct test importers of those hubs).
  - Fall back to `mode: "full"` (`unmapped-code-change`) if any changed `src/**`, `lib/**`, or `app/**` path still yields `0` tests.
  - *Prompt contracts:* Map changed `prompts/**/*.prompt.md` to owned code (`Prompt:`/`Generated from` headers, `pdd-bindings.json`, stem matches), scenario `entry_path` tests, path-referencing tests, and existing prompt contract tests under `test/` or `test/core/lint/` (frontmatter, ownership, authoring/repo hygiene lint).
  - *Story contracts:* Map `user_stories/**/*.md` and scenario JSONs to paired Story/replay/formal, path-referencing, and Story lint/discovery tests under `test/` or `test/core/lint/`.
  - *Doc and skill contracts:* Map `docs/**` (and root `README.md`, `RUNBOOK.md`, `AGENTS.md`, `CLAUDE.md`) to `docs*`/`runbook*`, path-referencing, and guide-parity tests; map `skills/**` to `*skill*`/`runbook*`/authoring/setup and path-referencing tests. Include existing `smokeTests`.
- **Reporting (`formatAffectedTestsSummary`):** `summary` always states `selectedCount` vs `totalCount`: `Affected tests: selected K of M test files (...)` or `Affected tests: running full suite (M of M test files; fallback: REASON).`.

## Operations

Owned module: `src/test-selection.mjs`

| Constant | Value |
|---|---|
| `NO_TESTS` | `"No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. See skills/pdd/references/stories.md."` |

| Operation | Input | Output | Errors |
|---|---|---|---|
| `isStoryPath` | `path` | Boolean | None |
| `hasAcceptance` | Story Markdown text | Boolean | None |
| `expectedTestPath` | `storyPath` | Expected test JSON path | None |
| `orphanSummary` | `orphans` | Single summary warning string | None |
| `matchTests` | `storyPaths`, `files`, `options = {}` | `{ tests, untested, orphans }` | None |
| `selectTests` | `found`, `words = []`, `{ native = false, captureSource } = {}` | `{ selected, unknown, untested }` (plus `nativeSelections` for nonempty `words`) | `Error`, `PreflightError` |
| `whyNoTests` | `root`, `visible`, `found`, `ports = {}` | Array of up to `5` diagnostic lines (plus optional `…and N more`) | `Error` |
| `isRunnableTestPath` | `path` | Boolean | None |
| `classifyGlobalSuiteTrigger` | `changedFiles`, `options = {}` | Global trigger classification | None |
| `selectAffectedTests` | `options = {}`, `ports = {}` | `{ mode, selectedTests, totalTests, selectedCount, totalCount, changedFiles, smokeTests, fallbackReason, fallbackCategory, reasons, summary }` | None |
| `formatAffectedTestsSummary` | `plan` | Formatted summary string | None |

## Caller navigation

[PDD to Runtime seam](runtime-seam.prompt.md) supplies these functions to `@promptdriven/runtime-client` as ports, and binds preflight's `captureSource`, `discoverTests`, and workspace path check when pdd callers invoke `selectTests` or `whyNoTests`.

<details><summary>Runtime interface</summary>

```json
{"kind":"native-only","status":"draft","prose_sha256":"8ec688bfeb82647e1635c31538032c9d33d0edd7e4e889fab890aad8b2f7a1c7","reason":"Exposes synchronous host-bound callbacks for native Story capture, repository import-graph inspection, and pure path-matching functions consumed across pdd and Runtime ports."}
```
</details>
