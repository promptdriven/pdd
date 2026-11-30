# Offline PDD discovery, frontmatter parsing, and scenario/app-map preflight

Own `crates/pdd-core/src/core/discovery.rs` and `crates/pdd-core/src/core/scenario_preflight.rs`. Provide the single native Rust authority for Story/test discovery and pairing by filename, prompt YAML frontmatter and `## Dependencies` link extraction, compact Short JSON and `v1` scenario preflight, and `app-map.v1|v2` preflight. Pure module: zero filesystem I/O, zero network or AI calls.

## Domain decisions

- **Story & test discovery by filename (`match_tests`):**
  - *Story path (`is_story_path`):* canonical `.md` path with `user_stories` as a directory component whose basename is neither `PLAN.md` nor `README.md` (case-insensitive).
  - *Acceptance heading (`has_acceptance_heading`):* line-starting `## Acceptance` or `## Acceptance criteria` (case-insensitive, spaces/tabs only) outside Markdown code fences and HTML comments. Extract `title` from the first `# ` heading outside fences/comments.
  - *Story criteria (`extract_story_criteria`):* extract numbered items (`1.`, `1)`) under `## Acceptance criteria` (or top-level bullets `-`/`*`/`+` when no numbered items exist), outside fences and HTML comments. Compute `criterion_content_id(text, story_path)` as `"ac-sha256-" + hex(sha256(story_path + "\0" + text))[0..48]`.
  - *Test-folder JSON (`is_test_folder_json`):* canonical `.json` path with `test` or `tests` as any directory component, excluding non-scenario subdirs (`fixtures`, `__fixtures__`, `mocks`, `__mocks__`, `snapshots`, `__snapshots__`, `data`, `testdata`, `golden`, `cassettes`) beneath the innermost `test`/`tests` directory and excluding standard config filenames (`tsconfig*.json`, `jsconfig.json`, `package.json`, `package-lock.json`, `npm-shrinkwrap.json`, `composer.json`, `biome.json`, `deno.json`, `jsr.json`, `eslint.json`, `prettier.json`, `vitest.json`, `jest.json`, `babel.json`).
  - *Pairing rule:* test file `N.json` fits Story `S` (`user_stories/**/S.md`) when `N == S` or `N` starts with `"S."` (`S.<variant>.json`).
    - 1 fit & unique basename -> paired test `{ path, files, story, story_path, story_paths, problem: null }`.
    - 0 fits -> orphan `{ path, line: "<path> matches no Story (user_stories/**/<N>.md)." }`.
    - Unified polyglot scenario JSON classification: exclude non-scenario test subdirectories (`fixtures`, `__fixtures__`, `mocks`, `__mocks__`, `snapshots`, `__snapshots__`, `data`, `testdata`, `golden`, `cassettes`) and tooling or case-file JSON names (`cases.json`, `*-cases.json`, `*.cases.json`, `app-map.json`, `*.app-map.json`, `pdd.json`, dotfiles, package/lint/bundler configs). When inspecting an unmatched candidate on disk, only report it as an orphan when its bounded prefix looks like a PDD scenario document (scenario schema version, `story_path`, or `steps` with scenario fields) and not native cases or an app-map.
    - 2+ files with identical basename for one Story -> conflict `problem: "<story> has <K> files named <name>.json: <files>. Keep one."`.
    - File fitting 2+ Story names or duplicate Story basenames with tests -> conflict `problem: "<files> match[es] <K> Stories: <stories>. Rename one."`.
    - Story with acceptance heading and 0 matching tests -> `untested` entry `{ story, story_path, line: "<story> has no test: expected <expected_test_path(story)> (or <S>.json in any test or tests folder)." }`.
  - Sort all output lists ascending in ASCII-lexicographic order. Exclude `fixtures/` project trees when `exclude_fixture_projects` is `true`.
- **Prompt metadata & dependency parsing (`parse_prompt_metadata`):**
  - Strip optional leading UTF-8 BOM `\u{FEFF}` and normalize `\r\n` to `\n`.
  - *YAML frontmatter:* when line 1 is exactly `---`, scan until closing `---` line. Report `prompt-frontmatter-invalid` if unclosed, syntactically invalid key/value syntax, `kind` has an unsupported value (only `native-only` is valid), or `kind: native-only` omits or has a blank `reason`. Extract optional `ports` list when present.
  - *Embedded Runtime interface blocks:* detect HTML details blocks whose summary is `"Runtime interface"` containing a fenced `json` block outside normal code fences. `has_interface` is `true` iff exactly 1 valid block exists (`false` for 0 or multiple). Recognize JSON `"kind": "native-only"` alongside YAML frontmatter `kind: native-only` so `native_only` is `true` for either form. Extract `calls[].target` prompt paths when present.
  - *`## Dependencies` relative links:* scan lines strictly inside `## Dependencies` (until next `## ` heading, skipping code fences and HTML comments) for Markdown links `[text](target)`. Ignore remote URLs (`http://`, `https://`, `mailto:`) and pure `#fragment` anchors. Strip trailing `#fragment`, resolve relative to the prompt's directory, and record `{ line, raw_target, resolved_path, exists: resolved_path in visible_files, is_prompt: resolved_path.ends_with(".prompt.md") }`.
- **Scenario JSON preflight (`preflight_scenario_json`):**

| Schema / Construct | Accepted | Validation rules |
| --- | --- | --- |
| Compact Short JSON (omitted `schema_version` or `"pdd.scenario.short.v1"`) | Yes | Top-level `entry_path`, `seeds`, `initial_world` (default `{}`), `simulation`, `steps[]` (`id`/`step_id`, `op`/`operation`, `from`/`input`, `patch`, `set`, `error`/`expected_error`, `checks` map or array of tuples/objects); expand `$use`/`$from`/`$seed`/`$json`/`$step` macros with cycle detection (`seed-cycle`); emit non-breaking warning `patch-null-deletes-key` when `patch` sets a key to `null`; refuse unknown top-level/step keys, both `from` and `input`, unknown operators, invalid pointers, or missing `steps` |
| Full `v1` (`"prompt-runtime.program-scenario.v1"`) | Yes | Require non-empty `steps[]`; validate explicit `criteria` or bind omitted `criteria` from paired Story |
| Any other `schema_version` or invalid JSON | Refused | Emit refusal `{ path, code: "invalid-document" \| "invalid-json", section, message }` |

  - Verify every resolved `entry_path` / `steps[].entry_path` exists in `visible_files` as a `.prompt.md` file (refusal `entry-missing` otherwise), and check `story_path` matches paired Story when specified. Return sorted deduplicated `entry_paths[]`, `app_maps[]`, `refusals[]`, and `warnings[]`.
- **App-map JSON preflight (`preflight_app_map_json`):**
  - Discover non-fixture `app-map.json`, `app/maps/*.json`, and `app_maps` paths from scenario files.
  - Accept omitted `schema_version` (compact), `"prompt-runtime.app-map.v1"`, or `"prompt-runtime.app-map.v2"`; refuse other `schema_version` or invalid JSON.
  - Require non-empty `screens[]`; validate every screen's `prompt_path` exists in `visible_files`; validate optional `state_schema` is an object, `/state/...` pointers resolve against `state_schema`, and optional `timers[]` (`<= 16`, `interval_ms` in `1000..=3600000`, valid boolean `enabled_pointer`, safe integer `generation_pointer`, valid handler `prompt_path` in `visible_files`).

## Public contract

- `match_tests({ all_files, story_texts, exclude_fixture_projects }) -> { prompts: string[], stories: StoryInfo[], tests: TestPair[], untested: UntestedInfo[], orphans: OrphanInfo[], warnings: string[] }`
- `parse_prompt_metadata({ path, text, visible_files }) -> PromptMetadata`
- `preflight_scenario_json({ path, raw_text, story_path, story_text, visible_files }) -> ScenarioPreflight`
- `preflight_app_map_json({ path, raw_text, visible_files }) -> AppMapPreflight`

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `is_secret_path`.

## Moving-target parity notes

- Normalize CRLF (`\r\n`) and lone CR (`\r`) line endings before Story heading, acceptance-criteria, and frontmatter scanning.
- Reject `$step` references inside scenario `checks` during scenario preflight.
- Validate missing required top-level scenario keys (`schema_version`, `criteria`, `initial_world`, `steps`) in the `scenario` section before reporting unknown keys.
