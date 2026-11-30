# Fast offline structural lint (`pdd-core lint`)

Own `crates/pdd-core/src/core/lint/mod.rs`, `crates/pdd-core/src/core/lint/rules.rs`, `crates/pdd-core/src/core/lint/config.rs`, and `crates/pdd-core/src/core/lint/diff_spotlight.rs`. Execute 100% offline, deterministic structural, Story, scenario/app-map, SVG wireframe, and `--diff [BASE]` lint with zero AI calls, zero network calls, zero file writes, and zero catastrophic-backtracking regexes.

## Domain decisions

- **Unified offline handler (`pdd-core lint` and `pdd-core lint --local`):**
  - Both bare `pdd-core lint` and `pdd-core lint --local` execute the exact same deterministic offline lint engine (`local_only: true`, 0 AI calls, 0 network calls).
  - Resolve canonical Git root via `git.files`; outside a Git repository write `"pdd lint works inside a Git repository.\n"` to stderr and exit `2` with zero file reads.
  - Upfront `LintScope` resolution separates the complete Git-visible lookup index (so unchanged peer prompts/files always resolve cleanly) from the reporting target scope:
    - Empty targets -> `full_repo: true`.
    - Explicit targets (`STORY|PROMPT...`) -> match exact paths, directory prefixes, `.`, or Story/scenario/prompt basename slugs into their linked closure; any unmatched target returns `exit_code: 2` with `unmatched[]` and stderr diagnostic before linting.
    - `--diff [BASE]` -> inspect `BASE..WORKTREE` changes (failing closed with `diff-base-unavailable`, exit `1` when base is unavailable), exclude deleted working-tree paths from live lookups while following old paths on renames/deletions so broken references to deleted/renamed prompts are caught.
- **Deterministic structural & diff rules (strictly linear-time regexes via Rust `regex` NFA + `is_safe_regex_pattern` `<= 512` chars):**

| Rule code | Default | Target | Invariant |
| --- | --- | --- | --- |
| `lint-config-invalid`, `lint-config-untrusted` | `error` (non-suppressible) | `pdd.json`, `rules/lint/*.json` | Valid JSON, non-symlink regular files, `<= 100` custom rules, safe regexes, bounded globs; in `--diff`/`prove`, working-tree edits cannot weaken merge-base config |
| `prompt-frontmatter-invalid` | `error` | Prompts in scope | Valid YAML frontmatter (`kind: native-only` requires non-empty `reason`; unknown `kind` or unclosed/malformed frontmatter refused) |
| `broken-prompt-header` | `error` | Production code 4 KiB headers | Every explicit `Prompt:` / `Generated from` header names an existing Git-visible `.prompt.md` file (path-only; ignores legacy sha256 staleness) |
| `broken-dependency-link` | `error` | Prompt `## Dependencies` | Every relative Markdown link resolves to an existing Git-visible file or directory |
| `inverted-native-only-dependency` | `error` | Checkable prompts in scope | A checkable prompt MUST NOT depend on a `kind: native-only` prompt under `## Dependencies` (invert so `native-only` links the checkable prompt) |
| `native-only-unknown-port` | `error` | `kind: native-only` prompts | Every `<port>.<op>` wired in a `native-only` prompt matches a port declared on linked checkable prompts |
| `story-missing-criteria`, `story-broken-prompt-ref` | `error` | Stories in scope | Valid `## Acceptance criteria` with `>= 1` item and zero broken `.prompt.md` links (delegated to [Story lint](story-lint.prompt.md)) |
| `compact-scenario-compile`, `invalid-scenario-json`, `invalid-app-map-json` | `error` | Scenario & app-map JSONs in scope | Valid JSON syntax, valid `schema_version` (Short JSON / `program-scenario.v1` / `app-map.v1|v2`), every referenced `prompt_path`/`entry_path` exists in Git-visible files (delegated to [Discovery](discovery.prompt.md)) |
| `diff-base-unavailable`, `diff-focus-only`, `diff-conflict-marker`, `diff-shadow-bin`, `misplaced-test-prompt` (in `--diff`) | `error` | `--diff [BASE]` | Valid local merge base; no `.only`/`fit(`/`fdescribe(`/`@pytest.mark.only` in tests; no `<<<<<<<`/`=======`/`>>>>>>>` conflict markers in non-doc files; no shadow binaries in `node_modules/.bin/`, `.venv/bin/`, `venv/bin/`; no misplaced test prompts |
| `prompt-dependency-cycle`, `prompt-larger-than-code`, `duplicate-owner`, `misplaced-test-prompt` (repo-wide), `native-only-contract-incomplete`, `prompt-code-fence-length`, `prompt-code-fence-total`, `prompt-missing-title`, `prompt-missing-dependencies`, `prompt-missing-diagram`, `story-generic-role`, `story-vague-criterion`, `story-bloated-criteria`, `story-too-long`, `story-unbound-criteria`, SVG wireframe advisories (`viewBox`, `bounds`, `overlap`, controls, labels, regions) | `warn` | PDD files in scope | Advisory checks: `prompt-larger-than-code` fires when owned code `>= 25` lines and prompt prose lines `>=` code lines; `duplicate-owner` fires strictly for 2+ explicit `binding`/`header` owners on a non-test file; SVG checks delegated to [SVG lint](svg-lint.prompt.md). Warnings alone NEVER exit `1` unless promoted in trusted config. |

- **4-part diagnostics:** format every `error` finding (and every `warn` finding with a `fix`) using `format_teaching_diagnostic` (`Location`, `[code]`, `Fix:`, `Rerun:`).
- **Output & exit codes:**
  - When `json` is `true` and `output` is non-null, set `stdout` to the exact serialized single-line JSON string of `output` followed by `\n` (containing all literal `problems` and `warnings` strings — never a placeholder or variable reference) and `stderr` to `""`.
  - Clean run (`0` errors, `0` warnings) sets `summary_line` to `"Local lint: 0 errors, 0 warnings. (0 AI calls, 0 network calls)"` (singular/plural exact: `<E> error(s), <W> warning(s)`), `state: "passed"`, `lint_state: "passed"`, `ok: true`, `exit_code: 0`.
  - Any hard error sets `ok: false`, `exit_code: 1`, `state: "failed"`, `lint_state: "failed"`, prints problems to stderr (in text mode).
  - Unmatched targets or outside Git sets `ok: false`, `exit_code: 2`, `state: "not run"`, `lint_state: "not run"`, prints diagnostic to stderr.
  - Handle `EPIPE` cleanly with exit `0`.

## Public contract

- `runLocalLint({ cwd, words, diff?, baseRef?, local?, json }) -> { exit_code: 0 | 1 | 2, stdout: string, stderr: string, output: LocalLintReport | null }`:
  - `LocalLintReport` (`schema_version: "pdd.local-lint.v1"`):
    - `schema_version`: `"pdd.local-lint.v1"`
    - `ok`: `boolean`
    - `repo`: `string`
    - `exit_code`: `0 | 1 | 2`
    - `state`: `"passed" | "failed" | "not run"`
    - `lint_state`: `"passed" | "failed" | "not run"`
    - `local_only`: `true`
    - `local_scope`: `{ full_repo: boolean, prompts: string[], stories: string[], tests: string[], diff_base: string | null }`
    - `summary_line`: `string`
    - `warnings`: `string[]`
    - `problems`: `string[]`
    - `findings`: `{ path: string, line: integer, code: string, category: string, severity: "warn" | "error", message: string, formatted: string }[]`
    - `rows`: `string[]`
    - `unmatched?`: `string[]`
  - Uses injected read ports `git.files({ root: cwd })`, `git.diffSpotlight({ root: cwd })`, and `fs.readFile({ path: "<cwd>:<repoRelativePath>" })`.

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `is_secret_path`, `is_test_owned_path`, `is_test_prompt_path`, `matches_glob`, `format_teaching_diagnostic`, `resolve_default_base_ref`.
- [Discovery and scenario preflight](discovery.prompt.md): `match_tests`, `parse_prompt_metadata`, `preflight_scenario_json`, `preflight_app_map_json`.
- [File owner lookup](owner.prompt.md): `resolveOwners`.
- [Story lint](story-lint.prompt.md): `is_lintable_story_path`, `lint_story`.
- [SVG wireframe lint](svg-lint.prompt.md): `lintSvgDocument`, `lintScreenDesign`.

## Tier-0 offline lint parity (`pdd 0.1.56+`)

- Output exact `pdd.local-lint.v1` JSON keys: `schema_version`, `ok`, `exit_code`, `local_only`, `summary_line` (`"Lint OK|FAILED: N prompt(s), M story/scenario(s), K app-map(s), J drawing(s) validated offline (E error(s), W warning(s))"`), `counts` (`prompts`, `stories`, `scenarios`, `app_maps`, `drawings`), `problems`, `warnings`, `findings`, and optional `diff` in `--diff` mode.
- When invoked outside a Git repository with `--json`, emit valid `pdd.local-lint.v1` JSON on stdout with `ok: false, exit_code: 2` and empty stderr.
- Align Tier-0 structural checks with living `pdd` (`inverted-native-only-dependency`, `prompt-dependency-cycle`, `prompt-missing-dependencies`, `prompt-missing-title`, `broken-dependency-link`, `broken-relative-link`, `scenario-oversized`, `product-prompt-inventory-drift`, `story-missing-criteria`, `diff-shadow-bin` with accurate `.venv/bin/` Python virtual environment diagnosis); omit retired pre-Tier-0 noisy checks (`native-port-parity`, `port-declarations`, prose-to-SVG control matching).
- Follow all relative Markdown `.prompt.md` links (outside code fences, inline code spans, HTML comments, frontmatter, Runtime interface blocks, and `## Caller navigation` / `## Consumer navigation` sections) when detecting `prompt-dependency-cycle` via deterministic depth-first search, deduplicating by reporting edge.
- Enforce `scenario-oversized` thresholds of 15 steps and 16384 serialized state bytes (`initial_world` plus `seeds`), matching `pdd.json` defaults.
- Audit `product/plan.md` `## Prompts` inventory drift even when the repository has zero on-disk prompts.
- Preserve Git `changedEntries` (`status`, `oldPath`, `newPath`) in exact diff-then-untracked order in `--diff --json`.
- Run structural `.ui.svg` XML/security/viewBox/link-syntax validation (`svg_lint::validate_svg_structural` via `roxmltree`, rejecting malformed XML, DTD/XXE, unsafe elements/attrs, external stylesheet resources, invalid `viewBox`, and plain Markdown SVG links outside `## Dependencies`), app-map stylesheet checks, and story-reachable native-only link advisories into `warnings` (outside `findings`), and count only PDD scenario JSON documents in `counts.scenarios`.
- In `--diff` mode, expand touched production code files to their owning Git-visible `.prompt.md` files (via `// Prompt:` headers and `pdd-bindings.json`) so owning prompts and their linked drawings are linted.
- Classify `[diff-shadow-bin]` hits by source (`tracked`, `untracked`, `on-disk` core runtime shadow binary, or `diff`) and never flag gitignored third-party binaries inside `node_modules/.bin/` or `.venv/bin/`.
- Keep `LintConfig` fields encapsulated inside `impl LintConfig` with zero external field leaks.
