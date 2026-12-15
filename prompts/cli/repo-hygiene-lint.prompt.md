# Repo hygiene and offline PDD lint

Runs offline structural lint, contract anchor and product boundary verification, diff spotlight checks, and local preflight in under a second with zero AI or network calls.

Broken dependency links, missing contract anchors, or boundary crossings waste time if they surface only during hosted runs or code review. Fast offline checks catch every structural defect locally with exact file, line, rule code, and fix advice.

**In short**
- Starts when a person, AI lint, or `pdd prove` runs offline lint on the repository, explicit targets, or a Git diff.
- Limits: scans the first `4 KiB` of code files for `Prompt:` headers, validates `contracts/` links and `#section` anchors, checks `.ui.svg` drawings and scenario compilation, and runs with `0` AI or network calls.
- When it says no: lint errors write to `stderr` with `Lint FAILED: ...` on `stdout` and exit `1`; invalid flags, bad `--diff REF`, unmatched targets, or discovery failures exit `2`.

![Inputs, outputs and dependencies of cli/repo-hygiene-lint](../../.pdd/cards/cli/repo-hygiene-lint.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `load_project_lint_config` | `{ root: text, enforce_base_trust: bool, base_ref? }` | `{ rules, disable, deny, ignore_paths, prompt_health, notes }` | `lint-config-invalid` | `fs.read`, `git.exec` |
| `resolve_lint_scope` | `{ root: text, targets: text[], diff_base?, no_git: bool }` | `{ visible_files, scoped_prompts, scoped_stories, scoped_scenarios, diff_info? }` | `invalid_diff_base`, `unmatched_target` | `git.exec`, `lint_files.walk` |
| `run_offline_lint` | `{ cwd: text, targets: text[], diff_base?, no_git: bool, json: bool, metrics: bool, with_preflight: bool }` | `{ ok: bool, exit_code: int, summary_line, counts, findings: LintFinding[], problems, warnings, metrics? }` | `discovery_failed`, `invalid_args` | `story-lint.lint_story`, `scenario-compile.compileScenario`, `scenario-hygiene.evaluateScenarioHygiene`, `file-owner.find_test_prompt_violations`, `svg-layout.collect_svg_layout_findings`, `arch-graph.derive_arch_graph`, `fs.read` |

## External ports

- `fs.read` takes `{ path }` with an absolute file path and returns `{ value }`. A regular file has `value: { kind: "file", content: text }`. An absent file returns null as the value.
- `lint_files.walk` takes the absolute root as `{ path }` and returns `{ paths }` with absolute file paths when `no_git` is true. Lint reports paths relative to the root.
- `git.exec`

## Dependencies

- [Story structural lint](story-lint.prompt.md)
- [Short scenario compiler](scenario-compile.prompt.md)
- [Scenario size hygiene](scenario-hygiene.prompt.md)
- [File owner lookup](file-owner.prompt.md)
- [SVG layout structural lint](svg-layout.prompt.md)
- [Architecture graph](arch-graph.prompt.md)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [ArchGraphSnapshot](../../contracts/lint-and-prove.md#archgraphsnapshot)

</details>

## Linting a diff with Clara

Clara edits a record heading in `contracts/cli.md` and runs `pdd lint --diff main`. The linter builds one reporting scope containing `contracts/cli.md` plus every prompt linking that `#anchor`, while keeping the full repository index so unchanged peer links stay valid. It checks links, contract anchors, Stories, scenarios, boundaries, and local preflight in under a second with zero AI or network calls. Finding zero errors, it prints `Lint OK: ...` to `stdout` and exits `0`.

## Deterministic rules

**Every error and fixable warning prints `path:line [code]`, the broken invariant, `Fix:`, and `Rerun:`, and project `pdd.json` settings (`lint.rules`, `lint.disable`, `lint.deny`, `lint.ignore_paths`) adjust rule severities without ever inventing unverified findings.**

- Deterministic error rules: `broken-dependency-link` and `broken-relative-link` (exact letter case on disk, skipping GitHub `../../pull/` and `../../issues/`), `contract-anchor-missing` (using the shared Markdown section reader), `broken-prompt-header` (polyglot first-`4 KiB` `Prompt:` and `Generated from` scan), `truncated-markdown-fence`, `conflict-marker` and `diff-conflict-marker` (ignoring code fences), `story-missing-criteria`, `compact-scenario-compile`, `pdd-no-story`, `interface-stale`, `invalid-json`, `file-not-utf8` (explicitly flagging non-UTF-8 or NUL bytes), `lint-config-invalid`, `svg-invalid-xml`, `svg-unsafe-content`, and `diff-focus-only` (JS/TS `.only`, `fit`, `fdescribe`; Python `@pytest.mark.only`; Ruby RSpec `focus: true`).
- Deterministic warning rules: `truncated-markdown-table`, `story-no-criteria`, `story-unbound-criteria`, `duplicate-owner`, `misplaced-test-prompt` (reported at the exact declaration line), `prompt-dependency-cycle` (one warning per strongly connected component across `## Dependencies`), `inverted-native-only-dependency` (checkable prompt depending on `kind: native-only`), `scenario-oversized`, `svg-invalid-viewbox`, `diff-legacy-prompt` (changed `*.prompt` files), `prompt-missing-title`, `cli-version-drift`, `invalid-cli-version-constraint`, and product boundary rules from `arch-graph.derive_arch_graph` (`product-prompt-inventory-drift`, `product-boundary-violation`, `boundary-contract-one-sided`, `world-key-undeclared`).

A local generated card link in a prompt whose SVG is missing produces a `prompt-card-missing` warning with `run pdd draw` as the fix. Plain `pdd lint` exits `0` when that warning is its only finding. Other broken relative links keep their normal severity. For prompt-card images, lint can find an existing card under `.pdd/cards/` even before it is added to Git.

For example: if a prompt links `../../contracts/cli.md#missing` on line `22`, lint emits `prompts/cli/demo.prompt.md:22 [contract-anchor-missing]` with `Fix:` and `Rerun: pdd lint`.

## Loading config, scoping files, and running checks

### `load_project_lint_config`

**Loads `pdd.json` lint overrides from disk, or strictly from `base_ref` when `enforce_base_trust` is `true`.**

For example: when `pdd prove` runs with `enforce_base_trust: true`, disabling a rule in the working tree's `pdd.json` cannot weaken the merge-base rule set.

It says no when:

- `pdd.json` contains malformed JSON or unknown/invalid lint rule settings → `lint-config-invalid`

### `resolve_lint_scope`

**Builds one upfront reporting scope (full repo, explicit targets, or `BASE..WORKTREE` diff closure) while keeping the full repository lookup index so unchanged peer links never false-fail.**

Outside Git or with `no_git: true`, it falls back to a `.gitignore`-aware, symlink-safe filesystem walk. Diff closure includes deleted and renamed old paths plus prompts linking a changed contract via `#anchor`. Secret files and `fixtures/` are excluded unless explicitly targeted.

For example: passing `no_git: true` together with `diff_base: "main"` says no immediately because a Git diff cannot be resolved without Git.

It says no when:

- `diff_base` cannot be resolved in Git or is combined with `no_git: true` → `invalid_diff_base`
- an explicit target path matches no visible file → `unmatched_target`

### `run_offline_lint`

**Runs the unified offline structural, boundary, diff, and optional preflight checks for `pdd lint`, `pdd lint --ai`, and `pdd prove`, emitting `pdd.local-lint.v1` JSON under `--json`.**

The `legacy-criteria` warning follows the same `pdd.json` rule suppression as other lint warnings. Suppressing it leaves coverage errors visible.

Plain `pdd lint` (`with_preflight: true`) runs structural rules plus local runtime preflight, reporting runtime refusals as errors and runtime warnings as `runtime-warning`, while suppressing duplicate preflight refusals on structurally invalid scenarios. Buffered structural runs for `pdd lint --ai` and `pdd prove` set `with_preflight: false`.

Exit status is `0` when zero errors occur (`Lint OK: ...` on `stdout`), `1` when any error occurs (errors on `stderr`, `Lint FAILED: ...` on `stdout`), and `2` on invalid flags, bad `--diff REF`, unmatched targets, or discovery failures. Hidden `--metrics --json` adds per-prompt byte and line counts.

For example: running `pdd lint --json` on a clean repository writes one `pdd.local-lint.v1` JSON object with `ok: true` to `stdout`, empty `stderr`, and exit `0`.

It says no when:

- repository discovery fails or cannot enumerate visible files → `discovery_failed` (exit `2`)
- incompatible flags are passed (such as `--no-git` with `--diff`) → `invalid_args` (exit `2`)
