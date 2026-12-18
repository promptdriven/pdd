# Repo hygiene and offline PDD lint

Runs offline structural lint, contract anchor and product boundary verification, diff spotlight checks, and local preflight in under a second with zero AI or network calls.

Broken dependency links, missing contract anchors, or boundary crossings waste time if they surface only during hosted runs or code review. Fast offline checks report structural defects with a file, line, rule code, and fix advice.

**In short**
- Starts when a person, AI lint, or `pdd prove` runs offline lint on the repository, explicit targets, or a Git diff.
- Limits: scans the first `4 KiB` of code files for `Prompt:` headers, validates `contracts/` links and `#section` anchors, checks `.ui.svg` drawings and scenario compilation, and runs with `0` AI or network calls.
- When it says no: lint errors go to `stderr`. Errors or an exceeded warning limit give `Lint FAILED: ...` on `stdout` and exit `1`. Invalid flags, bad `--diff REF`, unmatched targets, or discovery failures exit `2`.

![Inputs, outputs and dependencies of cli/repo-hygiene-lint](../../.pdd/cards/cli/repo-hygiene-lint.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `load_project_lint_config` | `{ root: text, enforce_base_trust: bool, base_ref? }` | `{ rules, disable, deny, ignore_paths, notes }` | `pdd-config-invalid` | `fs.read`, `git.exec` |
| `resolve_lint_scope` | `{ root: text, targets: text[], diff_base?, no_git: bool }` | `{ visible_files, scoped_prompts, scoped_stories, scoped_scenarios, diff_info? }` | `invalid_diff_base`, `unmatched_target` | `git.exec`, `lint_files.walk` |
| `run_offline_lint` | `{ cwd: text, targets: text[], diff_base?, no_git: bool, json: bool, metrics: bool, max_warnings? }` | `{ ok: bool, exit_code: int, summary_line, counts, findings: LintFinding[], problems, warnings, metrics? }` | `discovery_failed`, `invalid_args` | `lint-exit-status.lint_exit_status`, `story-lint.lint_story`, `scenario-compile.compileScenario`, `svg-layout.collect_svg_layout_findings`, `arch-graph.derive_arch_graph`, `fs.read` |

## External ports

- `fs.read` takes `{ path }` with an absolute file path and returns `{ value }`. A regular file has `value: { kind: "file", content: text }`. An absent file returns null as the value.
- `lint_files.walk` takes the absolute root as `{ path }` and returns `{ paths }` with absolute file paths when `no_git` is true. Lint reports paths relative to the root.
- `git.exec`

## Dependencies

- [Lint exit status](lint-exit-status.prompt.md)
- [Story and scenario plan](story-test-plan.prompt.md)
- [Story structural lint](story-lint.prompt.md)
- [Short scenario compiler](scenario-compile.prompt.md)
- [File owner lookup](file-owner.prompt.md)
- [SVG layout structural lint](svg-layout.prompt.md)
- [Architecture graph](arch-graph.prompt.md)
- [Runtime upload scope](runtime-upload-scope.prompt.md)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [ArchGraphSnapshot](../../contracts/lint-and-prove.md#archgraphsnapshot)

</details>

## Linting a diff with Clara

Clara edits a record heading in `contracts/cli.md` and runs `pdd lint --diff main`. The linter builds one reporting scope containing `contracts/cli.md` plus every prompt linking that `#anchor`, while keeping the full repository index so unchanged peer links stay valid. It checks links, contract anchors, Stories, scenarios, boundaries, and local preflight in under a second with zero AI or network calls. Finding zero errors, it prints `Lint OK: ...` to `stdout` and exits `0`.

## Deterministic rules

**Offline lint reports mechanical defects and documented Prompt Interpreter admission failures.**

- Read prompt and Story Markdown as UTF-8. Report unresolved conflict markers and unclosed code fences. Use `conflict-marker` for unresolved markers in changed files during `--diff`.
- Read JSON syntax in `pdd.json` and Story scenarios. Validate `lint`, `verify`, and `runtime` (`runtime.root` and `runtime.upload_allowlist`) settings in `pdd.json`. Use the verification recipe rules for both `verify.checks` and `verify.paths`. Retired formal target settings in existing projects produce a suppressible `retired-verify-key` warning. Malformed active settings still fail. Accept previous rule names in `ignore` and `lint.ignore` as aliases for current codes. Project rule overrides apply before counting warnings. Offline lint runs at the full repository root and does not hide local repository files behind `pdd.json` `runtime` upload scoping.
- Check exact-case links under `## Dependencies`. Other relative links are checked when their targets are prompts, Markdown contracts, Stories, or `.ui.svg` drawings. Non-`## Dependencies` relative links whose raw or resolved path starts with an entry in `lint.allowed_external_link_prefixes` do not report `broken-relative-link`; `## Dependencies` links are never exempted and still fail with `broken-dependency-link`. Validate contract anchors, dependency cycles, and the direction of dependencies on `kind: native-only` prompts. Validate frontmatter and each checkable prompt's `64 KiB` contract budget even when no Story uses it. A `native-only` declaration in a runtime interface inside `<details>` has the same budget exemption as frontmatter.
- Report `native-only-stale-path` as a configurable warning at each line of a scoped `kind: native-only` prompt that cites a missing or mis-cased repository artifact. Check concrete repo-relative paths with a file extension in inline code against the full visible workspace index and exact-case paths on disk. Skip fenced code, comments, globs, URLs, placeholders, planned, illustrative, and historical references, and the `Dependencies` and `Caller navigation` sections. A path must start under a known top-level repository directory unless an `Own` statement explicitly claims it. Apply workspace and lint path exclusions. Report the actual spelling when a case mismatch is found and suggest updating or restoring a missing reference.
- Read ownership from supported comment headers within the first `4 KiB` of code files, including files with preambles. Report missing prompt targets and conflicting owners. Honor the workspace's allowed paths.
- When `product/plan.md` exists, check prompt inventory and declared product boundaries. Resolve Markdown boundary links from the plan's location or the workspace root for repository paths such as `prompts/cart.prompt.md` and preserve their section anchors.
- When `product/plan.md` `## Boundaries` declares a non-wildcard row `| From | To | ... |` where `From != To` and both `From` and `To` have at least one runnable (non-`native-only`) `.prompt.md` in their part folder (from `product/map.md` `## Parts`, or `prompts/<part>/` when `product/map.md` is absent), check whether any runnable prompt in `From` links any runnable prompt in `To` under `## Dependencies` in the derived architecture graph. If zero prompts in `From` link any prompt in `To`, emit one `boundary-unlinked-prompts` warning per `(From, To)` pair at the first matching boundary row in `product/plan.md`, suggesting linking the real target prompt under `## Dependencies` instead of mocking it via `## External ports`. Skip wildcard (`all` or `*`) rows, unbuilt parts with zero runnable prompts, and purely `native-only` parts.
- Check every selected `.ui.svg` for valid XML and allowed SVG content, including standalone drawings. Skip `.pdd/` and fixture subprojects. Report a missing or invalid `viewBox` as a warning.
- Identify UI screen prompts outside `.pdd/` and fixture subprojects: non-`native-only` `.prompt.md` files that either reference a `.ui.svg` under `## Appearance` or define a `## Controls` section. A UI screen prompt is a root/entry UI screen when no other UI screen prompt in the repository links it under `## Dependencies` (child/detail screens linked by a parent UI screen are exempt). For each scoped root UI screen targeted by at least one Story scenario JSON in the repository (via top-level `entry_path` or a step's `entry_path`), check whether at least one step targeting it across all Story scenarios has `op` or `operation` equal to `"render"` with an empty initial state (omitted `input`, `input: null`, `input: {}`, or an `input` object whose `state` is omitted, `null`, or `{}`). If zero steps check a fresh empty open, emit one `ui-missing-fresh-open` warning on line `1` of the root UI screen prompt, suggesting adding a fresh-open `render` (`{"state": {}}`) step so dead-end opening screens are caught automatically.
- Both `boundary-unlinked-prompts` and `ui-missing-fresh-open` default to `warn` severity, allow exit `0` on plain `pdd lint`, count toward `--max-warnings` and `--fail-on-warning`, and obey `pdd.json` rule overrides and `lint.ignore_paths`.
- Use the same Story pairing and coverage rules as `pdd test`. Sibling scenarios cover named criteria together. Compatible legacy scenarios emit one migration warning, which stays visible and does not count toward the offline warning limit. Check scenario syntax, selector objects, JSON Pointers, simulation bindings, and state container types. Resolve local `$seed` documents for state validation and report a missing seed as `seed-file-missing`. Use explicit call and port declarations to identify missing simulation bindings.
- Check `Calls` syntax and targets using declared interfaces. Recognize headings such as `### Peer calls from dispatch`. Report malformed references against `## Interface (Calls)`.
- In `--diff`, report focused tests in changed files and an unavailable Git base. Read Git data with hooks, fsmonitor, external diff, and text conversion disabled.

A local generated card link in a prompt whose SVG is missing produces a `prompt-card-missing` warning with `run pdd draw` as the fix. Plain `pdd lint` exits `0` when that warning is its only finding. Other broken relative links keep their normal severity. For prompt-card images, lint can find an existing card under `.pdd/cards/` even before it is added to Git.

For example: if a prompt links `../../contracts/cli.md#missing` on line `22`, lint emits `prompts/cli/demo.prompt.md:22 [contract-anchor-missing]` with `Fix:` and `Rerun: pdd lint`.

## Loading config, scoping files, and running checks

### `load_project_lint_config`

**Loads `pdd.json` lint overrides (including `lint.allowed_external_link_prefixes`) from disk, or strictly from `base_ref` when `enforce_base_trust` is `true`.**

For example: when `pdd prove` runs with `enforce_base_trust: true`, disabling a rule or adding `lint.allowed_external_link_prefixes` in the working tree's `pdd.json` cannot weaken the merge-base rule set.

The proof runner owns enforcement against lint overrides changed on a branch and shadow binaries. The lint loader supplies the selected config and validation errors.

It says no when:

- `pdd.json` contains malformed JSON → `invalid-json`
- `pdd.json` has invalid lint or verification settings → `pdd-config-invalid`

### `resolve_lint_scope`

**Builds one upfront reporting scope (full repo, explicit targets, or `BASE..WORKTREE` diff closure) while keeping the full repository lookup index so unchanged peer links never false-fail.**

Outside Git or with `no_git: true`, it falls back to a `.gitignore`-aware, symlink-safe filesystem walk. Diff closure includes deleted and renamed old paths plus prompts linking a changed contract via `#anchor`. Secret files and `fixtures/` are excluded unless explicitly targeted.

For example: passing `no_git: true` together with `diff_base: "main"` says no immediately because a Git diff cannot be resolved without Git.

It says no when:

- `diff_base` cannot be resolved in Git or is combined with `no_git: true` → `invalid_diff_base`
- an explicit target path matches no visible file → `unmatched_target`

### `run_offline_lint`

**Plain lint, advisory AI lint, and prove share the offline structural checks.**

The summary is `Lint OK: ...` on a pass and `Lint FAILED: ...` on a failed check. Errors always fail with exit `1`. Warnings allow exit `0` by default. With `--max-warnings <N>`, the command exits `1` once the count of non-advisory offline warnings exceeds the nonnegative integer `N`. `--fail-on-warning` sets a limit of `0`. When both flags are supplied, the stricter limit applies. Warnings retain their severity, and the limit applies before AI review starts. Hidden `--metrics --json` adds per-prompt byte and line counts.

The `legacy-criteria` warning follows the same `pdd.json` rule suppression as other lint warnings. Suppressing it leaves coverage errors visible.

For example, one offline warning passes with `--max-warnings 1` and fails with `--fail-on-warning`. With `--json`, the failed gate reports `ok: false` in the `pdd.local-lint.v1` object alongside the warning count.

It says no when:

- repository discovery fails or cannot enumerate visible files → `discovery_failed` (exit `2`)
- incompatible flags are passed (such as `--no-git` with `--diff`) → `invalid_args` (exit `2`)
