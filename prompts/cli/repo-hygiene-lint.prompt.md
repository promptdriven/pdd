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
| `resolve_lint_scope` | `{ root: text, targets: text[], diff_base?, no_git: bool }` | `{ visible_files, scoped_prompts, scoped_stories, scoped_scenarios, diff_info? }` | `invalid_diff_base`, `unmatched_target` | `git_files.list`, `git.exec`, `lint_files.walk` |
| `run_offline_lint` | `{ cwd: text, targets: text[], diff_base?, no_git: bool, json: bool, metrics: bool, max_warnings?, fix?: bool, no_fix?: bool, ci?: bool, slice_worker?: bool }` | `{ ok: bool, exit_code: int, summary_line, counts: { prompts: int, stories: int, tests: int, drawings: int }, findings: LintFinding[], problems, warnings, infos?, notes?, metrics?, fixes_applied? }` | `discovery_failed`, `invalid_args` | `git_files.list`, `prompt-draw.draw_paths_in`, `lint-exit-status.lint_exit_status`, `story-lint.lint_story`, `scenario-compile.compileScenario`, `svg-layout.collect_svg_layout_findings`, `arch-graph.derive_arch_graph`, `slice-plan.plan_slices`, `file-owner.find_test_prompt_violations`, `fs.read` |
| `apply_safe_lint_fixes` | `{ root: text, target_prompts: text[], visible_files: text[], no_git: bool, explicit_fix?: bool }` | `{ fixes_applied: { code: text, path: text, description: text }[] }` | `io_error` | `prompt-draw.draw_paths_in`, `fs.read`, `fs.write` |
| `check_diff_tamper` | `{ gitattributes: { path: text, before: text, after: text }[], numstat: text[] }` | `{ warnings: LintFinding[] }` | — | — |

## External ports

- `fs.read` takes `{ path }` with an absolute file path and returns `{ value }`. A regular file has `value: { kind: "file", content: text }`. An absent file returns null as the value.
- `lint_files.walk` takes the absolute root as `{ path }` and returns `{ paths }` with absolute file paths when `no_git` is true. Lint reports paths relative to the root.
- `fs.write` takes `{ path, file }` with an absolute file path and saves `file: { kind: "file", content: text }`.
- `git_files.list` takes the absolute Git root as `{ root }` and returns `{ files, sparse_exclusions }` as repository-relative path lists.
- `prompt-draw.draw_paths_in` receives `{ cwd, paths, check: false, theme: "auto" }` for lint fixes. `cwd` is the absolute root and `paths` lists the scoped prompts relative to that root. Uses the default output directory and returns the renderer's card report.
- `git.exec`

## Dependencies

- [Lint exit status](lint-exit-status.prompt.md)
- [Deterministic prompt card renderer](prompt-draw.prompt.md)
- [Story and scenario plan](story-test-plan.prompt.md)
- [Story structural lint](story-lint.prompt.md)
- [Short scenario compiler](scenario-compile.prompt.md)
- [File owner lookup](file-owner.prompt.md)
- [SVG layout structural lint](svg-layout.prompt.md)
- [UI screen links](ui-screen-connectivity.prompt.md)
- [Architecture graph](arch-graph.prompt.md)
- [Parallel slice planner](slice-plan.prompt.md)
- [Runtime upload scope](runtime-upload-scope.prompt.md)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [ArchGraphSnapshot](../../contracts/lint-and-prove.md#archgraphsnapshot)
- [SlicePlan](../../contracts/lint-and-prove.md#sliceplan)

</details>

## Linting a diff with Clara

Clara edits a record heading in `contracts/cli.md` and runs `pdd lint --diff main`. The linter builds one reporting scope containing `contracts/cli.md` plus every prompt linking that `#anchor`, while keeping the full repository index so unchanged peer links stay valid. It checks links, contract anchors, Stories, scenarios, boundaries, and local preflight in under a second with zero AI or network calls. Finding zero errors, it prints `Lint OK: ...` to `stdout` and exits `0`.

## Deterministic rules

**Offline lint reports a problem only when the files prove it, in any project and any language.**

- A check may compare facts: a file exists, a file parses, two prompts own the same file, a file is too big.
- A check may read PDD's own format: section names, tables, links, `pdd.json`, Stories, and tests.
- A check must not decide from a list of words, file types, or screen names. It must not search ordinary text for words, or guess what a test will do.
- A question that needs judgment belongs to `pdd lint --ai`. That review gives advice and never fails the run.

For example, "this link goes to a missing file" is a fact. "This is the home screen, because its file is named `home`" is a guess.

A `pdd.json` setting for a check that no longer exists is accepted and has no effect.

The checks are:

- Read prompt and Story Markdown as UTF-8. Report unresolved conflict markers and unclosed code fences. Use `conflict-marker` for unresolved markers in changed files during `--diff`.
- Read JSON syntax in `pdd.json` and Story scenarios. Validate `lint`, `verify`, `runtime` (`runtime.root`, `runtime.upload_allowlist`, and `runtime.include`), and optional multi-surface UI entry declarations (`entries` as an array or object of safe repo-relative `.prompt.md` paths, and `surfaces` as an array or object of safe repo-relative directory roots, `.prompt.md` entry paths, or objects declaring at least one of `root`, `entry`, or `entries`) in `pdd.json`. When a legacy root `pdd-source.json` exists, emit a suppressible `deprecated-source-config` warning guiding maintainers to move `"include"` into `"runtime.include"` in `pdd.json` and remove `pdd-source.json`, while validating its syntax and path safety (`invalid-json` or `pdd-config-invalid` on malformed, non-regular, oversized, unreadable, or symlinked files). Standard repositories without `pdd.json` or `pdd-source.json` produce zero config warnings. Use the verification recipe rules for both `verify.checks` and `verify.paths`. Retired formal target settings in existing projects produce a suppressible `retired-verify-key` warning. Malformed active settings still fail. Accept previous rule names in `ignore` and `lint.ignore` as aliases for current codes. Project rule overrides apply before counting warnings. Offline lint runs at the full repository root and does not hide local repository files behind `pdd.json` `runtime` upload scoping.
- Check exact-case links under `## Dependencies`. Other relative links are checked when their targets are prompts, Markdown contracts, Stories, or `.ui.svg` drawings. Non-`## Dependencies` relative links whose raw or resolved path starts with an entry in `lint.allowed_external_link_prefixes` do not report `broken-relative-link`; `## Dependencies` links are never exempted and still fail with `broken-dependency-link`. Validate contract anchors, dependency cycles, and the direction of dependencies on `kind: native-only` prompts; links between UI screen prompts (`.ui.svg` under `## Appearance` or `kind: screen`) are lightweight navigation edges excluded from `prompt-dependency-cycle` detection while cycles involving any non-UI prompt still warn. Validate frontmatter (`kind: native-only`, `reason`, optional `owns`, optional `prompt_svg`, and `kind: screen` with optional `terminal: true`) and each checkable prompt's `64 KiB` contract budget even when no Story uses it. A `native-only` declaration in a runtime interface inside `<details>` has the same budget exemption as frontmatter.
- Report `native-only-stale-path` as a configurable warning at each line of a scoped `kind: native-only` prompt that declares a missing or mis-cased repository file. Check only frontmatter `owns:` entries and relative Markdown links that `broken-dependency-link`, `broken-relative-link`, and `prompt-card-missing` do not already check. Skip external URLs, root-relative URLs, and links that match `lint.allowed_external_link_prefixes`. Report the actual spelling when only the letter case is wrong. Never look for file names in other text, including text that starts with `Own`.
- Read ownership from supported comment headers within the first `4 KiB` of code files, including files with preambles. Report missing prompt targets and conflicting owners. Honor the workspace's allowed paths.
- When `product/plan.md` exists, check prompt inventory and declared product boundaries. Resolve Markdown boundary links from the plan's location or the workspace root for repository paths such as `prompts/cart.prompt.md` and preserve their section anchors.
- Offline lint separates findings into three clear diagnostic tiers matching [LintFinding](../../contracts/lint-and-prove.md#lintfinding): **`Error`** (`severity: "error"`, formatted `Error: ...`, printed to `stderr`, collected in `problems`, always exits `1`), **`Warning`** (`severity: "warn"`, formatted `Warning: ...`, printed to `stdout`, collected in `warnings`, counts toward `--max-warnings` and `--fail-on-warning`), and **`Info`** (`severity: "info"`, formatted `Info: ...`, printed to `stdout`, collected in `infos`, never counts toward warning counts, `--max-warnings`, or `--fail-on-warning`). Project `pdd.json` `lint.rules` accepts `"off" | "info" | "warn" | "error"`.
- When `product/plan.md` is in the resolved lint scope — specifically on full-repo lint (both Git and `--no-git`), `--contracts`, when `product/plan.md` or a parent folder containing it is explicitly targeted, or under `--diff` when `product/plan.md` is modified in the diff (skipping it when targeting unrelated files or a `--diff` that leaves `product/plan.md` untouched) — call `slice-plan.plan_slices` with `{ plan_text: content, plan_path: "product/plan.md", existing_stories }` (passing all visible Story paths in the workspace) and append every returned [LintFinding](../../contracts/lint-and-prove.md#lintfinding) object verbatim into `findings` (routing errors to `problems`, warnings such as `slice-overloaded` and `slice-stories-unparseable` to `warnings`, and info findings to `infos`) for `slice-duplicate-run`, `slice-unknown-need`, `slice-dependency-cycle`, and when the `Owns` column is declared: `slice-empty-owns`, `slice-invalid-owns-path`, `slice-claims-frozen-stage0`, `slice-owns-overlap`, `slice-stories-unparseable`, `slice-overloaded`. Existing repositories whose `product/plan.md` omits the `Owns` column (or has no `## Runs` table) stay 100% backward compatible with zero ownership findings.
- When `product/plan.md` `## Boundaries` declares a non-wildcard row `| From | To | ... |` where `From != To` and both `From` and `To` have at least one runnable (non-`native-only`) `.prompt.md` in their part folder (from `product/map.md` `## Parts`, or `prompts/<part>/` when `product/map.md` is absent), check whether any runnable prompt in `From` links any runnable prompt in `To` under `## Dependencies` in the derived architecture graph. If zero prompts in `From` link any prompt in `To`, emit one `boundary-unlinked-prompts` warning per `(From, To)` pair at the first matching boundary row in `product/plan.md`, suggesting linking the real target prompt under `## Dependencies` instead of mocking it via `## External ports`. Skip wildcard (`all` or `*`) rows, unbuilt parts with zero runnable prompts, and purely `native-only` parts.
- Check every selected `.ui.svg` for valid XML and allowed SVG content, including standalone drawings. Skip `.pdd/` and fixture subprojects. Report a missing or invalid `viewBox` as a warning.
- `boundary-unlinked-prompts` defaults to `warn` severity, allows exit `0` on plain `pdd lint`, counts toward `--max-warnings` and `--fail-on-warning`, and obeys `pdd.json` rule overrides and `lint.ignore_paths`.
- Use the same Story pairing and coverage rules as `pdd test`. Sibling scenarios cover named criteria together. Compatible legacy scenarios emit one migration warning, which stays visible and does not count toward the offline warning limit. Check scenario syntax, selector objects, JSON Pointers, simulation bindings, and state container types. Resolve local `$seed` documents for state validation and report a missing seed as `seed-file-missing`. Use explicit call and port declarations to identify missing simulation bindings. Compute real 1-based JSON line numbers from authored scenario files for both scenario lint and preflight refusals, resolving `entry-missing` target paths from the start of the refusal message (checking the step's own `entry_path` before top-level `entry_path`) with actionable nearest-match or `.prompt.md` suffix hints.
- Check `Calls` syntax and targets using declared interfaces. Recognize headings such as `### Peer calls from dispatch`. Report malformed references against `## Interface (Calls)`.
- In `--diff`, report focused tests in changed files, `dropped-negative-probes` whenever a scenario edit removes all negative or security probes from a surviving Story criterion, and an unavailable Git base. Read Git data with hooks, fsmonitor, external diff, and text conversion disabled, and pass `--attr-source=<base_sha>` on `git diff` calls so a candidate branch's `.gitattributes` cannot hide text diffs (fall back without `--attr-source` only when Git stderr reports an unknown option on older Git versions). Check changed diffs with `check_diff_tamper` for binary entries and diff-hiding `.gitattributes` edits, reporting each as a warning that fails closed under `--fail-on-warning` and `--max-warnings`.

Generated prompt cards (`.pdd/cards/*.prompt.svg`) stay strictly single-writer (never written by CI, scoped slice workers, sparse-excluded checkouts, or `--no-fix`). Offline lint separates findings into `Error` (`error`), `Warning` (`warn`), and non-blocking `Info` (`info`; project `pdd.json` `lint.rules` accepts `"off" | "info" | "warn" | "error"`). Plain local `pdd lint` (when `no_fix` is false/omitted, `ci` is false/omitted, `slice_worker` is false/omitted, not a scoped slice worker, not a sparse checkout, and not `--contracts`, `--graph`, `--remote`, `--ai`, or `pdd prove`) automatically applies safe, deterministic, zero-semantic-risk fixes (`prompt-card-sync` honoring sparse-card exclusions fail-closed, `trailing-newline` preserving CRLF/LF, `link-path-normalize`, and unambiguous `link-case-fix` when a single repo file matches case-insensitively) before linting, keeping prompt-prose edits (`ui-design-link`) and repo-root link rewrites (`relative-link-fix`) behind explicit `--fix` only. In read-only local checks (`--no-fix`, `pdd prove`, `pdd lint --ai`, or non-excluded sparse checkouts), missing or stale generated prompt cards emit per-file `info` findings (`prompt-card-missing` / `prompt-card-stale`, each including the `Run pdd lint --fix or run pdd draw` hint) preserved in `--json` `findings[]` while human-readable output (and `infos[]`) collapses distinct missing/stale cards into **one non-blocking `Info` summary line**: `Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this.` (singular) or `Info: <N> prompt cards are missing/stale. Run pdd lint --fix. CI checks this.` (plural), excluded from `warnings`, `--max-warnings`, and `--fail-on-warning` (so `--fail-on-warning` exits `0` when only card drift exists, unless explicitly promoted to `"warn"` or `"error"` in `pdd.json`). In **CI** (`CI` or `GITHUB_ACTIONS` truthy, or `ci: true`), `pdd lint` stays strictly read-only (writes `0` files) and defaults `prompt-card-missing` and `prompt-card-stale` to blocking `error` severity (failing with exit `1` unless overridden in `pdd.json`). Suppress card-drift findings and the `Info` summary completely — and never write `.pdd/cards/` (with plain `pdd lint` writing `0` files) — for scoped slice workers: when `PDD_SLICE_WORKER=1`/`true`/`yes` (or `slice_worker: true`), when the `.pdd` or `.pdd/cards` directory itself is excluded by sparse checkout (a per-file exclusion such as `.pdd/cards/catalog.prompt.svg` excludes only that specific card path, not unrelated local cards such as `.pdd/cards/game.prompt.svg`), or during non-CI scoped lint (`--diff` or explicit targets excluding `.pdd/`) in a multi-slice repo whose `product/plan.md ## Runs` declares an `Owns` column. If card freshness cannot be verified for a target (for example, an unreadable or non-regular output path), report a distinct non-blocking `prompt-card-check-failed` `Info` finding (superseding any provisional missing-link finding for that card and excluded from the missing/stale count) while continuing to check healthy targets. Other broken relative links keep their normal severity, and lint still finds existing cards under `.pdd/cards/` even before they are staged in Git.

For resolved non-image relative Markdown links outside fenced code blocks and inline code that carry `#fragment` anchors (excluding `.prompt.md` files and non-dependency links matching `lint.allowed_external_link_prefixes`), lint checks each fragment against the target file's ATX H1-H6 headings using GitHub-style slug, normalized title, collapsed-hyphen, and leading-identifier matching. HTML-only anchors (such as `<a id="...">`) and setext (underlined) headings are not matched as heading selectors. Links under `## Dependencies` to `contracts/` keep their `contract-anchor-missing` error and do not emit a second diagnostic. Every other unresolved Markdown fragment — including ordinary Markdown dependencies such as `docs/guide.md` — produces an `unresolved-markdown-fragment` warning at the 1-based line of the link, naming the link and fragment and stating which anchor forms are supported. This warning runs even when the target file is under 64 KiB or another link to the same file resolves.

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

## Checking a sparse checkout

**Offline lint checks the selected worktree and any dependencies required by its documents.** Skip absent tracked paths that Git marks `skip-worktree` during discovery. Include unignored untracked documents, and report genuine deletions of selected sources and broken references with the usual errors. A diff can still report a staged deletion or rename. If a selected prompt, Story, or test requires a path that Git excluded, report a failure naming the referring document and the excluded path, explain that it is missing from the sparse checkout, and suggest expanding the sparse checkout to include it or rerunning in a full checkout. Apply this to dependencies in Markdown, Story test and prompt references, and scenario entry prompts. Give the same guidance when an explicit target matches only excluded files.

When paths are excluded, print an informational `Sparse checkout` note with the number of excluded tracked paths, the scope covered, and the option to rerun in a full checkout for a repository-wide check. Include the note in `notes` for JSON output. The note does not count toward warning limits. The `counts` object gives the numbers of `prompts`, `stories`, `tests`, and `drawings` checked in the selected scope. With zero errors and no warning limit exceeded, report `0 errors` and exit `0`. A missing required dependency or a genuine selected deletion still exits `1`.

### `run_offline_lint`

**Plain lint, advisory AI lint, and prove share the offline structural checks.**

The summary is `Lint OK: ...` on a pass and `Lint FAILED: ...` on a failed check. Errors always fail with exit `1`. Warnings allow exit `0` by default. With `--max-warnings <N>`, the command exits `1` once the count of non-advisory offline warnings exceeds the nonnegative integer `N`. `--fail-on-warning` sets a limit of `0`. When both flags are supplied, the stricter limit applies. Warnings retain their severity, and the limit applies before AI review starts. Hidden `--metrics --json` adds per-prompt byte and line counts.

The `legacy-criteria` warning follows the same `pdd.json` rule suppression as other lint warnings. Suppressing it leaves coverage errors visible.

For example, one offline warning passes with `--max-warnings 1` and fails with `--fail-on-warning`. With `--json`, the failed gate reports `ok: false` in the `pdd.local-lint.v1` object alongside the warning count.

It says no when:

- repository discovery fails or cannot enumerate visible files → `discovery_failed` (exit `2`)
- incompatible flags are passed (such as `--no-git` with `--diff`, or `--fix` with `--no-fix`) → `invalid_args` (exit `2`)

### `apply_safe_lint_fixes`

**Applies safe, deterministic mechanical fixes on scoped `.prompt.md` files before re-running offline lint: plain local `pdd lint` runs the zero-semantic-risk subset by default (`explicit_fix: false`), explicit `--fix` (`explicit_fix: true`, default when omitted in direct calls) adds prompt-prose mechanical fixes, and `--no-fix`, CI, scoped slice workers, and sparse checkouts stay strictly read-only.**

It skips ignored paths, secrets, symlinks, non-UTF-8 files, and prompts containing unresolved conflict markers or unclosed code fences, then applies fixes in order:

1. **Mechanical link normalization:** on inline relative Markdown links outside frontmatter, fenced code blocks, and inline code spans, rewrite only unambiguous mechanical defects while preserving link labels, `#anchor` fragments, and titles: redundant `./`, `/./`, `/.`, or `\` path syntax resolving to an existing repo file (`link-path-normalize`) and exact-case mismatches with a single case-insensitive repo match (`link-case-fix`) run in both default and explicit `--fix` modes; repo-root-relative paths containing `/` whose target exists uniquely at repo root (`relative-link-fix`) run only when `explicit_fix` is true (`--fix`).
2. **Missing `product/design.md` link (`ui-design-link`, explicit `--fix` only):** only when `explicit_fix` is true (`--fix`), `product/design.md` exists as a regular visible file at repo root, and a scoped UI prompt (`prompts/**/*.prompt.md` referencing a `.ui.svg` outside code blocks) omits `product/design.md` in `## Dependencies`, insert `- [product/design.md](<rel>)` cleanly in `## Dependencies` (or insert `## Dependencies` right before `</details>`, or at EOF when neither exists). Default local `pdd lint` (`explicit_fix: false`) never edits prompt prose `## Dependencies`.
3. **Trailing newline normalization (`trailing-newline`):** ensure non-empty scoped `.prompt.md` files end with a newline (matching CRLF when present, else LF).
4. **Prompt card sync (`prompt-card-sync`):** invoke `prompt-draw.draw_paths_in` on scoped prompts (honoring sparse-checkout card exclusions fail-closed) so missing or stale `.pdd/cards/*.prompt.svg` cards and their prompt image links stay synchronized with the post-fix prompts.

Always sort `fixes_applied` ascending by `(path, code, description)` in ASCII lexicographical order (so `.pdd/cards/...` precedes `prompts/...`, and codes on the same prompt sort alphabetically) and deduplicate before returning. In `run_offline_lint`, default safe auto-fix (`explicit_fix: false`) runs automatically only when neither `--no-fix` nor `--fix` is passed, CI is not active, and the checkout is neither a scoped slice worker nor a sparse checkout (`sparse_exclusions` is empty); explicit `--fix` (`fix: true`) runs `explicit_fix: true` even in a sparse checkout, syncing cards for every scoped prompt whose target `.pdd/cards/<stem>.prompt.svg` is not excluded (skipping card writes only when a scoped slice worker or when `.pdd`, `.pdd/cards`, or that specific card path is sparse-excluded); and `--no-fix`, CI (`CI`/`GITHUB_ACTIONS` truthy or `ci: true`), scoped slice workers, `--contracts`, `--graph`, `--remote`, `--ai`, and `pdd prove` perform `0` writes. It never weakens lint rules and never edits Stories, scenario JSON tests, contracts, `pdd.json`, source code, missing contract anchors, nonexistent link targets, ambiguous case collisions, or security and SVG rules. After applying fixes, `run_offline_lint` re-enumerates visible files, re-runs full offline lint, and returns the post-fix exit code. In `--json` mode, `pdd.local-lint.v1` emits valid JSON with zero non-JSON stdout lines and includes `fixes_applied` (sorted ascending by `(path, code, description)`) whenever `--fix` is set (`[]` when no fixes were needed) or default auto-fix applied at least one fix. In text mode, each applied fix prints `Fixed: <path> [<code>] <description>` to `stdout` before the lint summary. The same invocation reports each synced SVG with `prompt-card-sync` and ends with the post-fix `Lint OK` and `0 errors` when clean. Running again on an already-clean prompt performs zero writes (and returns `fixes_applied: []` with `--fix`).

It says no when:

- a scoped file cannot be read or written safely (for example, a symlink traversal is detected) → `io_error`

### `check_diff_tamper`

**Inspects changed `.gitattributes` files and `git diff --numstat -z` records to warn about binary diff entries and diff-hiding attribute changes.**

For each entry in `gitattributes` (root `.gitattributes` or nested `**/.gitattributes`), parse lines after trimming leading and trailing ASCII whitespace, skipping blank lines and lines starting with `#`. A rule line has a pattern followed by one or more whitespace-separated attribute tokens. Treat a token as risky when it equals `binary`, `-diff`, or `merge=binary`, or starts with `diff=`, `textconv=`, or `filter=`. Ignore benign tokens such as `linguist-generated=true`, `text=auto`, and `eol=lf`. A candidate branch can mask source edits by adding those risky tokens, so collect the multiset of `(pattern, token)` pairs in `before` and `after` and emit one warning with code `diff-gitattributes-tamper`, category `diff gate`, severity `warn`, and rerun `pdd lint --diff` (at the 1-based line number of the added rule in `after`, with `path` set to the file path) for each risky `(pattern, token)` added in `after` beyond its count in `before`. Modifying an existing rule from `diff=a` to `diff=b` introduces `(pattern, diff=b)` and warns; keeping an unchanged risky line or adding only benign tokens warns `0` times.

For `numstat`, inspect the NUL-split tokens from `git diff --numstat -z --find-renames`. A binary entry starts with `"-\t-\t"`. When a non-binary entry ends with a tab and contains two tabs total (the Git `-z` rename/copy format `<add>\t<del>\t`), skip the following two path tokens (`old_path` and `new_path`) so a renamed text file whose path begins with `"-\t-\t"` is never misread as a binary entry. For a binary entry, when the remainder after `"-\t-\t"` is non-empty, that remainder is the path. When the remainder is empty (the Git `-z` rename/copy format), consume the next two tokens as `old_path` and `new_path` and report `new_path` when non-empty (otherwise `old_path`, skipping the entry if both are empty). Emit one warning with code `diff-binary-entry`, category `diff gate`, severity `warn`, rerun `pdd lint --diff`, and `line: 1` for each reported binary path. Non-binary entries such as `"3\t1\tsrc/app.rs"` produce `0` warnings. Return all emitted findings sorted by `path`, then `line`, then `code`.
