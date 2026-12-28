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
| `run_offline_lint` | `{ cwd: text, targets: text[], diff_base?, no_git: bool, json: bool, metrics: bool, max_warnings?, fix?: bool }` | `{ ok: bool, exit_code: int, summary_line, counts: { prompts: int, stories: int, tests: int, drawings: int }, findings: LintFinding[], problems, warnings, notes?, metrics?, fixes_applied? }` | `discovery_failed`, `invalid_args` | `git_files.list`, `prompt-draw.draw_paths_in`, `lint-exit-status.lint_exit_status`, `story-lint.lint_story`, `scenario-compile.compileScenario`, `svg-layout.collect_svg_layout_findings`, `arch-graph.derive_arch_graph`, `slice-plan.plan_slices`, `file-owner.find_test_prompt_violations`, `fs.read` |
| `apply_safe_lint_fixes` | `{ root: text, target_prompts: text[], visible_files: text[], no_git: bool }` | `{ fixes_applied: { code: text, path: text, description: text }[] }` | `io_error` | `prompt-draw.draw_paths_in`, `fs.read`, `fs.write` |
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
- [UI screen connectivity](ui-screen-connectivity.prompt.md)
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

**Offline lint reports mechanical defects and documented Prompt Interpreter admission failures.**

- Read prompt and Story Markdown as UTF-8. Report unresolved conflict markers and unclosed code fences. Use `conflict-marker` for unresolved markers in changed files during `--diff`.
- Read JSON syntax in `pdd.json` and Story scenarios. Validate `lint`, `verify`, `runtime` (`runtime.root`, `runtime.upload_allowlist`, and `runtime.include`), and optional multi-surface UI entry declarations (`entries` as an array or object of safe repo-relative `.prompt.md` paths, and `surfaces` as an array or object of safe repo-relative directory roots, `.prompt.md` entry paths, or objects declaring at least one of `root`, `entry`, or `entries`) in `pdd.json`. When a legacy root `pdd-source.json` exists, emit a suppressible `deprecated-source-config` warning guiding maintainers to move `"include"` into `"runtime.include"` in `pdd.json` and remove `pdd-source.json`, while validating its syntax and path safety (`invalid-json` or `pdd-config-invalid` on malformed, non-regular, oversized, unreadable, or symlinked files). Standard repositories without `pdd.json` or `pdd-source.json` produce zero config warnings. Use the verification recipe rules for both `verify.checks` and `verify.paths`. Retired formal target settings in existing projects produce a suppressible `retired-verify-key` warning. Malformed active settings still fail. Accept previous rule names in `ignore` and `lint.ignore` as aliases for current codes. Project rule overrides apply before counting warnings. Offline lint runs at the full repository root and does not hide local repository files behind `pdd.json` `runtime` upload scoping.
- Check exact-case links under `## Dependencies`. Other relative links are checked when their targets are prompts, Markdown contracts, Stories, or `.ui.svg` drawings. Non-`## Dependencies` relative links whose raw or resolved path starts with an entry in `lint.allowed_external_link_prefixes` do not report `broken-relative-link`; `## Dependencies` links are never exempted and still fail with `broken-dependency-link`. Validate contract anchors, dependency cycles, and the direction of dependencies on `kind: native-only` prompts; links between UI screen prompts (`.ui.svg` under `## Appearance` or `kind: screen`) are lightweight navigation edges excluded from `prompt-dependency-cycle` detection while cycles involving any non-UI prompt still warn. Validate frontmatter (`kind: native-only`, `reason`, optional `owns`, optional `prompt_svg`, and `kind: screen` with optional `terminal: true`) and each checkable prompt's `64 KiB` contract budget even when no Story uses it. A `native-only` declaration in a runtime interface inside `<details>` has the same budget exemption as frontmatter.
- Report `native-only-stale-path` as a configurable warning at each line of a scoped `kind: native-only` prompt that declares a missing or mis-cased repository artifact. Check only explicit artifact declarations: frontmatter `owns:` entries, `Own` lines with inline-code paths outside fenced blocks and HTML comments, and non-dependency relative Markdown links to repository files outside links already checked by `broken-dependency-link`, `broken-relative-link`, and `prompt-card-missing`. Resolve against the full visible workspace index and exact-case paths on disk, apply workspace and lint path exclusions, and skip external URLs, fragment/root-relative URLs, and non-dependency links matching `lint.allowed_external_link_prefixes`. Plain backticked strings in prose or tables (such as browser URLs like `./docs/page.html` or generated build outputs like `site/dist/docs/page.html`) are never scraped as repository paths. Report the actual spelling when a case mismatch is found and suggest updating or restoring a missing reference.
  On an `Own` line, strip any `#fragment` suffix from each inline-code span (skipping `#fragment` spans whose prefix has neither `/` nor `.`, such as `Server#start()` even when `server/` exists), skip RFC 3986 URI schemes (`https://...`, `file:/...`, `mailto:...`), absolute paths (`/etc/...`), escaping paths (`../...`), and `..` traversals that would cancel a non-indexed segment containing whitespace or shell/URL/glob punctuation (while preserving traversals through existing indexed directories such as `src/R&D/../Provider.py`), normalize repository-relative paths, and check any name matching a visible repository artifact regardless of case (such as `manifest.custom` for `Manifest.custom`, `makefile` for `Makefile`, `./r&d.custom` for `R&D.custom`, or `app/@modal/Page.tsx` for `app/@modal/page.tsx`), plus non-indexed spans whose segments have no whitespace or ASCII shell/URL/glob punctuation other than `-`, `.`, `_`, `/`, directory prefixes matching an existing indexed visible directory (such as `app/@modal/` or `src/R&D/`), or `+`/`@` inside a segment beneath an existing indexed ancestor directory (so deleted files or removed subfolders such as `app/@modal/page.tsx` when `app/@modal/other.tsx` remains, `src/routes/about/+page.svelte` when `src/routes/` exists, `assets/icons/logo@2x.png`, and `src/@types/global.d.ts` still warn while unindexed `@scope/provider`, `image/svg+xml`, or `!src/provider.py` stays skipped) that are either repository-relative paths containing `/` (such as `src/gone.rs` or `./gone.custom`) or bare root filenames not starting with `.` whose exact lowercase extension is a recognized source, config, schema, manifest, or asset extension (such as `.rs`, `.py`, `.ts`, `.json`, `.toml`, `.yaml`, `.md`, `.svg`, `.png`, `.ico`, `.proto`, `.mod`, `.service`, `.tf`) or whose stem starts with a known root manifest prefix (`Dockerfile.`, `Caddyfile.`, `Containerfile.`, `Makefile.`). Ignore bare leading-dot extension literals (`.app`, `.prompt.md`, `.ui.svg`, `.d.ts`), version strings (`0.164.0`), uppercase or mixed-case dotted symbols (`pkg.AdapterRequest`, `threading.Lock`, `pkg.JSON`), and hostnames whose suffix is not a recognized lowercase file extension (`api.openai.com`, `api.example.com`). A bare name whose suffix collides with a recognized lowercase file extension (such as `docs.rs`) is checked as a bare filename unless written with a URL scheme (`https://docs.rs`), and missing root dotfiles or files with uncommon extensions can be declared with `./` or frontmatter `owns:`. For example, when `src/provider.py` and `server/app.rs` exist, describing their use of `api.openai.com`, `0.164.0`, `.app`, `.prompt.md`, `.ui.svg`, `pkg.AdapterRequest`, `threading.Lock`, `pkg.JSON`, `Server#start()`, `@scope/provider`, `!src/provider.py`, and `https://docs.rs` adds `0` warnings. Keep explicit `owns:` entries strict even for invalid paths.
- Read ownership from supported comment headers within the first `4 KiB` of code files, including files with preambles. Report missing prompt targets and conflicting owners. Honor the workspace's allowed paths.
- When `product/plan.md` exists, check prompt inventory and declared product boundaries. Resolve Markdown boundary links from the plan's location or the workspace root for repository paths such as `prompts/cart.prompt.md` and preserve their section anchors.
- When `product/plan.md` is in the resolved lint scope — specifically on full-repo lint (both Git and `--no-git`), when `product/plan.md` or a parent folder containing it is explicitly targeted, or under `--diff` when `product/plan.md` is modified in the diff (skipping it when targeting unrelated files or a `--diff` that leaves `product/plan.md` untouched) — call `slice-plan.plan_slices` with `{ plan_text: content, plan_path: "product/plan.md" }` and append every returned [LintFinding](../../contracts/lint-and-prove.md#lintfinding) object verbatim into `findings` (alongside its formatted error entry in `problems`) for `slice-duplicate-run`, `slice-unknown-need`, `slice-dependency-cycle`, and when the `Owns` column is declared: `slice-empty-owns`, `slice-invalid-owns-path`, `slice-claims-frozen-stage0`, `slice-owns-overlap`. Existing repositories whose `product/plan.md` omits the `Owns` column (or has no `## Runs` table) stay 100% backward compatible with zero ownership findings.
- When `product/plan.md` `## Boundaries` declares a non-wildcard row `| From | To | ... |` where `From != To` and both `From` and `To` have at least one runnable (non-`native-only`) `.prompt.md` in their part folder (from `product/map.md` `## Parts`, or `prompts/<part>/` when `product/map.md` is absent), check whether any runnable prompt in `From` links any runnable prompt in `To` under `## Dependencies` in the derived architecture graph. If zero prompts in `From` link any prompt in `To`, emit one `boundary-unlinked-prompts` warning per `(From, To)` pair at the first matching boundary row in `product/plan.md`, suggesting linking the real target prompt under `## Dependencies` instead of mocking it via `## External ports`. Skip wildcard (`all` or `*`) rows, unbuilt parts with zero runnable prompts, and purely `native-only` parts.
- Check every selected `.ui.svg` for valid XML and allowed SVG content, including standalone drawings. Skip `.pdd/` and fixture subprojects. Report a missing or invalid `viewBox` as a warning.
- Identify UI screen prompts outside `.pdd/` and fixture subprojects: non-`native-only` `.prompt.md` files that reference a `.ui.svg` under `## Appearance`, declare `kind: screen`, or define a `## Controls` section. For multi-screen surfaces, use the connectivity entry selection, including matching prompts from `pdd.json` `entry`, `entries`, and `surfaces` when present. Outside these surfaces a UI screen is a root when no other UI screen links it under `## Dependencies`, or it is a configured entry. For each scoped root UI screen targeted by at least one Story scenario JSON in the repository (via top-level `entry_path` or a step's `entry_path`), check whether at least one step targeting it across all Story scenarios has `op` or `operation` equal to `"render"` with an empty initial state (omitted `input`, `input: null`, `input: {}`, or an `input` object whose `state` is omitted, `null`, or `{}`). If zero steps check a fresh empty open, emit one `ui-missing-fresh-open` warning on line `1` of the root UI screen prompt, suggesting adding a fresh-open `render` (`{"state": {}}`) step so dead-end opening screens are caught automatically.
- Both `boundary-unlinked-prompts` and `ui-missing-fresh-open` default to `warn` severity, allow exit `0` on plain `pdd lint`, count toward `--max-warnings` and `--fail-on-warning`, and obey `pdd.json` rule overrides and `lint.ignore_paths`.
- Check multi-screen UI connectivity with the workspace screen inventory, all configured prompt entries from `pdd.json` (`entry`, `entries`, and `surfaces`), and any explicit surface roots from `pdd.json` `surfaces`. Report findings for selected prompts. These warnings obey the same rule overrides, path exclusions, and warning limits.
- Use the same Story pairing and coverage rules as `pdd test`. Sibling scenarios cover named criteria together. Compatible legacy scenarios emit one migration warning, which stays visible and does not count toward the offline warning limit. Check scenario syntax, selector objects, JSON Pointers, simulation bindings, and state container types. Resolve local `$seed` documents for state validation and report a missing seed as `seed-file-missing`. Use explicit call and port declarations to identify missing simulation bindings.
- Check `Calls` syntax and targets using declared interfaces. Recognize headings such as `### Peer calls from dispatch`. Report malformed references against `## Interface (Calls)`.
- In `--diff`, report focused tests in changed files, `dropped-negative-probes` whenever a scenario edit removes all negative or security probes from a surviving Story criterion, and an unavailable Git base. Read Git data with hooks, fsmonitor, external diff, and text conversion disabled, and pass `--attr-source=<base_sha>` on `git diff` calls so a candidate branch's `.gitattributes` cannot hide text diffs (fall back without `--attr-source` only when Git stderr reports an unknown option on older Git versions). Check changed diffs with `check_diff_tamper` for binary entries and diff-hiding `.gitattributes` edits, reporting each as a warning that fails closed under `--fail-on-warning` and `--max-warnings`.

Generated prompt cards (`.pdd/cards/*.prompt.svg`) stay strictly single-writer (`pdd draw` / `pdd lint --fix`, never slice workers). Offline lint separates findings into `Error` (`error`), `Warning` (`warn`), and non-blocking `Info` (`info`; project `pdd.json` `lint.rules` accepts `"off" | "info" | "warn" | "error"`). In ordinary read-only local `pdd lint`, missing or stale generated prompt cards emit per-file `info` findings (`prompt-card-missing` / `prompt-card-stale`, each including the `Run pdd lint --fix or run pdd draw` hint) preserved in `--json` `findings[]` while human-readable output (and `infos[]`) collapses them into **one non-blocking `Info` summary line**: `Info: 1 prompt card is missing/stale. Run pdd lint --fix. CI checks this.` (singular) or `Info: <N> prompt cards are missing/stale. Run pdd lint --fix. CI checks this.` (plural). These `info` card findings are excluded from `warnings`, `--max-warnings`, and `--fail-on-warning` (so `--fail-on-warning` exits `0` when only card drift exists, unless explicitly promoted to `"warn"` or `"error"` in `pdd.json`; CI enforces freshness via `pdd draw --check`). Suppress card-drift findings and the `Info` summary completely for scoped slice workers that cannot edit `.pdd/cards/` — when `PDD_SLICE_WORKER=1`, when `.pdd/cards/` is sparse-excluded, or during scoped lint (`--diff` or explicit targets excluding `.pdd/`) in a multi-slice repo whose `product/plan.md ## Runs` declares an `Owns` column. If card freshness cannot be verified for a target (for example, an unreadable or non-regular output path), report a distinct non-blocking `prompt-card-check-failed` `Info` finding (superseding any provisional missing-link finding for that card and excluded from the missing/stale count) while continuing to check healthy targets. Other broken relative links keep their normal severity, and lint still finds existing cards under `.pdd/cards/` even before they are staged in Git.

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
- incompatible flags are passed (such as `--no-git` with `--diff`) → `invalid_args` (exit `2`)

### `apply_safe_lint_fixes`

**When `--fix` is passed to offline `pdd lint` (including the `--local` compatibility flag), applies only safe, deterministic mechanical fixes on scoped `.prompt.md` files before re-running offline lint.**

Plain `pdd lint` without `--fix` stays read-only. With `--fix`, it skips ignored paths, secrets, symlinks, non-UTF-8 files, and prompts containing unresolved conflict markers or unclosed code fences, then applies fixes in order:

1. **Mechanical link normalization:** on inline relative Markdown links outside frontmatter, fenced code blocks, and inline code spans, rewrite only unambiguous mechanical defects while preserving link labels, `#anchor` fragments, and titles: redundant `./`, `/./`, `/.`, or `\` path syntax resolving to an existing repo file (`link-path-normalize`), exact-case mismatches with a single case-insensitive repo match (`link-case-fix`), and repo-root-relative paths containing `/` whose target exists uniquely at repo root (`relative-link-fix`).
2. **Missing `product/design.md` link (`ui-design-link`):** when `product/design.md` exists as a regular visible file at repo root and a scoped UI prompt (`prompts/**/*.prompt.md` referencing a `.ui.svg` outside code blocks) omits `product/design.md` in `## Dependencies`, insert `- [product/design.md](<rel>)` cleanly in `## Dependencies` (or insert `## Dependencies` right before `</details>`, or at EOF when neither exists).
3. **Trailing newline normalization (`trailing-newline`):** ensure non-empty scoped `.prompt.md` files end with a newline (matching CRLF when present, else LF).
4. **Prompt card sync (`prompt-card-sync`):** invoke `prompt-draw.draw_paths_in` on scoped prompts so missing or stale `.pdd/cards/*.prompt.svg` cards and their prompt image links stay synchronized with the post-fix prompts.

It never weakens lint rules and never edits Stories, scenario JSON tests, contracts, `pdd.json`, source code, missing contract anchors, nonexistent link targets, ambiguous case collisions, or security and SVG rules. After applying fixes, `run_offline_lint` re-enumerates visible files, re-runs full offline lint, and returns the post-fix exit code. In `--json` mode with `--fix`, `pdd.local-lint.v1` includes `fixes_applied` (a deterministically sorted array, `[]` when no fixes were needed). In text mode, each applied fix prints `Fixed: <path> [<code>] <description>` to `stdout` before the lint summary. The same invocation reports each synced SVG with `prompt-card-sync` and ends with the post-fix `Lint OK` and `0 errors` when clean. Running `--fix` again on an already-clean prompt performs zero writes and returns `fixes_applied: []`.

It says no when:

- a scoped file cannot be read or written safely (for example, a symlink traversal is detected) → `io_error`

### `check_diff_tamper`

**Inspects changed `.gitattributes` files and `git diff --numstat -z` records to warn about binary diff entries and diff-hiding attribute changes.**

For each entry in `gitattributes` (root `.gitattributes` or nested `**/.gitattributes`), parse lines after trimming leading and trailing ASCII whitespace, skipping blank lines and lines starting with `#`. A rule line has a pattern followed by one or more whitespace-separated attribute tokens. Treat a token as risky when it equals `binary`, `-diff`, or `merge=binary`, or starts with `diff=`, `textconv=`, or `filter=`. Ignore benign tokens such as `linguist-generated=true`, `text=auto`, and `eol=lf`. A candidate branch can mask source edits by adding those risky tokens, so collect the multiset of `(pattern, token)` pairs in `before` and `after` and emit one warning with code `diff-gitattributes-tamper`, category `diff gate`, severity `warn`, and rerun `pdd lint --diff` (at the 1-based line number of the added rule in `after`, with `path` set to the file path) for each risky `(pattern, token)` added in `after` beyond its count in `before`. Modifying an existing rule from `diff=a` to `diff=b` introduces `(pattern, diff=b)` and warns; keeping an unchanged risky line or adding only benign tokens warns `0` times.

For `numstat`, inspect the NUL-split tokens from `git diff --numstat -z --find-renames`. A binary entry starts with `"-\t-\t"`. When a non-binary entry ends with a tab and contains two tabs total (the Git `-z` rename/copy format `<add>\t<del>\t`), skip the following two path tokens (`old_path` and `new_path`) so a renamed text file whose path begins with `"-\t-\t"` is never misread as a binary entry. For a binary entry, when the remainder after `"-\t-\t"` is non-empty, that remainder is the path. When the remainder is empty (the Git `-z` rename/copy format), consume the next two tokens as `old_path` and `new_path` and report `new_path` when non-empty (otherwise `old_path`, skipping the entry if both are empty). Emit one warning with code `diff-binary-entry`, category `diff gate`, severity `warn`, rerun `pdd lint --diff`, and `line: 1` for each reported binary path. Non-binary entries such as `"3\t1\tsrc/app.rs"` produce `0` warnings. Return all emitted findings sorted by `path`, then `line`, then `code`.
