# Test selection by PDD file names and affected dependency graph

Pairs Story files with scenario JSON tests by canonical filename and folder rules without opening matched JSON files, resolves CLI selector words, explains empty test suites, and computes the minimal safe native test subset affected by a diff.

Large repositories hold many non-PDD JSON fixtures and tooling configs alongside scenario files. Opening every JSON file blindly causes false orphan warnings or skips oversized files, and running too few native tests on a diff would hide regressions.

**In short**
- Starts when `pdd test`, `pdd lint`, or `pdd status` discovers Story scenarios, resolves selector arguments, or chooses affected native tests.
- Limits: matches Stories by filename up to the `10 MB` / `10,000`-file upload limit, caps empty-suite hints at `5` lines, and caps reverse-import dispatcher hubs at `>= 12` imports.
- When it says no: `whyNoTests` says no with `unbound_port` if workspace filtering is unbound, ambiguous pairs report both conflicting paths or Stories, and unsafe diffs fall back to `mode: "full"`.

![Inputs, outputs and dependencies of cli/test-selection](../../.pdd/cards/cli/test-selection.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `matchTests` | `{ story_paths: text[], files: text[], root? }` | `{ tests, untested, orphans }` | — | `fs.read` |
| `selectTests` | `{ found, words: text[], native: bool }` | `{ selected, native_selections?, unknown: text[], untested: text[] }` | — | `source.capture` |
| `preflight_app_maps` | `{ doc: object, visible: text[] }` | `{ maps: text[], finding: text or null }` | — | — |
| `whyNoTests` | `{ root: text, visible: text[], found? }` | `{ lines: text[] }` | `unbound_port` | `workspace.allows_path` |
| `selectAffectedTests` | `{ files: text[], changed_files: text[], base_ref?, smoke_tests? }` | `{ mode: "affected" \| "full", selected_tests: text[], total_tests: text[], fallback_reason?, summary }` | — | `fs.read`, `git.diff` |
| `planAffectedCiScope` | `{ changed_files: text[], code_owners: object, stories_by_prompt: object }` | `{ mode: "prompt-only" \| "code-affected" \| "code-full", run_prompt_space: bool, run_code_space: bool, selected_code_scenarios: text[], fallback_reason?: text }` | — | — |
| `check_step_port_binding` | `{ entry_path: text, declared_ports: { port: text, owner_path?: text, explicitly_called: bool }[], bound_ports: text[], call_assertions: { port: text, owner_path?: text, op: text, value: any }[], has_expected_error?: bool }` | `{ ok: bool, missing_ports: text[], code: text or null, message: text or null, hint: text or null }` | — | — |

## External ports

- `fs.read`
- `git.diff`
- `source.capture`
- `workspace.allows_path`

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One discovery run from start to finish

Sam runs `pdd test ledger` in a repository with `user_stories/ledger.md`, `tests/ledger.json`, `tests/ledger.edge.json`, and `tests/fixtures/sample.json`. Filename matching pairs both `tests/ledger.json` and `tests/ledger.edge.json` with `user_stories/ledger.md` without opening either file, and ignores `tests/fixtures/sample.json` because it sits inside `fixtures`. Selector resolution matches `ledger` to that Story's two scenario files in discovery order with zero duplicates. **A single matching Story pairs strictly by filename and folder at any size up to the `10 MB` / `10,000`-file upload limit.** Generated JSON under `.pdd/records/` is outside scenario discovery, even when its path contains a `test` or `tests` folder. When scenario discovery retains authored documents for offline lint, authored scenario text is preserved even on compile failure, and preflight propagates specific `ScenarioRefusal` fix hints (including actionable `entry-missing` guidance) onto each `PreflightProblem`.

## Pairing Stories and scenarios by name

### `matchTests`

Pairs discovered Story paths and candidate scenario JSON paths by filename rules and returns ASCII-sorted `{ tests, untested, orphans }`.

**A candidate file with exactly 1 matching Story pairs without opening the JSON, while 2 or more matches or duplicate `<name>.json` paths produce a sorted conflict error naming both sides.**

A Story path ends in `.md` inside any `user_stories/` folder except `PLAN.md` and `README.md` (case-insensitive). A Story counts as testable when it contains a line-starting `## Acceptance` or `## Acceptance Criteria` heading (with LF, CRLF, CR, and BOM normalized). Stories without an acceptance heading still claim matching scenario filenames without emitting `has no test`.

A candidate scenario JSON path ends in `.json` inside any `test/` or `tests/` folder, skipping non-scenario folders (`fixtures`, `__fixtures__`, `mocks`, `__mocks__`, `snapshots`, `__snapshots__`, `data`, `testdata`, `golden`, `cassettes`), dotfiles, native case manifests (`cases.json`, `*-cases.json`, `*.cases.json`), screen maps, `pdd.json`, and standard project configs (`package.json`, `tsconfig*.json`, `eslint.json`, `vitest.json`, `jest.json`).

`<dir>user_stories/.../<S>.md` expects `<dir>tests/<S>.json`. Candidate `<N>.json` fits Story `<S>` when `<N>` equals `<S>` or `<S>.<variant>`. For `0` fits, when `root` or a file reader is available, a bounded no-follow read checks whether the JSON has PDD scenario structure; only genuine PDD scenarios report an orphan (`Warning: <file> matches no Story (user_stories/**/<stem>.md).`), so non-PDD fixtures stay silent. A testable Story with no match prints `Warning: <story> has no test: expected <expected> (or <S>.json in any test or tests folder).`.

For example: `tests/a.b.json` with both `user_stories/a.md` and `user_stories/a.b.md`, or both `tests/p17.json` and `test/runtime/p17.json` for `user_stories/p17.md`, fails with a deterministic conflict naming both paths or Stories and checks neither.

## Selecting tests and explaining empty results

### `selectTests`

Resolves CLI selector `words` against `found` and returns `{ selected, native_selections?, unknown, untested }`.

**Empty `words` selects every discovered test, and matched tests always keep `found.tests` order without duplicates.**

Before matching, each word strips any leading `./`. A word matches by test path, companion file path, Story path, Story stem, test basename without `.json`, `.` (all tests), or a safe non-escaping directory prefix. An unmatched word checks `found.untested` before landing in `unknown`, so selecting an untested Story reports its missing-test guidance rather than "Unknown story".

For example: passing `["./tests/ledger.json", "ledger"]` selects `tests/ledger.json` once in `found.tests` order, and passing `["p17"]` when `p17` has no scenario records it in `untested`, not `unknown`.

### `whyNoTests`

Explains why no runnable tests were found in `root` and returns `{ lines }`.

**Output stays short at most `5` diagnostic lines so the person sees the fix right away.**

If `workspace.allows_path` is not bound, it says no → `unbound_port`. Otherwise, when nothing is found, it returns `No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. See skills/pdd/references/stories.md.`. When untested Stories, orphan scenarios, or legacy `*.prompt` rename notices exist, it lists up to `5` lines and summarizes any extra entries with `…and N more`.

For example: a repository with `7` untested Stories prints the first `5` lines followed by `…and 2 more`.

## Checking a selected scenario before execution

### `preflight_app_maps`

Sam runs `pdd lint` on a full `prompt-runtime.program-scenario.v1` test that declares `app_maps: ["map.json"]`. **Workspace and Story-scoped lint accept the same map list without changing Story pairing, step validation or coverage.** File preview keeps each map and the files it alone reaches. For a Story, test and entry prompt, a map linking a screen, handler, contract and stylesheet brings the count from `3` to `8`.

Check the map declaration in `doc` against the repository's visible, readable files in `visible`. Return the paths in order with `finding: null` on success. Return `maps: []` and the first applicable finding on failure.

| Declaration | Outcome |
|---|---|
| Header-free grouped test with `app_maps` | `invalid-document` |
| Absent or an empty full v1 list | No added files |
| Null, scalar, non-list, repeated path or unsafe entry | `invalid-app-maps` |
| Any declared map unavailable after validating the whole list | `source-unavailable` |

Each entry must be a nonempty repository-relative string with slash separators. Reject drive prefixes, backslashes, control characters and empty, `.` or `..` segments. Compare paths exactly. Never silently discard a bad entry or accept unrelated unknown keys.

### Other scenario checks

When offline lint checks a selected test, scenario preflight checks declared prompt calls using `## Interface (Calls)`. A Calls table can name a declared operation in the same prompt by its bare name. Peer, Child, or Prompt call headings may include a suffix such as `from dispatch`. These headings use module-qualified peer targets and lint checks their targets even without a scenario. It validates Story coverage with `story-missing-criteria`, `unchecked-criteria`, and `criterion-needs-exact-check`. Accept exact checks from any valid sibling and honor `check_exemptions` before reporting weak checks. Recognize bold operation names such as `**render**`. Optional ports need no binding unless required by the selected operation. Preserve mixed case and dots in selector attributes such as `viewBox` and `data-x.y`. Ignore prose headings such as `## Calls to action` and parenthetical mentions in table cells. For the last code, the fix names the exact operators accepted for coverage. A missing prompt dependency reports `source-missing`. A missing or unreadable paired Story reports `story-missing`. Links to sibling UI screen prompts (`.ui.svg` under `## Appearance` or `kind: screen`) are lightweight navigation edges, so single-screen scenario preflight does not transitively pull a sibling UI screen's `## Interface (Calls)` or `## External ports` into the active screen's `unknown-target` or port-binding checks while keeping linked sibling screens in the multi-screen upload closure.

## Choosing affected native tests from a diff

### `selectAffectedTests`

Computes the minimal safe subset of native tests affected by `changed_files` and returns `{ mode, selected_tests, total_tests, fallback_reason?, summary }`.

**When a diff touches shared infrastructure or an unmapped production file, selection falls back transparently to `mode: "full"` rather than risking missed regressions.**

Selection falls back to `mode: "full"` (reporting `fallback_reason`, `selected_count`, and `total_count`) only when changed files are unavailable or unsafe, or touch global test helpers or fixtures, root package/build/runner configs, `bin/**`, shared runner infrastructure, or an unmapped production module that resolves to `0` tests.

Otherwise it returns `mode: "affected"` combining direct and stem test matches, reverse-import closures (stopping expansion at high-fanout dispatcher hubs with `>= 12` imports), prompt, Story, doc, and skill contract mappings, and any required `smoke_tests`.

For example: changing `package.json` returns `mode: "full"` with a `fallback_reason`, while changing an isolated helper imported by `2` test files returns `mode: "affected"` with those `2` tests plus `smoke_tests`.

### `planAffectedCiScope`

Plans Prompt-Space vs Code-Space `--affected` CI execution from `changed_files`, the file-to-prompt ownership map `code_owners`, and `stories_by_prompt` so teams iterate in one single `tests/<name>.json` file with zero `.delta.json` forks across both batch and PR-by-PR workflows.

**A prompt-only diff runs Prompt Space only and skips `--target code` completely; a code diff scopes `--target code --affected` strictly to scenarios owned by the changed code modules.**

Classify `changed_files` from top to bottom and stop at the first match:

| # | Diff shape | Result |
|---|---|---|
| 1 | `changed_files` is non-empty and every path is a non-code PDD or doc path (`prompts/**`, `contracts/**`, `user_stories/**`, `tests/**`, `test/runtime/**`, `product/**`, `docs/**`, `.pdd/cards/**`, `skills/**`, `AGENTS.md`, `CLAUDE.md`, `README.md`) — zero implementation code files touched | `{ mode: "prompt-only", run_prompt_space: true, run_code_space: false, selected_code_scenarios: [] }` |
| 2 | `changed_files` is empty, or any changed path is a root build or test manifest (`package.json`, `Cargo.toml`, `pdd.json`, `pyproject.toml`, `.github/workflows/**`) or an implementation code path missing from `code_owners` | `{ mode: "code-full", run_prompt_space: true, run_code_space: true, selected_code_scenarios: [], fallback_reason: "shared-config-or-unowned-code" }` |
| 3 | Every changed implementation code path maps in `code_owners` to a `.prompt.md` path | `{ mode: "code-affected", run_prompt_space: true, run_code_space: true, selected_code_scenarios: <sorted unique scenarios from stories_by_prompt for those owning prompts> }` |

Unchanged modules that are still iterating in Prompt Space are omitted from `selected_code_scenarios` so they are never falsely failed when another module's code changes.

For example: changing only `prompts/orders.prompt.md`, `user_stories/orders.md`, and `tests/orders.json` returns `{ mode: "prompt-only", run_prompt_space: true, run_code_space: false, selected_code_scenarios: [] }`, whereas changing `src/billing.ts` (owned by `prompts/billing.prompt.md`) returns `{ mode: "code-affected", run_prompt_space: true, run_code_space: true, selected_code_scenarios: ["tests/billing.json"] }` without selecting `tests/orders.json`.

## Checking missing simulation bindings and zero-call assertions

### `check_step_port_binding`

Evaluates whether a scenario step is missing required external port simulation bindings and builds the actionable `invalid-simulation-binding` diagnostic hint without altering validation rules.

**Omit a binding for a declared external port on a step only when the Story forbids calling that port and the step asserts zero calls explicitly; supply the binding whenever the dependency can run.**

- Ignore built-in stdlib ports, default state ports, and `compute.*` ports.
- For each declared external port entry `{ port, owner_path?, explicitly_called }`, resolve its owner prompt as `owner_path` when provided, otherwise `entry_path`. Inspect `call_assertions` matching the same `(owner_prompt, port)`:
  - `requires_call` is `true` when any matching assertion has `op` equal to `"equals"` or `"count"` with integer `value > 0`, `op` equal to `"not_equals"` with integer `value == 0`, or `op` equal to `"one_of"` with a non-empty array of integers all `> 0`.
  - `forbids_call` is `true` when any matching assertion has `op` equal to `"equals"` or `"count"` with integer `value == 0`.
- A declared port is required on the step when `requires_call` is `true`, OR when `explicitly_called` is `true`, `forbids_call` is `false`, and `has_expected_error` is not `true`.
- Collect every required port not present in `bound_ports`, sorted lexicographically (unique) into `missing_ports`.
- If `missing_ports` is empty, return `{ ok: true, missing_ports: [], code: null, message: null, hint: null }`.
- Otherwise, let `ports` be `missing_ports` joined with `", "`. For the first missing port `first_port`, compute its compact check target `first_target`: use `first_port` when its owner prompt equals `entry_path`, or `<peer_stem>.<first_port>` when owned by a different `.prompt.md` file (where `<peer_stem>` is the filename without `.prompt.md`).
- Return `ok: false`, `code: "invalid-simulation-binding"`, `message: "Missing simulation binding(s) for <ports>."`, and `hint`:
  - When `missing_ports` has length `1`: `"Add or rename a binding for <ports> in simulation, or supply it in this step's simulation_overrides. If this step must never call <ports>, assert [\"calls\", \"<first_target>\", \"=\", 0] in the step's checks instead (use only when the Story forbids the call; see the pdd skill reference stories.md#checks-and-transitions)."`
  - When `missing_ports` has length `>= 2`: `"Add or rename a binding for <ports> in simulation, or supply it in this step's simulation_overrides. If this step must never call a port, assert [\"calls\", \"<port>.<op>\", \"=\", 0] (for example [\"calls\", \"<first_target>\", \"=\", 0]) in the step's checks instead (use only when the Story forbids the call; see the pdd skill reference stories.md#checks-and-transitions)."`

For example: when `prompts/lookup.prompt.md` explicitly declares `store.read` and a preset-branch step omits the binding without a zero-call check, `check_step_port_binding` returns `ok: false`, `code: "invalid-simulation-binding"`, and the hint suggesting `["calls", "store.read", "=", 0]` with `stories.md#checks-and-transitions`. Adding `op: "equals", value: 0` for `store.read` returns `ok: true`, while asserting `op: "equals", value: 1` without a binding still returns `ok: false` until `"store.read"` is present in `bound_ports`.
