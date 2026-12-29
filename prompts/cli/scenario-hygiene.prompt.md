# Check Story scenarios offline

Validates Story scenarios and their simulation bindings before they reach the Prompt Interpreter.

A malformed test should fail locally with a fix that identifies the scenario and the offending value.

**In short**
- Starts when offline lint selects a Story scenario.
- Uses the local Story, scenario, declared calls, and seed files with zero network or AI calls.
- When it says no, lint reports a diagnostic at the file and line where the author can fix the problem.

![Inputs, outputs and dependencies of cli/scenario-hygiene](../../.pdd/cards/cli/scenario-hygiene.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `lint_scenario` | Scenario file and repository snapshot | [LintFinding](../../contracts/lint-and-prove.md#lintfinding) list | — | `scenario-compile.compileScenario`, `check_mocked_port_takes_parity` |
| `check_negative_probe_retention` | `{ story_path: text, base_scenarios: object[], head_scenarios: object[], surviving_criteria: text[] }` | `{ findings: LintFinding[] }` | — | — |
| `check_scenario_size` | `{ path: text, step_count: int, authored_lines: int, compiled_lines?: int }` | `{ findings: LintFinding[] }` | — | — |
| `check_mocked_port_takes_parity` | `{ scenario_path: text, simulation?: object, steps?: object[], prompts: object[], lint_suppress?: text[] }` | `{ findings: LintFinding[] }` | — | — |

## Dependencies

- [Scenario compiler](scenario-compile.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## Checking a ledger test with Priya

Priya runs `pdd lint tests/ledger.json`. The scenario calls an external `stock.get` port with a key-value fixture. Its local `$seed` file supplies an object at `/stock`. Lint finds an exact check for the Story criterion and the run passes.

## Checking scenario data

### `lint_scenario`

**An invalid scenario is rejected before it can run.** Check named Short JSON and compatible legacy scenarios against the paired Story. Use the Story plan to bind and compile each scenario before checking its seeds, selectors, and simulation. Keep syntax errors, compilation errors, and check errors tied to the file the scenario author can edit.

- Report a missing local `$seed` as `seed-file-missing`. Validate the resolved initial world's container types against its simulation bindings, including arrays and object containers.
- Check required external calls against scenario bindings. An operation-specific Calls section can name several required ports, including through an explicit peer call. When an interface table lists several ports for different branches, a positive call assertion identifies the required port. On a branch that must never call a declared external port, an explicit zero-call check (`["calls", "<port>.<op>", "=", 0]`, or `"<peer_stem>.<port>.<op>"` for a peer port) asserts the dependency stays unused for that step and lets lint accept the omitted binding. Report a missing or misspelled required binding as `invalid-simulation-binding` with a hint explaining both simulation bindings and zero-call assertions (used only when the Story forbids the call) and linking `stories.md#checks-and-transitions`.
- Validate HTML selectors, simulation binding pointers, and result pointers. A pointer that cannot select a value from its specified result template reports `impossible-result-value-pointer`.
- Validate mocked `fixture.lookup` `cases[].args` keys against uniquely owned checkable prompts via `check_mocked_port_takes_parity` (`mocked-port-owner-mismatch`). Offline lint derives each prompt's `takes_keys` deterministically from `## Interface`, `## Commands`, and `## Routes` tables outside fenced code blocks, resetting table headers at blank or non-table lines between tables in the same section, splitting Markdown table rows on unescaped `|`, and extracting top-level keys only from a single balanced `{ key1, key2?: Type }` object or unbraced lowercase `key1: Type, key2: Type` list where every entry has an explicit `: Type` (leaving `takes_keys` empty for labeled prose such as `Options: fast, safe`, union object shapes such as `{ a: text } | { b: text }`, contract links, empty `{}`, or open `...`/`…` objects with or without a preceding comma).
- A merge patch that sets a key to `null` removes the key and warns with `patch-null-deletes-key`. A pointer assignment can store an actual null.
- Check each scenario against two independent advisory size limits (`15` steps and `1000` authored lines on disk, never counting expanded compiled v1 text) via `check_scenario_size`. When either or both limits are exceeded, emit one `scenario-oversized` warning quoting the exceeded step count and/or authored line count and advising the author to split genuinely large multi-flow scenarios into `<slug>.<variant>.json` sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (and never creating `.delta.json` Prompt-PR forks).

### `check_negative_probe_retention`

Compares base-ref scenarios against head-ref scenarios for one Story during `pdd lint --diff` and emits `dropped-negative-probes` errors whenever editing a scenario silently removes all negative or security probes on a surviving Story criterion.

**Surviving Story criteria that had negative or security checks at the base ref must retain at least one negative probe on head.**

A check or step counts as a negative probe for criterion `C` when any of these hold on a step referencing `C`:

1. an `error` check (`["error", ...]` or `target: "error"`) or `expected_error`
2. a forbidden side-effect call count (`["calls", <port>, "=", 0]` or compiled `target: "calls"` with `equals` / `=` `0`)
3. a `simulation_overrides` fault injection whose `criterion_id` equals `C`
4. an explicit refusal outcome (`result` `/exit_code` with `!= 0` or `=` a positive integer `1..255`, `/status` with `>= 400` or `=` a `4xx`/`5xx` integer, or `/ok` `= false`)

Rules:

- Evaluate only criteria listed in `surviving_criteria` (preserving `surviving_criteria` order). Criteria removed from the Story are not in `surviving_criteria` and produce zero findings.
- For each criterion `C` in `surviving_criteria`, inspect the union of `base_scenarios` and the union of `head_scenarios`.
- If `base_scenarios` contains `>= 1` negative probe for `C` and `head_scenarios` contains `0` negative probes for `C`, emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `code: "dropped-negative-probes"`, `severity: "error"`, `category: "Story hygiene"`, `path: story_path`, `line: 1`, and a message naming `C` and telling the author to restore the negative probe in the Story's scenario file rather than deleting or deferring it.
- Keeping at least one negative probe on `C` (even if refactored, or tagged inline with `"target": "prompt"` inside the same single `tests/<name>.json`) passes with zero findings.

For example: if `base_scenarios` checks `["calls", "vault.write", "=", 0]` and `["error", "/code", "=", "path_traversal"]` for surviving criterion `"deny-traversal"`, and `head_scenarios` deletes both checks while keeping `"deny-traversal"`, `check_negative_probe_retention` emits one `dropped-negative-probes` error naming `"deny-traversal"`.

### `check_scenario_size`

Checks one scenario file against the independent advisory step and authored line limits during offline `pdd lint` and returns `{ findings }`.

**Size warnings always measure the authored scenario file on disk, never the expanded compiled v1 document.**

- The independent advisory limits are `15` steps (`step_count > 15`) and `1000` authored lines (`authored_lines > 1000`, counting lines of the authored scenario file ignoring one trailing `\n` or `\r\n`). Ignore `compiled_lines` when deciding whether to warn.
- When `step_count <= 15` and `authored_lines <= 1000`, return `{ findings: [] }`.
- When one or both limits are exceeded, return exactly one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `path`, `line: 1`, `code: "scenario-oversized"`, `category: "scenario"`, `severity: "warn"`, `rerun: "pdd lint"`, and `fix: "Split genuinely large multi-flow scenarios into <slug>.<variant>.json sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space (never create .delta.json Prompt-PR forks)."`.
- Set `message` to:
  - `"Scenario <path> has <step_count> steps (advisory limit: 15)."` when only `step_count > 15`
  - `"Scenario <path> has <authored_lines> lines (advisory limit: 1000)."` when only `authored_lines > 1000`
  - `"Scenario <path> has <step_count> steps (advisory limit: 15) and <authored_lines> lines (advisory limit: 1000)."` when both limits are exceeded

For example: a compact scenario at `tests/flow.json` with `step_count: 1`, `authored_lines: 103`, and `compiled_lines: 1365` returns `{ findings: [] }`, whereas an oversized control with `step_count: 1`, `authored_lines: 1004`, and `compiled_lines: 1365` returns one `warn` finding with `code: "scenario-oversized"` and message `"Scenario tests/flow.json has 1004 lines (advisory limit: 1000)."`.

### `check_mocked_port_takes_parity`

Validates mocked `fixture.lookup` `cases[].args` top-level keys in top-level `simulation` and step `simulation_overrides` against the unique checkable owning prompt's declared `Takes` keys, returning `{ findings }`.

**Every non-empty `fixture.lookup` `cases[].args` object mocking a uniquely owned checkable prompt operation must use only top-level keys declared in that owner's `Takes` schema.**

- If `lint_suppress` includes `"mocked-port-owner-mismatch"` or `"all"` (case-insensitive), return `{ findings: [] }`.
- Ignore any prompt in `prompts` with `native_only: true` or whose `path` starts with or contains `.pdd/`, `fixtures/`, or `testdata/`. Normalize prefix and stem tokens by lowercasing and removing `-` and `_`. A prompt `Q` matches `<prefix>` when its part directory (first segment after `prompts/`, or any `/<prefix>/` segment) matches `<prefix>` (case-insensitive or normalized), its filename stem (without `.prompt.md`) equals `<prefix>`, ends with `-<prefix>`, or equals `<prefix>` after normalization, or `<part>_<stem>` equals `<prefix>` after normalization.
- Inspect bindings in deterministic order: first top-level `simulation` entries sorted lexicographically by port key, then each step in `steps` (in input order) inspecting `step.simulation_overrides` (object maps sorted by port key, or array items `{ port | operation, binding }` in array order).
- Consider only `fixture.lookup` bindings (`action == "fixture.lookup"` or `kind == "fixture.lookup"`). Split `port_key` at the first `.` into `<prefix>` and `<op>`. Skip unqualified keys (no `.`) and built-in prefixes (`compute`, `clock`, `time`, `state`, `world`, `kv`, `key-value`, `collection`, `blob`, `sql`).
- Find all non-`native_only` prompts in `prompts` that match `<prefix>` and expose an operation whose exact `name` equals `<op>`. When `0` or `2+` prompts match (ambiguous multi-owner), skip with `0` findings. Let `Q` be the unique owning prompt and `Q.takes_keys` be its declared top-level `Takes` keys (both required and optional keys). When `Q.takes_keys` is omitted or empty, skip with `0` findings.
- Inspect `binding.cases` in order. Skip any case whose `args` is omitted, `null`, not a JSON object, or empty `{}`. Compare only **top-level keys** of `args` without flattening nested objects. Collect every key in `args` not present in `Q.takes_keys`, sorted lexicographically (`unknown_keys`).
- If `unknown_keys` is non-empty, emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `path: scenario_path`, `line: 1`, `code: "mocked-port-owner-mismatch"`, `category: "scenario"`, `severity: "error"`, `rerun: "pdd lint"`, naming `port_key`, every key in `unknown_keys`, and `Q.path#op`, and stop emitting further findings for `port_key` (at most `1` finding per `port_key` across the scenario).
- When every top-level key in `args` appears in `Q.takes_keys` — including partial subsets of declared keys, optional keys, or empty `{}` args — emit `0` findings.

For example: if `prompts/billing/invoices.prompt.md` is the unique prompt owning `billing.closeInvoice` with `takes_keys: ["invoice_id", "reason"]`, a `fixture.lookup` case with `args: {"invoiceId": "inv-1"}` emits `1` `mocked-port-owner-mismatch` error naming `"invoiceId"` and `prompts/billing/invoices.prompt.md#closeInvoice`, whereas `args: {"invoice_id": "inv-1"}` and `args: {}` emit `0` findings.

## Deterministic offline runtime-parity guards

Offline scenario linting enforces four deterministic `error` guards (each cleanly suppressible via scenario JSON `"lint_suppress": ["<code>"]` or prompt `<!-- pdd-lint-disable <code> -->`):

1. **`self-bound-port-prompt` & `port-prompt-recursion-cycle` (`error`):** Reject any step entering `P#op` directly while effective `simulation` binds `port.prompt`/`fake.prompt`/`http.prompt` to `P#op`, and reject static cycles across adapter bindings.
2. **`unbacked-world-mutation` & `unbacked-world-seed` (`error`):** Reject world assertions expecting a mutation on a pointer uncovered by any write-capable storage port active in execution order up through that step, and reject non-empty seeded `initial_world` containers (excluding `clock` and empty `$seed` placeholders) uncovered by any read/write storage port. Pointer coverage follows RFC 6901 tokenization (`~0` for `~`, `~1` for `/`), treating `""` as document root and `"/"` strictly as the empty-string root key without stripping trailing slashes. Scenario lint and preflight findings compute accurate 1-based JSON line numbers from authored scenario files using typed JSON path segments (preventing dotted-key collisions) and section-scoped spans (preventing step checks from matching identical pointers in `input`), and attach specific fix hints (including leading-`/` suggestions for seed pointers and nearest-match or `.prompt.md` hints for `entry-missing`).
3. **`undeclared-html-selector` & `undeclared-screen-action` (`error`):** Reject `html_*` check `#id` selectors and DOM `handle_event` control targets not declared in the target screen prompt or its linked UI prompts.
4. **Structural `mocked-port-owner-mismatch` (`error`):** Reject mocking `<prefix>.<op>` when a linked prompt in transitive `## Dependencies` owns `<prefix>.<op>`, when non-error mock responses omit required top-level `Returns` keys declared by the owner, or when `fixture.lookup` `cases[].args` uses top-level argument keys not declared in the unique owning prompt's structured `Takes` schema (`check_mocked_port_takes_parity`).
