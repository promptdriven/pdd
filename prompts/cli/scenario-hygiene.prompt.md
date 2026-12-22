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
| `lint_scenario` | Scenario file and repository snapshot | [LintFinding](../../contracts/lint-and-prove.md#lintfinding) list | — | `scenario-compile.compileScenario`, `check_frame_actions`, `check_mocked_port_owners`, `check_call_recursion_cycles` |
| `check_negative_probe_retention` | `{ story_path: text, base_scenarios: object[], head_scenarios: object[], surviving_criteria: text[] }` | `{ findings: LintFinding[] }` | — | — |
| `check_frame_actions` | `{ scenario_path: text, entry_path?: text, steps: object[], screen_prompts: object[] }` | `{ findings: LintFinding[] }` | — | — |
| `check_mocked_port_owners` | `{ scenario_path?: text, prompts: object[], simulation?: object }` | `{ findings: LintFinding[] }` | — | — |
| `check_call_recursion_cycles` | `{ scenario_path: text, entry_path?: text, steps: object[], simulation?: object, prompts: object[] }` | `{ findings: LintFinding[] }` | — | — |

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
- Check required external calls against scenario bindings. An operation-specific Calls section can name several required ports, including through an explicit peer call. When an interface table lists several ports for different branches, a positive call assertion identifies the required port. Report a missing or misspelled required binding as `invalid-simulation-binding`.
- Validate HTML selectors, simulation binding pointers, and result pointers. A pointer that cannot select a value from its specified result template reports `impossible-result-value-pointer`.
- Validate screen `handle_event` actions with `check_frame_actions` (`invalid-frame-action`), cross-part port-owner parity with `check_mocked_port_owners` (`mocked-port-owner-mismatch`), and static adapter recursion cycles with `check_call_recursion_cycles` (`port-prompt-recursion-cycle` and advisory `self-bound-port-prompt`). Offline lint derives their prompt inputs deterministically from Markdown outside fenced code blocks: `native_only` from YAML frontmatter `kind: native-only`; `control_ids` from `#<id>` suffixes of backticked `tag#<id>` entries and explicit inline-code click/submit/target values under `## Controls`; `documented_event_kinds` from backticked custom adapter event kinds explicitly named under `## External ports` or `## Controls`; `operations` from `## Interface`, `## Commands`, and `## Routes` tables (plus `### \`op\`` headings) with top-level `field:Type` or `{field, ...}` names in `Takes`/`Returns` as `takes_keys`/`returns_keys` (empty when prose-only) and backticked tokens in `Calls` as `calls`; and `external_ports` from qualified `<part>.<op>` entries under `## External ports` with their 1-based line number and any explicit top-level `Takes`/`Returns` field names.
- A merge patch that sets a key to `null` removes the key and warns with `patch-null-deletes-key`. A pointer assignment can store an actual null.
- When a scenario exceeds the advisory `15`-step `scenario-oversized` warning, advise splitting genuinely large multi-flow scenarios into `<slug>.<variant>.json` sibling files rather than dropping Prompt-Space assertions or negative probes to Code Space to get under 15 steps (and never creating `.delta.json` Prompt-PR forks).

### `check_frame_actions`

Validates every `handle_event` step in a scenario against the target screen prompt's declared controls and allowed event kinds, returning `{ findings }`.

**A screen scenario event must use a supported event kind and target a declared control ID on that screen.**

Inspect steps in input order. For each step whose `op` (or `operation`) equals `"handle_event"`, resolve its target prompt path from `step.entry_path` when present and non-blank, falling back to top-level `entry_path`. Find the matching entry in `screen_prompts` by that resolved prompt path. Skip steps when no prompt path resolves, when no matching screen prompt exists, when the screen prompt has `native_only: true`, when `control_ids` is empty or omitted, or when `step.input` or `step.input.event` is omitted, `null`, not a JSON object, or contains `$step` or `$step_result`.

1. **Event kind:** Standard UI event kinds are `button`, `key`, `submit`, `link`, and `tick`. Accept `event.kind` when it is a non-blank string matching one of those 5 standard kinds OR listed in the screen prompt's `documented_event_kinds` (custom adapter event kinds explicitly backticked under `## External ports` or `## Controls`). Otherwise emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `code: "invalid-frame-action"`, `severity: "error"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`, naming the step `id`, the offending `event.kind`, and the standard kinds (`button`, `key`, `submit`, `link`, `tick`), and move to the next step.
2. **Control target:** For `button`, `submit`, and `link` events only, require `event.target` to be a non-blank string matching at least one entry in `control_ids`. An entry matches either by exact string equality (`event.target` equals the control ID) or by parameterized template match where `<param>`, `{param}`, or `:param` placeholders in the control ID match one or more non-whitespace, non-`/` characters. Exempt `key`, `tick`, and documented custom adapter event kinds from control-ID matching because they target boards, viewports, timers, or adapter channels rather than button or form IDs. When no `control_id` matches, emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `code: "invalid-frame-action"`, `severity: "error"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`, naming the step `id`, `event.kind`, `event.target`, and the target screen prompt path.

For example: on a screen declaring `control_ids: ["refresh", "open-<orderId>"]` and `documented_event_kinds: ["pushFrame"]`, `button` targeting `open-order-42`, `key` targeting `board`, and `pushFrame` targeting `stream-box` all produce `0` findings, while `button` targeting `approve-ghost` and `telepathy` targeting `refresh` emit `2` `invalid-frame-action` errors.

### `check_mocked_port_owners`

Compares qualified `<part>.<op>` external port declarations and scenario mocks against real checkable prompts under `prompts/<part>/`, returning `{ findings }`.

**A mocked or declared `<part>.<op>` port must not shadow an existing checkable prompt file or contradict its unique owning prompt's top-level argument or result fields.**

This offline check mirrors the hosted Prompt Interpreter's whole-program port-owner admission rule so mismatches fail locally before upload. Ignore any prompt with `native_only: true` or whose path lies under `.pdd/`, `fixtures/`, or `testdata/`. Normalize operation and stem names by lowercasing and removing `-` and `_`. For every remaining prompt under `prompts/<part>/` (at any nesting depth, with filename `<stem>.prompt.md`):

- Index each operation `{ name, takes_keys, returns_keys }` by its `<part>` and normalized operation name as an owning prompt operation.
- When the prompt exposes at least one operation, also index it by its `<part>` and normalized filename stem as an owning prompt stem.

Skip unqualified keys (missing `.`) and built-in prefixes (`compute.`, `clock.`, `time.`, `state.`, `world.`, `kv.`, `key-value.`, `collection.`, `blob.`, `sql.`). All key comparisons operate strictly on **top-level object keys only** without flattening nested objects. Evaluate two sources in deterministic order — first prompts sorted lexicographically by `path` (checking each prompt's `external_ports` in order), then `simulation` keys sorted lexicographically when `simulation` and a non-empty `scenario_path` are provided:

1. **Prompt `external_ports`:** Split `key` at the first `.` into `<part>` and `<op>`.
   - If zero owning prompt operations match `<part>` and normalized `<op>`, and exactly `1` owning prompt stem matches `<part>` and normalized `<op>` on a different prompt `Q`, emit `code: "mocked-port-owner-mismatch"`, `severity: "error"`, `category: "prompt dependency"`, `path: prompt.path`, `line: port.line` (or `1` when omitted), naming `key`, `Q.path`, and `Q`'s exposed operations.
   - If exactly `1` owning prompt operation `Q` matches `<part>` and normalized `<op>` on a different prompt, and either (a) both `port.takes_keys` and `Q.takes_keys` are non-empty with zero top-level keys in common, or (b) both `port.returns_keys` and `Q.returns_keys` are non-empty with zero top-level keys in common, emit `code: "mocked-port-owner-mismatch"`, `severity: "error"`, `category: "prompt dependency"`, `path: prompt.path`, `line: port.line` (or `1` when omitted), naming `key` and `Q.path#Q.name`.
2. **Scenario `simulation` mocks:** Skip adapter bindings whose `action` is `port.prompt`, `fake.prompt`, `http.prompt`, `service.prompt`, or `prompt.mapping-required` (or string shorthands for those actions). For each remaining mocked key `<part>.<op>`:
   - If zero owning prompt operations match `<part>` and normalized `<op>`, and exactly `1` owning prompt stem `Q` matches `<part>` and normalized `<op>`, emit `code: "mocked-port-owner-mismatch"`, `severity: "error"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`, naming `key`, `Q.path`, and `Q`'s exposed operations. This check intentionally applies across all checkable prompts under `prompts/<part>/`, including a scenario's own entry prompt, because a scenario `simulation` mock shadows an external port rather than invoking a declared operation on `Q`.
   - If exactly `1` owning prompt operation `Q` matches `<part>` and normalized `<op>`:
     - For `action: "port.write"`, `result_template` is the reply returned to the caller (while call arguments are appended to `world_pointer`), so if `result_template` is a non-empty JSON object and `Q.returns_keys` is non-empty with zero top-level keys in common, emit `code: "mocked-port-owner-mismatch"`, `severity: "error"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`, naming `key` and `Q.path#Q.name`.
     - For `action: "fixture.lookup"` strictly when `result_value_pointer` is `""` or omitted and `result_template` is `null` or omitted, each case's `args` is the call's top-level argument object and `result` is the complete root reply returned to the caller. Inspect `cases` in order; if any case has a non-empty object `result` with zero top-level keys in common with non-empty `Q.returns_keys`, or a non-empty object `args` with zero top-level keys in common with non-empty `Q.takes_keys`, emit one `mocked-port-owner-mismatch` error (`severity: "error"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`) for `key` and stop checking further cases for that key.

When `2` or more owning prompts match, when either compared top-level key set is empty, or when at least one top-level key overlaps, emit `0` findings.

For example: if `prompts/billing/invoices.prompt.md` exposes `closeInvoice` with `returns_keys: ["closed", "error"]`, mocking `billing.closeInvoice` with `port.write` and `result_template: {"ok": true}` emits `1` `mocked-port-owner-mismatch` error, while `result_template: {"closed": true, "error": null}` emits `0` findings.

### `check_call_recursion_cycles`

Builds the static operation call graph for each scenario step across `port.prompt`, `fake.prompt`, and `http.prompt` adapter bindings and linked peer calls, returning `{ findings }`.

**Static recursion cycles routed through `port.prompt`, `fake.prompt`, or `http.prompt` adapter bindings are rejected offline as unsafe harness wiring, while intra-prompt and peer-only recursion never fires and self-bound step simulations warn.**

```mermaid
flowchart TD
  S["Start at step entry operation"] --> G["Build step adapter and peer edges"]
  G --> C{"Reachable cycle via adapter binding?"}
  C -- Yes --> E["Emit recursion cycle error"]
  C -- No --> B{"Step directly enters self-bound adapter?"}
  B -- Yes --> W["Emit self-bound adapter warning"]
  B -- No --> OK["Step passes cleanly"]
```

Ignore prompts with `native_only: true`. Process `steps` in input order. For each step, resolve its entry prompt path from `step.entry_path` when present and non-blank, falling back to top-level `entry_path`, and its entry operation from `step.op` (or `step.operation`). Skip a step if either its resolved entry prompt path or operation is missing or blank.

1. **Effective adapter map:** Merge top-level `simulation` with any `step.simulation_overrides` (later override replaces an earlier binding for the same port key). Recognize both canonical object bindings (`{ action: "port.prompt" | "fake.prompt" | "http.prompt", target: "<prompt_path>", operation: "<op_name>" }`) and compact string shorthands (`port.prompt(<target>#<op>[, ...])`, `fake.prompt(<target>#<op>[, ...])`, `http.prompt(<target>#<op>[, ...])`), mapping each bound port key to `(target, operation)`.
2. **Directed call edges:** For every non-`native_only` prompt `P` and operation `op` in `prompts`, inspect each `call` in `op.calls`:
   - If `call` matches a port key in the step's effective adapter map, add an **adapter edge** from `(P, op)` to the bound `(target, operation)`.
   - Else if `call` has the form `<stem>.<peer_op>` matching a unique distinct non-`native_only` prompt `Q` (whose filename stem is `<stem>` and that `P` links under `## Dependencies`, or that is the unique matching prompt in `prompts` when dependency links are omitted) exposing `peer_op`, add a **peer edge** from `(P, op)` to `(Q, peer_op)`.
   - Never add intra-prompt edges that do not traverse an adapter binding or a distinct peer prompt.
3. **Adapter cycle check:** Walk reachable nodes from the step's entry `(entry_path, op)` in deterministic call order. If any reachable directed cycle `(A, opA) -> ... -> (A, opA)` (whether returning to the step entry or trapped in a downstream reachable loop) traverses at least `1` **adapter edge** (`port.prompt`, `fake.prompt`, or `http.prompt`), emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) for this step with `code: "port-prompt-recursion-cycle"`, `severity: "error"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`, naming the step `id` and the cycle nodes in traversal order. Pure intra-prompt and peer-only cycles that traverse `0` adapter edges never emit `port-prompt-recursion-cycle`; any cycle routed through a prompt adapter binding is rejected by design as an unsafe test-harness loop (authors who intentionally route bounded recursion through a prompt adapter can downgrade or disable `port-prompt-recursion-cycle` via `pdd.json` `lint.rules`). Skip step 4 for this step because the hard cycle error supersedes the weaker self-bound warning.
4. **Self-bound shadow check:** When step 3 finds no adapter cycle for this step, check whether any entry `port_key -> (target, operation)` in this step's effective adapter map satisfies `target == entry_path` and `operation == op`. If so, emit one [LintFinding](../../contracts/lint-and-prove.md#lintfinding) with `code: "self-bound-port-prompt"`, `severity: "warn"`, `category: "Story hygiene"`, `path: scenario_path`, `line: 1`, naming the step `id`, `port_key`, and `entry_path#op`, and advising scoping that adapter binding to caller steps via `simulation_overrides` or splitting direct unit steps from cross-part journeys.

For example: if `prompts/api/orders.prompt.md#create` calls `inventory.reserve` (`port.prompt` to `prompts/inventory/stock.prompt.md#reserve`) and `reserve` calls `api.create` (`port.prompt` back to `prompts/api/orders.prompt.md#create`), `check_call_recursion_cycles` emits `1` `port-prompt-recursion-cycle` error; if step `list` enters `prompts/relay/pool.prompt.md#getSnapshot` (which calls only `clock.now`) while `simulation` binds `relay.getSnapshot` to `port.prompt(prompts/relay/pool.prompt.md#getSnapshot)`, it emits `1` `self-bound-port-prompt` warning.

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
