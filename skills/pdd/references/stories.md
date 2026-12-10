# Stories and scenario JSON

A **Story** states one cohesive standalone user loop — who acts, what they do, and what observable outcome they get — so a person can read and approve it in about one minute (`<= 35` lines, `1` to `6` criteria).

## 1. When to write, edit, or skip a Story

- **`0` Stories + `"No Story: <reason>"` PR line:** Internal refactors, `kind: native-only` plumbing, or changes already covered by an existing Story over an injected port.
- **Edit the existing Story:** When extending or changing an existing user-facing slice, update its Story and scenario rather than minting a duplicate.
- **`1` Story per cohesive standalone user loop:** Keep related steps of one loop together (`1–3` Stories for small single-module apps; size larger products to genuinely independent user loops, each `<= 35` lines with `1–6` criteria).
- **Technical invariants belong in `.prompt.md`:** Keep schema edge cases, normalization, buffer limits, and security invariants in `.prompt.md` (verified natively), never in `user_stories/*.md`.

## 2. Story structure

1. `# Title`: the user loop in plain words.
2. One role line: `As a <specific role>, I want <action>, so that <reason>.`
3. `## Acceptance criteria`: `1` to `6` numbered items starting at `1.` (the only numbered list in the file), one item per line, straight quotes (`"`). AC1 should name the real user-facing surface.
4. Optional bullet (`-`) sections: `## What must not change` and `## Rules to check` (user-visible forbidden outcomes only).

```markdown
# Finish a task

As a person who keeps a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. `todo done 4` prints "Done #4: Call mom", exits with code 0 and saves task #4 as done.
2. Task #1 stays not done.
3. `todo done 9` prints "todo: no task #9" to stderr, exits with code 1 and saves nothing.

## Rules to check

- Marking an unknown task fails cleanly. Forbidden: mutating any saved task when the id is missing.
```

### Five authoring rules

1. Name a specific role (`"a customer"`, `"a shop owner"`) and concrete values (`"Sam"`, `"08:30"`, `"$9.00"`), never generic `"a user"` or `"the system"`.
2. Keep implementation code and internal plumbing out of Stories (including inside fenced code blocks) — move implementation details to the owning `.prompt.md` and large sample fixtures to `tests/` or `fixtures/`. Exact values and short examples are fine when they define what the user actually sees; avoid vague fillers (`"correctly"`, `"gracefully"`).
3. Write `1` observable check per material claim without piling redundant assertions onto one claim.
4. Ground negative and failure criteria with `calls = 0`, unchanged `world` state, or `simulation_overrides`.
5. Keep long fixtures in the paired scenario JSON, not inline in the Story.

## 3. Compact scenario JSON (`tests/<slug>.json`)

Place `<slug>.json` in `tests/` or `test/` (use `tests/runtime/` or `test/runtime/` when the repo keeps native tests in `tests/` or `test/`). Keep compact scenario JSON directly on disk (`pdd lint` and `pdd test` accept it natively):

- Omit `schema_version`, `story_path`, and `criteria` so PDD infers `user_stories/<slug>.md` and binds numbered criteria automatically to current `ac-sha256-...` IDs.
- Set top-level `"entry_path"` (override per step when calling another prompt).
- Use top-level `"seeds"` + step `"from"` + `"patch"` to template repeated step inputs cleanly (do not combine `"from"` and `"input"` on the same step). All steps execute against top-level `"initial_world"` (carrying world mutations forward across sequential steps); in multi-part product repos, reuse the shared seed file via `initial_world: {"$seed": "contracts/seed-world.json", "set": {...}}` instead of copying world blobs into every test. Because `"patch"` uses RFC 7396 JSON Merge Patch (where `null` deletes keys), use `"set": {"/a/b": null}` to assign literal `null` or replace array elements.
- Chain `{"$step": "step-id#/field"}` directly against the step's returned object (for example `{"$step": "init#/state"}`, never `init#/result/state`), or mutate shared `"initial_world"` only for persistence criteria. `$step` works only inside step `"input"`; in `"checks"`, write the expected value literally (`pdd lint` refuses `$step` there).
- **UI steps:** Open a screen with a `render` step whose input is `{"state": {}}`. Send each user action as a `handle_event` step with `state` and `event`. Event shapes: button `{"kind": "button", "target": "start", "value": "start"}` (matching the button's action name, falling back to `target` when `value` is `null`); key `{"kind": "key", "target": "board", "value": "ArrowUp"}`; form `{"kind": "submit", "target": "order-form", "fields": {"qty": "5"}}`; link `{"kind": "link", "target": "nav-history", "href": "/history"}`; timer tick `{"kind": "tick", "timer_id": "main-tick", "generation": 1, "sequence": 1, "elapsed_ms": 1000}`. `target` is the HTML id that the prompt names.
- **HTML vs. `state` checks:** Check `html_*` on the initial render. Check it again only on a major screen or view change, where the layout itself changes. Check repeated in-screen updates (scores, counters, lists, board or grid positions, status changes) with `/state/...`. The runtime then verifies the behavior without a full HTML render on every step.
- Keep scenarios compact: **every criterion needs at least one exact check** (one cohesive step may verify multiple criteria; `5–8` steps typical, cap `15` steps, `<= 16 KiB` serialized `initial_world` + `seeds`, `<= 10` moves/rows/calls per step, `10` min server cap per step; split larger suites into focused companion files `tests/<Story>.<focus>.json`). Omit step `"model"`. Plain `pdd lint` shows the runtime size warnings as `runtime-warning`.

```json
{
  "entry_path": "prompts/todo.prompt.md",
  "initial_world": {
    "kv": {
      "tasks": [
        {"id": 1, "title": "Buy milk", "done": false},
        {"id": 4, "title": "Call mom", "done": false}
      ]
    }
  },
  "simulation": {
    "store.load": {"action": "key-value.get", "world_pointer": "/kv", "key_argument_pointer": "/key", "value_argument_pointer": null, "item_key_pointer": null, "item_value_pointer": null, "result_template": {"value": null}, "result_value_pointer": "/value"},
    "store.save": {"action": "key-value.put", "world_pointer": "/kv", "key_argument_pointer": "/key", "value_argument_pointer": "/value", "item_key_pointer": null, "item_value_pointer": null, "result_template": {"value": []}, "result_value_pointer": "/value"}
  },
  "steps": [
    {
      "id": "done-4",
      "op": "main",
      "input": {"argv": ["done", "4"]},
      "checks": {
        "1": [["result", "/stdout", "=", "Done #4: Call mom\n"], ["result", "/exit_code", "=", 0], ["world", "/kv/tasks/1/done", "=", true]],
        "2": [["world", "/kv/tasks/0/done", "=", false]]
      }
    },
    {
      "id": "missing-9",
      "op": "main",
      "input": {"argv": ["done", "9"]},
      "checks": {
        "3": [["result", "/stderr", "=", "todo: no task #9\n"], ["result", "/exit_code", "=", 1], ["calls", "store.save", "=", 0]]
      }
    }
  ]
}
```

## 4. Simulation port bindings and `--live-local`

Bind external `<port>.<op>` fakes strictly in scenario JSON `"simulation"` (keep one binding family per `<port>.*` prefix; bind only operations declared for that test's entry, or unused entries fail with `unknown-simulation-operation`):

| Outside resource | Binding `action` | Key config fields |
|---|---|---|
| Key-value store | `key-value.get` / `key-value.put` | `world_pointer`, `key_argument_pointer`, `value_argument_pointer`, `item_key_pointer` (`null`), `item_value_pointer` (`null`), `result_template`, `result_value_pointer` |
| Record list | `collection.get` / `collection.get-or-null` / `collection.merge` | `world_pointer`, `key_argument_pointer`, `value_argument_pointer`, `item_key_pointer`, `item_value_pointer`, `result_template`, `result_value_pointer` |
| SQL / table store | `sql.execute` | `world_pointer`, `statement`, `result_mode` (`"rows"`), `result_template`, `result_value_pointer` |
| Blob / UTF-8 files | `blob.read` / `blob.write` / `blob.stat` | `world_pointer`, `path_argument_pointer`, `content_argument_pointer`, `result_template`, `result_value_pointer` |
| Deterministic SHA-256 | `compute` (`compute.hash_utf8`, `compute.hash_json`) | `result_template: {"value": null}`, `result_value_pointer: "/value"` *(keep keyed crypto/HMAC in native tests)* |
| Fixed / varying service | `fixture.lookup` | `world_pointer`, `cases: [{args, call_index, result}]`, `result_template: null`, `result_value_pointer: ""` |
| Write-only / error fake | `port.write` | `world_pointer`, `result_template` |

- **Varying replies per call (`fixture.lookup`):** Use `world_pointer` pointing to a counter initialized to `0` in `initial_world` and match calls with `cases: [{"args": {"id": "book-7"}, "call_index": 1, "result": {"label": "Available"}}, {"args": {"id": "book-7"}, "call_index": 2, "result": {"label": "Reserved"}}]`.
- **Peer calls & per-step failure overrides:** Assert calls to a linked peer prompt with `["calls", "internal:<peer>", "=", 1]` (`<peer>` = filename stem without `.prompt.md`). To inject a failure on one step while other steps call the real peer, use step-level `"simulation_overrides": [{"operation": "peer.op", "criterion_id": "1", "failure_quote": "<un-negated phrase>", "reason": "...", "binding": {"action": "port.write"|"fixture.lookup", ...}}]`.
- **Owner-local commands (`--live-local`):** Run Stories against allow-listed local commands instead of simulated replies with `pdd test <STORY> --live-local --command-manifest /path/to/manifest.json` (add `--allow-live-writes` for writes, which require an interactive `yes` confirmation). Store the manifest outside uploaded Git source; shells (`sh`, `bash`, `node`, `python`, `env`) are refused (`shell: false`), listed `env` vars are redacted, and `--read`/`--retry` stay read-only. See `pdd test --help --all` for `pdd.local-commands.v1` and `pdd.live-local-manifest.v1`.

## 5. Check targets, operators, schemas, and dates

- **4 targets:** `result`, `error` (shorthand `["error", "=", "code"]`), `world`, `calls` (never `output`), plus HTML shorthands on the returned `html`: `["html_exists", "button#start"]`, `["html_text", "span#score", "=", "42"]`, `["html_attr", "button#start", "value", "=", "start"]` and `["html", "button", "labels_include", ["Start", "Pause"]]`. Write the tag in every selector (`span#score`, never `#score`, never CSS combinators like `>` or spaces, never `:not(...)`, and use `html_attr` for multi-class elements). `input` is valid only as a `ref_target` reference source.
- **14 exact operators:** `equals` (`=`), `not_equals` (`!=`), `not_contains`, `count`, `one_of`, `all_in`, `equals_ignore_case`, `at_least` (`>=`), `at_most` (`<=`), `lt` (`<`), `lte`, `gt` (`>`), `gte`, `integer_relation` (plus `html_exists`, `len>=`, `len<=`).
- **2 supplemental operators** (pair with at least one exact check on the same criterion): `contains` (`contains_all`), non-HTML `exists`.
- **Exact integer conservation (`integer_relation`):** check object or tuple `["result", "", "integer_relation", {"left": <expr>, "compare": "eq"|"le"|"ge", "right": <expr>}]` across `result`, `input`, and `world` using `field` (RFC 6901 pointer starting with `/`), `ref_target`/`ref_path`, `integer` (base-10 string), `sum` (2–8 operands), and `product` (2–8 operands).
- **Explicit `$contract` / `state_schema` rules:** top-level `"type": "object"`, explicit `properties`, `required`, `"additionalProperties": false`; single-string `type` (nullable uses `oneOf`); arrays require `items`; `$ref`, `$defs`, `anyOf`, `if` are refused.
- **Money & dates:** follow [prompting.md §4](prompting.md#4-behavioral-preservation-and-numerical-meaning) for integer minor units and rounding; use ISO-8601 date strings and inject clocks as input or a `clock.now` port.
- **Running checks:** Follow the Prompt-Space gate, `--jit` fallback, and two-strike stop rule in [SKILL.md](../SKILL.md) Step 3 (`pdd lint`, `pdd test --jit`, `pdd test --read <batch> --details`).
