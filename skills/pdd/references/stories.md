# Stories and scenario JSON

A **Story** states one cohesive standalone user loop (`<= 35` lines, `1–6` criteria) so a person can read and approve it in about a minute.

## 1. When to write, edit, or skip a Story

- **`0` Stories + `"No Story: <reason>"` PR line:** Internal refactors, `kind: native-only` plumbing, or changes already covered by an existing Story.
- **Edit the existing Story:** When extending an existing user-facing slice, update its Story and scenario rather than minting a duplicate.
- **`1` Story per cohesive standalone user loop:** Keep related steps of one loop together (`1–3` Stories for small apps; `<= 35` lines, `1–6` criteria each).
- **Technical invariants belong in `.prompt.md`:** Keep schema edge cases, normalization, buffer limits, and security invariants in `.prompt.md` (verified natively), never in `user_stories/*.md`.
- **Responsive viewport checks stay out of Stories:** Never add fake viewport switchers (`Desktop | Tablet | Mobile`) or contrast/overlay test controls to Stories, `contracts/*.md`, or production UI; sweep viewports externally with `pdd test --screen` or a headless browser ([ui-and-screens.md](ui-and-screens.md#6-run-and-test-the-screen)).

## 2. Story structure

1. `# Title`: the user loop in plain words.
2. One role line: `As a <specific role>, I want <action>, so that <reason>.`
3. `## Acceptance criteria`: `1` to `6` numbered items starting at `1.` (the only numbered list in the file), one item per line, straight quotes (`"`). Start each item with a short bold name in lowercase kebab case. The first item names the real user-facing surface.
4. Optional bullet (`-`) sections: `## What must not change` and `## Rules to check` (user-visible forbidden outcomes only).

```markdown
# Finish a task

As a person who keeps a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. **done-task** `todo done 4` prints "Done #4: Call mom", exits with code 0 and saves task #4 as done.
2. **other-task** Task #1 stays not done.
3. **missing-task** `todo done 9` prints "todo: no task #9" to stderr, exits with code 1 and saves nothing.

## Rules to check

- Marking an unknown task fails cleanly. Forbidden: mutating any saved task when the id is missing.
```

- **Authoring rules:** Name a specific role and concrete values (`"Sam"`, `"08:30"`, `"$9.00"`), never `"a user"` or vague fillers (`"correctly"`, `"gracefully"`). Keep implementation code out of Stories, put large fixtures in `tests/`, and ground negative criteria with `calls = 0`, unchanged `world`, or `simulation_overrides`.

## 3. Compact scenario JSON (`tests/<slug>.json`)

Place `<slug>.json` in `tests/` or `test/` (or `tests/runtime/` when native tests live in `tests/`). PDD finds `user_stories/<slug>.md` from the filename. Group each step’s checks by the criterion names in that Story. Omit `schema_version`, `story_path`, `criteria`, `criteria_scope`, and `check_exemptions` from the test.

- **Single-file Prompt-Space edits & `--affected` CI:** Edit the Story's `tests/<slug>.json` directly in place — never fork `.delta.json` companion files for Prompt-Space PRs. Prompt-only PRs run Prompt Space (`pdd test`) without running `--target code` against unchanged code, and code PRs run `pdd test --target code --affected` scoped to changed modules. In rare mixed-module cases where a new Prompt-Space step lands before Code Space catches up, add 1 line `"target": "prompt"` on that step (never on check objects) and remove it when Code Space implements that step. Offline `pdd lint --diff` rejects silent deletion of negative or security probes on surviving criteria (`dropped-negative-probes`).
- **Splitting cases & anti-deferral (`scenario-oversized`):** When a single scenario genuinely exceeds the advisory `15`-step cap, split into `<slug>.<variant>.json` sibling files (each with its own starting world; exact checks across siblings cover the Story together, and selecting one file runs just that file while the Story stays partial) — never drop Prompt-Space assertions or negative/security probes to Code Space to get under `15` steps.
- **Editing a promise:** Keep the name when you move, renumber, or clarify the same outcome. Give a changed outcome a new name and update its checks. Names match literally within one Story.
- **Older repositories:** Run `pdd migrate` to give existing criteria names and update their tests.

- **Derive expected values & lint after integration:** Derive expected values from the Story while drafting. Run fast offline `pdd lint` once all paired files are written (after parallel workers finish, not mid-flight) to verify pointers, operators, simulation mocks, and criterion coverage with zero network or AI calls.
- **Setup steps & checks:** Omit `"checks"` on pure setup/steering steps. Cover every Story criterion with `>= 1` exact check across the Story’s files, adding as many exact checks and multi-step flows (retries, save/reload, pause/resume) as needed to prove real behavior without duplicating assertions on unchanged fields across steps. Always keep assertions on forbidden state mutations or side effects for negative/rejection criteria and invariants, while still checking any required failure side effects (such as audit logs or retry counters). Group multiple criteria proved by the same step on that step (`result`, `error`, `world`, `calls`, `html_exists`, `html_text`, `html_attr`, `html_count`; use `/body#json:/field` to inspect JSON-encoded HTTP bodies; exact operators `=`, `!=`, `<`, `<=`, `>`, `>=`, `not_contains`, `one_of`, `count`, `all_in`, `integer_relation`, with `calls` allowing `=`/`!=`/`one_of`/`count` and `error` using `=`/`!=`/`one_of` such as `["error", "/code", "=", "not_found"]`; supplemental `contains`/`exists` must pair with an exact check).
- **Avoid brittle full-string checks:** Assert structured outputs and key fields (such as `/body#json:/field`, `/state/...`, `/exit_code`, or focused `html_attr`/`html_text` on dedicated elements) rather than raw full-`/stdout` serialized JSON equality or exact full-HTML/button strings carrying dynamic suffixes; when checking formatted text or badges, pair `contains` with an exact check on a structured field or status element.
- **Chaining, seeds & size:** Chain prior outputs in `"input"` via `{"$step": "step-id#/field"}` for real state transitions (never in `"checks"` — write expected values literally). To reach an edge state without repetitive steering steps, you may seed `initial_world` or pass a valid, prompt-documented reachable starting `"input"` (matching `render`'s state schema for UI screens) directly, keeping chained `$step` flows for real transitions and whenever reaching that state is itself part of the Story. Reuse shared worlds via `"initial_world": {"$seed": "contracts/seed-world.json", "set": {...}}`. Keep readable JSON for clean Git diffs (`5–8` steps typical, cap `15`, `<= 16 KiB` world/seeds, omit `"model"`).

### Template A: Backend / API logic & multi-port mock

*HTTP server/socket transport wrappers are `kind: native-only`; test HTTP handlers, services, libraries, and data pipelines directly with this template (use `/body#json:/field` for JSON-encoded HTTP bodies).*

```json
{
  "entry_path": "prompts/orders.prompt.md",
  "initial_world": {"kv": {"stock": {"sku-1": 1}}, "events": []},
  "simulation": {
    "stock.get": "kv.get(/kv/stock, key=/key)",
    "stock.put": "kv.put(/kv/stock, key=/key, value=/value)",
    "audit.emit": {"action": "port.write", "world_pointer": "/events", "result_template": {"ok": true}}
  },
  "steps": [
    {
      "id": "reserve-ok",
      "op": "handle_request",
      "input": {"method": "POST", "path": "/orders", "body": {"sku": "sku-1", "qty": 1}},
      "checks": {
        "reserve-stock": [["result", "/status", "=", 201], ["result", "/body#json:/status", "=", "reserved"], ["world", "/kv/stock/sku-1", "=", 0], ["calls", "audit.emit", "=", 1]]
      }
    },
    {
      "id": "reserve-empty",
      "op": "handle_request",
      "input": {"method": "POST", "path": "/orders", "body": {"sku": "sku-1", "qty": 1}},
      "checks": {
        "reject-overbook": [["result", "/status", "=", 409], ["result", "/body#json:/code", "=", "out_of_stock"], ["calls", "stock.put", "=", 0]]
      }
    }
  ]
}
```

### Template B: CLI program

```json
{
  "entry_path": "prompts/todo.prompt.md",
  "initial_world": {"kv": {"tasks": [{"id": 1, "title": "Buy milk", "done": false}, {"id": 4, "title": "Call mom", "done": false}]}},
  "simulation": {
    "world_store.get": "kv.get(/kv, key=/key)",
    "world_store.put": "kv.put(/kv, key=/key, value=/value)"
  },
  "steps": [
    {"id": "seed-extra", "op": "main", "input": {"argv": ["add", "Pay rent"]}},
    {
      "id": "done-4",
      "op": "main",
      "input": {"argv": ["done", "4"]},
      "checks": {
        "done-task": [["result", "/stdout", "=", "Done #4: Call mom\n"], ["result", "/exit_code", "=", 0], ["world", "/kv/tasks/1/done", "=", true]],
        "other-task": [["world", "/kv/tasks/0/done", "=", false]]
      }
    },
    {
      "id": "missing-9",
      "op": "main",
      "input": {"argv": ["done", "9"]},
      "checks": {
        "missing-task": [["result", "/stderr", "=", "todo: no task #9\n"], ["result", "/exit_code", "=", 1], ["calls", "world_store.put", "=", 0]]
      }
    }
  ]
}
```

### Template C: UI screen

**Record or author cleanly:** once the prompt exists (parallel Wave-1 workers draft from the locked contract), you may record clicks with `pdd mcp` (`try_open` → `try_run` → `try_save_case`) and trim, or author scenario JSON directly when MCP is unavailable. Open with `render` (`{"state": {}}`) and send actions via `handle_event` (`button`, `key`, `submit`, `link`, `tick`). Assert rendered `html_*` (`html_exists`, `html_text`, `html_attr`, `html_count`) on initial render, view/screen/status switches, errors/modals, and key promised visible outcomes (such as an updated score or message); use `/state/...` for internal or intermediate state changes rather than repeating unchanged labels or redundant steps (`5–8` focused steps typical). HTML selectors must target a single element with a tag prefix (write `tag#id` like `span#score` or `div.cell` — never bare `#score` or CSS combinators like `#board .cell` or `div#board > div.cell`).

```json
{
  "entry_path": "prompts/counter.prompt.md",
  "steps": [
    {
      "id": "open",
      "op": "render",
      "input": {"state": {}},
      "checks": {
        "render-controls": [["html_exists", "button#start"], ["html_text", "span#score", "=", "0"], ["html_count", "button", "=", 2]]
      }
    },
    {"id": "start", "op": "handle_event", "input": {"state": {"$step": "open#/state"}, "event": {"kind": "button", "target": "start", "value": "start"}}},
    {
      "id": "move-up",
      "op": "handle_event",
      "input": {"state": {"$step": "start#/state"}, "event": {"kind": "key", "target": "board", "value": "ArrowUp"}},
      "checks": {
        "score-move": [["html_text", "span#score", "=", "1"], ["result", "/state/running", "=", true], ["result", "/state/score", "=", 1]]
      }
    }
  ]
}
```

### Common syntax cheat sheet

Form `submit` puts its `fields` map inside `event.value` (keyed by input `name`, or `id` when unnamed; never `event.fields`). Boolean HTML attributes require `""` (never bare `[disabled]` or `[checked]`): use `html_attr` with `=` for an exact check, or `html_exists` with `[attr=""]` paired with an exact check. Bind external services under top-level `simulation` (seed matching `initial_world` keys such as `events: []` and `clock: {"now": "2026-01-01T00:00:00Z"}`; see §4):

```json
{
  "simulation": {"clock.now": "clock.now", "mail.send": "port.write(/events)", "svc.get": "fake.prompt(prompts/svc.prompt.md#get)"},
  "input": {"state": {"$step": "open#/state"}, "event": {"kind": "submit", "target": "item-form", "value": {"title": "Ship"}}},
  "checks": {"save-disabled": [["html_attr", "button#save", "disabled", "=", ""], ["html_exists", "input#agree[checked=\"\"]"]]}
}
```

## 4. Simulation port bindings and `--live-local`

Omitted `null` pointers auto-fill; run fast offline `pdd lint` to validate every binding key and pointer.

| Family | Action / shorthand | Key fields |
|---|---|---|
| Key-value / world | `"kv.get(/kv, key=/key)"`, `"kv.put(/kv, key=/key, value=/value)"`, `"world.read(/p)"`, `"world.write(/p, value=/v)"` | 1-line shorthands (omit `/kv` only when keys sit at root `/`; full `key-value.get\|put`, `world.read\|write` also supported) |
| Record collection | `collection.get` / `collection.get-or-null` / `collection.merge` | `world_pointer`, `key_argument_pointer`, `item_key_pointer` (+ `value_argument_pointer` on `merge`) |
| SQL / tables | `"sql.rows(/db)"`, `"sql.exec(/db)"` *(shorthands for `sql.execute`)* | `world_pointer`, `statement_argument_pointer` (`statement=/sql`), `parameters_argument_pointer` (`params=/params`), `result_mode: "rows"\|"empty"` *(in-memory SQLite; also `"native"`, `"json-rows"`, `"json-row"`, `"json-value"`, `"boolean"`)* |
| Clock | `"clock.now"` *(or `"clock.now(result=/now)"`)* | Deterministic ISO-8601 timestamp from `initial_world.clock` |
| Blob / UTF-8 files | `"blob.read(/files)"` / `"blob.write(/files)"` / `"blob.stat(/files)"` | `world_pointer`, `path_argument_pointer` (+ `content_argument_pointer` on `write`) |
| Varying service | `fixture.lookup` | `world_pointer` *(counter starting at `0`)*, `cases: [{args, call_index, result}]` |
| Write / error fake | `"port.write(/events)"` | `world_pointer`, `result_template` *(records args, returns fixed reply)* |
| Peer / adapter prompt | `"fake.prompt(prompts/svc.prompt.md#op)"`, `"http.prompt(target#op)"`, `"port.prompt(target#op)"` | Optional `, max_calls=10` (target under `## Dependencies`; full object form supports `request_mapping`/`response_mapping`) |
| Deterministic hash | `compute` (`compute.hash_utf8`, `compute.hash_json`) | Built-in `compute.*` ops are auto-bound *(keep keyed crypto/HMAC native)* |

- **`calls` targets (entry vs. peer ports):** 2-part `["calls", "<port>.<op>", "=", N]` targets ports declared on `entry_path` only (expands to `/resources/<entry_stem>-<port>-<op>`). When a port lives on a downstream peer prompt (`<peer_stem>.prompt.md`), write 3-part `["calls", "<peer_stem>.<port>.<op>", "=", N]` (or `"/resources/<peer_stem>-<port>-<op>"`); assert calls to a peer prompt node itself with `["calls", "internal:<peer>", "=", N]`.
- **Per-step faults (`simulation_overrides`):** Inject single-step faults via step-level `"simulation_overrides": [{"operation": "<port>.<op>", "criterion_id": "<criterion>", "failure_quote": "<exact failure phrase from the Story criterion>", "reason": "<why>", "binding": ...}]` (exact 5 keys; `criterion_id` must be checked in this step, `failure_quote` must quote an unnegated failure condition verbatim from that **Story acceptance criterion** — never from `.prompt.md` — and `binding` must be a `fixture.lookup` or `port.write` object (or `"port.write(/path)"` shorthand for `{"ok": true}`) without `bypass_reason`).
- **Dates, money & gate:** Use integer minor units ([prompting.md §4](prompting.md#4-behavioral-preservation-and-numerical-meaning)) and ISO-8601 strings with injected clocks. Follow the Prompt-Space gate (`pdd lint`, `pdd test --jit`, `pdd test --read --details`) in [SKILL.md](../SKILL.md) Step 3.

## Real dependencies

Declare local `spawn` and `tool` needs in `pdd.json`. `pdd test` simulates by default. Use `pdd doctor` to see what's missing. `pdd test <STORY> --live-local` and `pdd prove` run approved, ready needs in a throwaway sandbox. `--command-manifest` is optional and can only narrow execution. Exit `3` means `Not proved`.

For a Story that crosses runtime parts, map each clause to every part responsible for it. Assert the promised outcome at each part's real surface, including a case where one part fails or has no live evidence. Report each part as `Simulated`, `Live-local` or `Not proved`. A passing part cannot fill another part's missing proof.
