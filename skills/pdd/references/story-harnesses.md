# Story harnesses

Read this guide when a Story needs outside effects, shared fixtures, owner-local commands, or cross-space CI selection. Start with the [Story format and check operators](stories.md).

## Worlds and fixtures

Seed `initial_world` with the state a scenario needs. You can instead pass a valid, prompt-documented reachable starting `input` (matching `render`'s state schema for a screen) to reach an edge without repetitive steering. Use chained `$step` inputs when reaching the state is itself part of the Story.

Share fixture worlds with `"initial_world": {"$seed": "contracts/seed-world.json", "set": {...}}`. Put large test fixtures in `tests/` and keep each world and seed within `16 KiB`. Seed keys that match the port bindings, such as `events: []` and `clock: {"now": "2026-01-01T00:00:00Z"}`. Use injected clocks and ISO-8601 dates, and represent money as [integer minor units](prompting.md#4-behavioral-preservation-and-numerical-meaning).

## Simulation port bindings

Mock each external operation under top-level `simulation`. Unspecified or `null` pointers auto-fill. Use offline `pdd lint` to validate binding keys and pointers.

| Family | Action / shorthand | Key fields |
|---|---|---|
| Key-value / world | `"kv.get(/kv, key=/key)"`, `"kv.put(/kv, key=/key, value=/value)"`, `"world.read(/p)"`, `"world.write(/p, value=/v)"` | 1-line shorthands (omit `/kv` only when keys sit at root `/`; full `key-value.get\|put`, `world.read\|write` also supported) |
| Record collection | `collection.get` / `collection.get-or-null` / `collection.merge` | `world_pointer`, `key_argument_pointer`, `item_key_pointer` (+ `value_argument_pointer` on `merge`) |
| SQL / tables | `"sql.rows(/db)"`, `"sql.exec(/db)"` *(shorthands for `sql.execute`)* | `world_pointer`, `statement_argument_pointer` (`statement=/sql`), `parameters_argument_pointer` (`params=/params`), `result_mode: "rows"\|"empty"` *(in-memory SQLite; also `"native"`, `"json-rows"`, `"json-row"`, `"json-value"`, `"boolean"`)* |
| Clock | `"clock.now"` *(or `"clock.now(result=/now)"`)* | Deterministic ISO-8601 timestamp from `initial_world.clock` |
| Blob / UTF-8 files | `"blob.read(/files)"` / `"blob.write(/files)"` / `"blob.stat(/files)"` | `world_pointer`, `path_argument_pointer` (+ `content_argument_pointer` on `write`) |
| Varying service | `fixture.lookup` | Stateless: `cases: [{args, result}]` · Indexed: `world_pointer` *(counter starting at `0`)* + `cases: [{args, call_index, result}]` *(`call_index` starts at `1`)* |
| Write / error fake | `"port.write(/events)"` | `world_pointer`, `result_template` *(records args, returns fixed reply)* |
| Peer / adapter prompt | `"fake.prompt(prompts/svc.prompt.md#op)"`, `"http.prompt(target#op)"`, `"port.prompt(target#op)"` | Optional `, max_calls=10` (target under `## Dependencies`; full object form supports `request_mapping`/`response_mapping`) |
| Deterministic hash | `compute` (`compute.hash_utf8`, `compute.hash_json`) | Built-in `compute.*` ops are auto-bound *(keep keyed crypto/HMAC native)* |

For example, `"simulation": {"clock.now": "clock.now", "mail.send": "port.write(/events)", "svc.get": "fake.prompt(prompts/svc.prompt.md#get)"}` binds a clock, a write log, and a peer prompt. To combine exact-argument reads (`fixture.lookup`) with `port.write` (or `port.prompt` / `clock.now`) on the same `<resource>.*` prefix across one or more directly entered modules, use indexed `fixture.lookup` (a `0`-seeded counter at `world_pointer` plus explicit one-based `call_index` per case) so both operations share kind `port` without renaming prefixes.

### Binding rules (`invalid-simulation-binding`)

- **One resource kind per prefix:** All top-level `simulation` keys sharing the prefix before the first `.` (`<resource>.<op>`) must share a compatible resource kind:
  - `world.read` / `world.write` → `key-value`
  - `clock.now` / `port.write` / `port.prompt` → `port`
  - `blob.read` / `blob.write` / `blob.stat` → `blob`
  - `sql.execute` → `sql`; `http.prompt` → `http`; `service.prompt` → `command|http|model|port`
  - `fixture.lookup` **with** `world_pointer` → `command|port`; **without** `world_pointer` → `blob|command|http|model`
  - Mixing incompatible kinds under one prefix (for example stateless `fixture.lookup` on `api.get` with `port.write` on `api.post`) fails `invalid-simulation-binding`. Either add `world_pointer` + `call_index` to make `fixture.lookup` a `port`, or use separate resource prefixes.
- **Both `fixture.lookup` case shapes:**
  - **Stateless** (no `world_pointer`): each row has exact keys `{"args": {...}, "result": ...}` with unique `args` objects (`call_index` is forbidden).
  - **Indexed** (with `world_pointer` pointing to a `0`-based integer counter in `initial_world`): each row has exact keys `{"args": {...}, "call_index": 1, "result": ...}` where `call_index` is **1-based** (`1..1024`, unique); the counter starts at `0` in `initial_world` and increments before matching call `1`, `2`, etc.

### Multi-prompt steps (`entry_path`) and closure narrowing (`pdd-boundary`)

- **Per-step `entry_path`:** Set `"entry_path"` on an individual step to override the scenario's top-level `"entry_path"` when chaining multiple prompts or parts in one Story or Journey:
  ```json
  {"id": "notify", "entry_path": "prompts/notify.prompt.md", "op": "send", "input": {"order_id": {"$step": "create#/id"}}}
  ```
- **Story `pdd-boundary` block:** If a Story triggers a large-closure warning, narrow its runtime prompt closure by adding one top-level `pdd-boundary` fenced block (surrounded by blank lines, one repo-relative `.prompt.md` path per line, no `.` or `..` segments, and no raw HTML outside fences) inside `user_stories/<slug>.md`:
  ````markdown
  ```pdd-boundary
  prompts/orders.prompt.md
  prompts/pricing.prompt.md
  ```
  ````

### Call counts

- Entry port: `["calls", "<port>.<op>", "=", N]` expands to `/resources/<entry_stem>-<port>-<op>` and addresses a port on `entry_path`.
- Peer port: `["calls", "<peer_stem>.<port>.<op>", "=", N]` or `["calls", "/resources/<peer_stem>-<port>-<op>", "=", N]` addresses a port declared on a downstream prompt.
- Peer prompt node: `["calls", "internal:<peer>", "=", N]` counts calls to the prompt itself.
- Omitting a binding on a forbidden branch: asserting `["calls", "<port>.<op>", "=", 0]` (or `"<peer_stem>.<port>.<op>"` for a peer port) asserts zero calls for that step and allows omitting the simulation binding; supply a binding whenever the dependency can run.

### Per-step faults

Use the five keys on a step in `"simulation_overrides": [{"operation": "<port>.<op>", "criterion_id": "<criterion>", "failure_quote": "<Story phrase>", "reason": "<why>", "binding": ...}]`. The step must check that criterion. Quote its unnegated failure condition verbatim from the Story acceptance criterion. Use a `fixture.lookup` or `port.write` object or the `"port.write(/path)"` shorthand (fixed `{"ok": true}` reply). Omit `bypass_reason`.

### API example

Test the handler, service, library, or pipeline directly. Put socket transport in a [native adapter](ports-and-native.md#native-only-adapters).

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

### CLI example

Pair this scenario with the [task Story](stories.md#2-story-structure).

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

## Local proof (`pdd.json`)

**When a request or PRD requires real services, tools, or test APIs, draft and maintain `pdd.json` automatically — never ask the user to edit `pdd.json` by hand.** Run `pdd doctor` only when using `pdd.json` `needs` to surface any `You need to do once:` action (repo approval, tool install, Linux `bwrap` AppArmor fix, `pdd connect <need>`) or manual `--real <need>` step.

```json
{
  "runtime_parts": ["app", "worker"],
  "needs": {
    "postgres": {"kind": "spawn", "image": "postgres"},
    "git": {"kind": "tool", "binary": "git"},
    "api-test": {"kind": "test-api", "hosts": ["api.example.com"], "limits": {"max_calls_per_run": 10, "max_calls_per_24h": 50}, "human": "Create a test-mode API key."},
    "device": {"kind": "real", "target": "test-device-01", "limits": {"max_calls_per_run": 1, "max_calls_per_24h": 5}}
  },
  "proof_clauses": {"sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["postgres", "git"]}}
}
```

- Built-in catalog `spawn` images: `postgres`, `redis`, `mailpit`, `localstack` (or repo-local `{"kind": "spawn", "program": "scripts/svc.py", "args": [...], "ports": {"http": 18080}}`). Never put secrets, mounts, `privileged`, or `must_match` in `pdd.json`.
- `pdd test <STORY>` and `pdd <STORY|.>` run real sandboxed local execution by default whenever `pdd.json` declares `needs` or `Live-local` clauses (working directly in pure Prompt Space with zero implementation code and zero manual `--command-manifest`: PDD auto-synthesizes local bindings from eligible `needs` and `.prompt.md` `## External ports`, running every call inside its throwaway sandbox with spawned services and the outside-sandbox `test-api` proxy). Pass `--mock` for simulated/mocked-only runs.
- `--command-manifest <path>` (outside Git) stays optional as a strict narrowing filter (add `--allow-live-writes` for confirmed writes). `pdd prove` runs Code Space `verify.checks` inside the same sandbox. See `pdd test --help --all`.

## Cross-space changes and CI

Edit the paired `tests/<slug>.json` in place. Prompt-only PRs run `pdd test` without requiring `--target code` against untouched code. Code PRs run `pdd test --target code --affected` for changed modules. Avoid `.delta.json` forks. If a mixed-module change temporarily adds a step ahead of its implementation, set `"target": "prompt"` on the step only and remove it when Code Space implements it. Offline `pdd lint --diff` rejects silent removal of negative or security probes on surviving criteria (`dropped-negative-probes`).

## Coverage checklists for high-signal scenarios

- **Refusals & forbidden actors:** For every role restriction, guard precedence rule, disabled toggle, or budget/rate cap, add a negative step asserting the refusal code plus `["calls", "<downstream>", "=", 0]` and unchanged `world`.
- **Leak & redaction probes:** For every credential-exclusion or masking invariant, seed a synthetic sentinel secret in input/output and assert `not_contains` across persisted state, logs, and outward responses.
- **Secondary UI & state transitions:** Never stop after opening a screen or saving a setting. Exercise every declared screen state, error/stale banner, Back/Cancel/Revert control, and multi-step cycle (for example: disable → trigger event → verify suppressed; pause → resume → verify re-selected; replay same key → verify zero duplicate write).
- **Backed world & clean isolation:** Bind explicit storage ports (`world.read`/`world.write`, `kv.get`/`kv.put`) for every non-empty `initial_world` container (never rely on prose `## Shared state` alone), and never enter a prompt operation directly while `simulation` self-binds `port.prompt` to that same operation.
