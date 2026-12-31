# Story harnesses

Read when a scenario binds external ports, loads seed worlds, injects per-step faults, chains multiple prompts, or runs real local dependencies via `pdd.json`. Start with [Stories](stories.md) for coverage rules, scenario format, and check operators.

## Worlds and fixtures

Seed `initial_world` with the state a scenario needs, or pass a valid reachable starting `input` on step 1 ([Start at the state under test](stories.md#start-at-the-state-under-test)).

Share fixture worlds with `$seed` and override fields using RFC 6901 JSON Pointers starting with `/` (never bare keys). Always represent `clock` as `{"now": "<ISO-8601 UTC>"}`:

```json
{
  "initial_world": {
    "$seed": "contracts/seed-world.json",
    "set": {
      "/clock": {"now": "2026-01-01T09:00:00Z"},
      "/events": []
    }
  }
}
```

Keep each world and seed within `16 KiB` (store larger fixtures in `tests/`). Use injected clocks and ISO-8601 UTC timestamps, represent money in [integer minor units](prompting.md#4-behavioral-preservation-and-numerical-meaning), and bind explicit storage ports (`kv.*`, `world.*`, `collection.*`, `sql.*`) for every non-empty `initial_world` container.

## Simulation port bindings

Bind each reachable external operation under top-level `simulation`; run offline `pdd lint` to check keys and pointers.

| Family | Action / shorthand | Key fields |
|---|---|---|
| Key-value / world | `"kv.get(/kv, key=/key)"`, `"kv.put(/kv, key=/key, value=/value)"`, `"world.read(/p)"`, `"world.write(/p, value=/v)"` | 1-line shorthands (omit `/kv` only at root `/`; full `key-value.get\|put`, `world.read\|write` supported) |
| Record collection | `collection.get` / `collection.get-or-null` / `collection.merge` | `world_pointer`, `key_argument_pointer`, `item_key_pointer` (+ `value_argument_pointer` on `merge`) |
| SQL / tables | `"sql.rows(/db)"`, `"sql.exec(/db)"` *(for `sql.execute`)* | `world_pointer`, `statement=/sql`, `params=/params`, `result_mode: "rows"\|"empty"` *(in-memory SQLite — prefer domain ports unless SQL is portable; also `"native"`, `"json-rows"`, `"json-row"`, `"json-value"`, `"boolean"`)* |
| Clock | `"clock.now"` *(or `"clock.now(result=/now)"`)* | Deterministic ISO-8601 timestamp from `initial_world.clock` |
| Blob / UTF-8 files | `"blob.read(/files)"` / `"blob.write(/files)"` / `"blob.stat(/files)"` | `world_pointer`, `path_argument_pointer` (+ `content_argument_pointer` on `write`; pass binary bytes as JSON integer arrays) |
| Varying service | `fixture.lookup` | Stateless: `cases: [{args, result}]` · Indexed: `world_pointer` *(0-based counter)* + `cases: [{args, call_index, result}]` *(`call_index` starts at `1`)* |
| Write / error fake | `"port.write(/events)"` | `world_pointer`, `result_template` *(records args, returns fixed reply)* |
| Peer / adapter prompt | `"fake.prompt(prompts/svc.prompt.md#op)"`, `"http.prompt(target#op)"`, `"port.prompt(target#op)"` | Optional `, max_calls=10` (target under `## Dependencies`; object form supports `request_mapping`/`response_mapping`) |
| Deterministic hash | `compute` (`compute.hash_utf8`, `compute.hash_json`) | Auto-bound *(keep keyed crypto/HMAC native)* |

### Binding rules (`invalid-simulation-binding`)

- **One compatible resource kind per `<resource>.*` prefix:** keys sharing the prefix before `.` must agree:
  - `world.read` / `world.write` / `kv.*` → `key-value`; `clock.now` / `port.write` / `port.prompt` → `port`; `blob.*` → `blob`; `sql.execute` → `sql`; `http.prompt` → `http`; `service.prompt` → `command|http|model|port`
  - `fixture.lookup` with `world_pointer` → `command|port`; without `world_pointer` → `blob|command|http|model`
  - To combine exact-argument reads (`fixture.lookup`) with `port.write` or `clock.now` under one prefix, use indexed `fixture.lookup` (`world_pointer` + `call_index`) or separate prefixes. Avoid self-binding `port.prompt` to the directly entered operation.
- **Exact `fixture.lookup` shapes:**
  - Stateless (no `world_pointer`): `{"args": {...}, "result": ...}` with unique `args` (`call_index` forbidden).
  - Indexed (`world_pointer` pointing to a `0`-based counter in `initial_world`): `{"args": {...}, "call_index": 1, "result": ...}` with unique 1-based `call_index` (`1..1024`).

### Multi-prompt steps (`entry_path`) and closure narrowing (`pdd-boundary`)

- **Per-step `entry_path`:** override top-level `"entry_path"` on a step to chain prompts or parts:
  ```json
  {"id": "notify", "entry_path": "prompts/notify.prompt.md", "op": "send", "input": {"order_id": {"$step": "create#/id"}}}
  ```
- **Story `pdd-boundary` block:** narrow a wide runtime closure (or bound Interpreter calls per step) with one top-level `pdd-boundary` fenced block (blank lines around it, one repo-relative `.prompt.md` path per line, no `.` or `..`) inside `user_stories/<slug>.md`:
  ````markdown
  ```pdd-boundary
  prompts/orders.prompt.md
  prompts/pricing.prompt.md
  ```
  ````

### Call counts

- Entry port: `["calls", "<port>.<op>", "=", N]`.
- Peer port: `["calls", "<peer_stem>.<port>.<op>", "=", N]` (or `"/resources/<peer_stem>-<port>-<op>"`).
- Peer prompt node: `["calls", "internal:<peer>", "=", N]`.
- Forbidden branch: asserting `["calls", "<port>.<op>", "=", 0]` (or `"<peer_stem>.<port>.<op>"`) proves zero calls and allows omitting the binding; bind any port that can run.

### Per-step faults

Override a port on one step with the five keys under `"simulation_overrides"`: `operation`, `criterion_id`, `failure_quote` (quoted verbatim, unnegated from that criterion), `reason`, and `binding` (`fixture.lookup`, `port.write`, or `"port.write(/path)"`; omit `bypass_reason`). The step must check `criterion_id`:

```json
{
  "id": "charge-timeout",
  "op": "checkout",
  "input": {"order_id": "ord-1"},
  "simulation_overrides": [{
    "operation": "payments.charge",
    "criterion_id": "payment-timeout",
    "failure_quote": "the payment gateway times out",
    "reason": "force gateway timeout",
    "binding": {"action": "fixture.lookup", "cases": [{"args": {"order_id": "ord-1"}, "result": {"error": "timeout"}}]}
  }],
  "checks": {"payment-timeout": [["result", "/status", "=", "pending"], ["calls", "orders.save", "=", 0]]}
}
```

### API example

Test the handler, RPC service, library, or pipeline operation directly; keep transport in a [native adapter](ports-and-native.md#native-only-adapters).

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
      "id": "reserve-ok", "op": "handle_request",
      "input": {"method": "POST", "path": "/orders", "body": {"sku": "sku-1", "qty": 1}},
      "checks": {"reserve-stock": [["result", "/status", "=", 201], ["result", "/body#json:/status", "=", "reserved"], ["world", "/kv/stock/sku-1", "=", 0], ["calls", "audit.emit", "=", 1]]}
    },
    {
      "id": "reserve-empty", "op": "handle_request",
      "input": {"method": "POST", "path": "/orders", "body": {"sku": "sku-1", "qty": 1}},
      "checks": {"reject-overbook": [["result", "/status", "=", 409], ["result", "/body#json:/code", "=", "out_of_stock"], ["calls", "stock.put", "=", 0]]}
    }
  ]
}
```

### CLI example

Drive a CLI prompt through `main` with `argv`, checking stdout, stderr, exit code, and storage effects:

```json
{
  "entry_path": "prompts/invoices.prompt.md",
  "initial_world": {"kv": {"invoices": [{"id": 1, "client": "Acme", "paid": false}, {"id": 4, "client": "Northwind", "paid": false}]}},
  "simulation": {"store.get": "kv.get(/kv, key=/key)", "store.put": "kv.put(/kv, key=/key, value=/value)"},
  "steps": [
    {
      "id": "mark-paid-4", "op": "main", "input": {"argv": ["pay", "4"]},
      "checks": {
        "paid-invoice": [["result", "/stdout", "=", "Paid #4: Northwind\n"], ["result", "/exit_code", "=", 0], ["world", "/kv/invoices/1/paid", "=", true]],
        "other-untouched": [["world", "/kv/invoices/0/paid", "=", false]]
      }
    },
    {
      "id": "missing-9", "op": "main", "input": {"argv": ["pay", "9"]},
      "checks": {"missing-invoice": [["result", "/stderr", "=", "invoices: no invoice #9\n"], ["result", "/exit_code", "=", 1], ["calls", "store.put", "=", 0]]}
    }
  ]
}
```

## Local proof (`pdd.json`)

When real services, tools, or test APIs are required, maintain `pdd.json` automatically rather than asking the user to edit it. Run `pdd doctor` when using `needs` to surface one-time setup or `pdd connect <need>`.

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

- Built-in `spawn` images: `postgres`, `redis`, `mailpit`, `localstack` (or repo-local `{"kind": "spawn", "program": "scripts/svc.py", "args": [...], "ports": {"http": 18080}}`). Keep secrets, host mounts, `privileged`, and `must_match` out of `pdd.json`.
- When `pdd.json` declares `needs` or `Live-local` clauses, `pdd test` runs real sandboxed local execution by default in Prompt Space (pass `--mock` for simulated-only; see `pdd test --help --all`). Report each part `Simulated`, `Live-local`, or `Not proved`.
