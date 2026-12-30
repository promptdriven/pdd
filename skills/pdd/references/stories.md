# Stories, scenarios, and port bindings

A Story states one standalone user loop (~15–35 lines, 1–6 criteria). Its paired scenario JSON proves every criterion against the prompt.

## 1. Story format (`user_stories/<slug>.md`)

Start with `# Title` and `As a <role>, I want <action>, so that <reason>.` Under `## Acceptance criteria`, number one outcome per line from `1.` starting with a **bold kebab-case name**. Item 1 exercises the real user surface. Optional `## What must not change` or `## Rules to check` take bullets.

```markdown
1. **return-loan** `loan return 4` prints "Returned #4: Dune", exits 0, and marks loan #4 returned.
2. **missing-loan** `loan return 9` prints "loan: no loan #9" to stderr, exits 1, and writes nothing.
```

Keep one Story per loop and keep criterion names stable when renumbering. Skip duplicate Stories for internal refactors or `kind: native-only` adapters (`No Story: <reason>`).

## 2. Scenario JSON (`tests/<slug>.json`)

Pair `tests/<slug>.json` with `user_stories/<slug>.md` by stem (or `tests/runtime/<slug>.json` when native tests occupy `tests/`). Keys: `entry_path`, optional `initial_world` and `simulation`, and `steps` (`id`, `op`, `input`, optional `entry_path`, `checks`, `simulation_overrides`).

```json
{"id": "ret", "op": "main", "input": {"argv": ["return", "4"]},
 "checks": {"return-loan": [["result", "/stdout", "=", "Returned #4: Dune\n"], ["result", "/exit_code", "=", 0], ["world", "/kv/loans/1/returned", "=", true]]}}
```

Full scenarios: [screen app](../examples/interactive-app/tests/add-parking-time.json), [terminal tool](../examples/cli-service/tests/return-book.json).

## Checks and transitions

- **Group `checks` by literal criterion name** matching the Story's bold kebab-case names; omit `checks` on setup steps. Every criterion needs at least one exact check.
- **Kinds:** `result`, `error`, `world`, `calls`, `html_exists`, `html_text`, `html_attr`, `html_count`.
- **Exact operators:** `=`, `!=`, `<`, `<=`, `>`, `>=`, `not_contains`, `one_of`, `count`, `all_in`, `integer_relation` (pair `contains`/`exists` with an exact check).
- **Focused pointers:** Assert specific fields (`/exit_code`, `/state/minutes`, `/stdout#json:/field`, `/body#json:/code`), not full HTML or raw serialized JSON.
- **Chaining & closure narrowing:** Pass prior outputs via `{"$step": "step-id#/field"}`. Override `"entry_path"` on a step to chain across prompts or parts. If a Story or Journey triggers a large-closure warning, narrow its prompt closure with one top-level ```` ```pdd-boundary ```` fenced block (surrounded by blank lines, one repo-relative `.prompt.md` path per line) inside `user_stories/<slug>.md`.
- **Prove every promised rule:** Every user-visible behavior, refusal, edge condition, and safety or privacy guarantee in the request or prompt needs at least one Story criterion with exact test checks — never leave security, redaction, refusal, or state-isolation rules prose-only.
- **Negative & security checks:** For refusals, guards, role limits, or redaction, assert the error code/message, unchanged `world` (or `not_contains` for masked secrets), and forbidden calls via `["calls", "<port>.<op>", "=", 0]` (`"<peer_stem>.<port>.<op>"` for downstream peers; `"internal:<peer>"` for peer prompts). `calls = 0` allows omitting a binding only on branches forbidding that port; bind every port that can run.
- **Keep scenarios focused:** Start near the behavior under test (seeded state or direct inputs) instead of repeating long setup walks; fewer targeted steps prove the same rule faster and more reliably.
- **Splitting:** One scenario per Story by default; split into `<slug>.<variant>.json` siblings only when a flow grows hard to read or needs distinct starting worlds.

## 3. Worlds, simulation bindings, and faults

Seed `initial_world` directly or via `{"$seed": "contracts/seed-world.json", "set": {...}}` (`<= 16 KiB`; ISO-8601 clocks).

| Family | Binding / shorthand | Notes |
|---|---|---|
| KV / world | `"kv.get(/kv, key=/key)"`, `"kv.put(/kv, key=/key, value=/value)"`, `"world.read(/p)"`, `"world.write(/p, value=/v)"` | State containers |
| Collection | `collection.get` / `collection.get-or-null` / `collection.merge` | `world_pointer`, `key_argument_pointer`, `item_key_pointer` |
| SQL | `"sql.rows(/db)"`, `"sql.exec(/db)"` | In-memory SQLite (`statement=/sql`, `params=/params`) |
| Clock / files | `"clock.now"`, `"blob.read(/files)"` / `"blob.write(/files)"` / `"blob.stat(/files)"` | Time or UTF-8 files |
| Write / fake | `"port.write(/events)"`, `fixture.lookup` | Stateless `cases: [{args, result}]`, or indexed (`world_pointer` from `0` + 1-based `call_index`) |
| Peer prompt | `"fake.prompt(prompts/svc.prompt.md#op)"`, `"port.prompt(target#op)"`, `"http.prompt(target#op)"` | Target under `## Dependencies` |

- **Prefix consistency:** Keys sharing `<resource>.*` must use compatible kinds (e.g., pair `port.write` with indexed `fixture.lookup` using `world_pointer`, or use separate prefixes).
- **Per-step faults:** `"simulation_overrides": [{"operation": "<port>.<op>", "criterion_id": "<criterion>", "failure_quote": "<exact Story phrase>", "reason": "<why>", "binding": ...}]` on a step checking that criterion.
- **Live-local:** Only when real services/tools/APIs are needed, configure `pdd.json` (`needs`: `spawn`, `tool`, `test-api`, `real`) and run `pdd test <STORY> --live-local`. Report each part `Simulated`, `Live-local`, or `Not proved`.
