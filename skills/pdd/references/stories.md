# Stories and scenario JSON

Read when writing or editing any Story (`user_stories/<slug>.md`) or paired scenario (`tests/<slug>.json`). A Story gives a person one standalone loop to approve in about a minute (within 35 lines, 1–6 criteria). Each criterion names an observable outcome proved by exact checks.

## 1. Prove what the prompt declares

Every rule a person or caller can observe gets a Story criterion and an exact check in Prompt Space — including refusals, limits, access control, privacy/masking rules, and forbidden effects. Only internal mechanics invisible through any operation (memory layout, index choice, driver internals) stay strictly for native tests.

Before reporting Prompt Space done, confirm closure:

- **Declared operations:** every operation in the prompt's interface table is called by at least one step.
- **Declared errors and forbidden writes:** every code in `Errors` is asserted as an expected value, and the write or call it forbids is checked with `["calls", "<port>.<op>", "=", 0]` or unchanged `world`.
- **Limits on both sides:** every numeric, rate, capacity, or window limit is checked at the last allowed value and first refused value.
- **Access, privacy, and masking:** every role guard, disabled toggle, or secret-hiding rule has a violation attempt; for leak or redaction rules, seed a synthetic sentinel value and assert `not_contains` across responses, saved state, and logs.
- **Secondary paths and round-trips:** cover error banners/replies, Back/Cancel/Revert, retries, idempotent replays, and pause→resume rather than stopping after opening a screen or saving a setting.
- **Native-only rules and varying outputs:** test the deterministic decision twin in Prompt Space (zero calls, unchanged world, absent sentinel) while placing the physical mechanism in `verify.checks` ([Native-only adapters](ports-and-native.md#native-only-adapters)). For varying outputs (randomness, clocks, scores, IDs), supply deterministic input (`seed`, `clock`, `fixture.lookup`) or assert an exact bound (`<=`, `one_of`, `count`).

Keep related steps in one Story per loop (1–3 Stories for a focused app; extend existing Stories when extending their loop). Skip duplicate Stories for internal refactors, `kind: native-only` plumbing, or covered behavior (`No Story: <reason>`). Report unproved rules under `Not proved:`.

## 2. Story structure

Use `# Title` and `As a <specific role>, I want <action>, so that <reason>.` Name the real actor (user, operator, or SDK developer — not an internal component). Under `## Acceptance criteria`, number one item per line from `1.` with a short **bold kebab-case name**. Item 1 exercises the real public surface. Use straight quotes and concrete values; keep code out of Stories. Optional `## What must not change` takes unnumbered bullets for observable forbidden outcomes.

```markdown
# Reserve an inventory item

As an order clerk, I want to reserve available stock and reject overbooking,
so that confirmed orders stay within stock on hand.

## Acceptance criteria

1. **reserve-ok** Reserving 1 unit of "sku-7" when 1 is on hand returns "reserved", sets stock to 0, and records "2026-01-01T00:00:00Z".
2. **overbook-refused** Requesting another unit of "sku-7" returns error "out_of_stock" and writes nothing to stock.
```

Keep criterion names stable when moving or clarifying the same promise; rename them and their checks only when the outcome changes.

## 3. Compact scenario JSON (`tests/<slug>.json`)

PDD pairs `tests/<slug>.json` with `user_stories/<slug>.md` by stem (also `test/`, `tests/runtime/`). Set top-level `entry_path` and `steps` (`id`, `op`, `input`, `checks`). Omit `model`, `schema_version`, `story_path`, `criteria`, `criteria_scope`, and `check_exemptions`.

```json
{
  "entry_path": "prompts/inventory.prompt.md",
  "initial_world": {
    "$seed": "contracts/seed-world.json",
    "set": {"/clock": {"now": "2026-01-01T00:00:00Z"}, "/kv/stock/sku-7": 1}
  },
  "simulation": {
    "stock.get": "kv.get(/kv/stock, key=/key)",
    "stock.put": "kv.put(/kv/stock, key=/key, value=/value)",
    "clock.now": "clock.now"
  },
  "steps": [
    {
      "id": "reserve", "op": "reserve", "input": {"sku": "sku-7", "qty": 1},
      "checks": {
        "reserve-ok": [
          ["result", "/status", "=", "reserved"],
          ["result", "/reserved_at", "=", "2026-01-01T00:00:00Z"],
          ["world", "/kv/stock/sku-7", "=", 0]
        ]
      }
    },
    {
      "id": "overbook", "op": "reserve", "input": {"sku": "sku-7", "qty": 1},
      "checks": {
        "overbook-refused": [
          ["error", "/code", "=", "out_of_stock"],
          ["calls", "stock.put", "=", 0]
        ]
      }
    }
  ]
}
```

Keys under `initial_world.set` are RFC 6901 JSON Pointers starting with `/`, and `clock` is always `{"now": "<ISO-8601 UTC>"}`.

### Checks and transitions

- Group `checks` under literal criterion names; omit `checks` on pure setup steps. Every criterion needs at least one exact check ([expected values](prompting.md#5-expected-values-approvals-and-merges)).
- Targets: `result`, `error`, `world`, `calls`; for screens also `html_exists`, `html_text`, `html_attr`, `html_count`.
- Exact operators: `=`, `!=`, `<`, `<=`, `>`, `>=`, `not_contains`, `one_of`, `count`, `all_in`, `integer_relation` (`calls`: `=`, `!=`, `one_of`, `count`; `error`: `=`, `!=`, `one_of`, e.g. `["error", "/code", "=", "not_found"]`). Pair `contains` or `exists` with an exact check.
- Point at focused fields (`/exit_code`, `/state/total`, `/body#json:/code`, `/stdout#json:/id`), not whole documents or raw JSON strings. On formatted text, pair `contains` with an exact field check unless wording is pinned verbatim.
- Check forbidden calls with unchanged `world` or `["calls", "<port>.<op>", "=", 0]` (or `"<peer_stem>.<port>.<op>"`; [call counts](story-harnesses.md#call-counts)). That zero-call check lets `pdd lint` skip binding a forbidden port; bind any port that can execute. Use [per-step faults](story-harnesses.md#per-step-faults) for port failures.
- Chain earlier outputs via `{"$step": "step-id#/field"}` with literal check expectations.
- For screens (`render`, `handle_event`), select rendered HTML `Tag#id` elements declared in `## Controls` or `## Screen state` (`span#count`, `p#status`, `button#send`), not SVG tags (`text`, `rect`) from `.ui.svg` drawings ([UI and screens](ui-and-screens.md)).

### Start at the state under test

Seed the state under test in `initial_world` (`$seed` plus `/` pointers in `set`) or step 1 `input` (`render` `state` for screens) instead of chaining steering steps. Chain `$step` transitions only when the sequence itself is under test (save then reload, retry, pause then resume, renewal). Aim for 3–8 steps; split distinct starting states or long flows into `<slug>.<variant>.json` siblings (coverage counts across siblings, keeping negative probes). For extra bindings, multi-entry journeys, faults, or local proof (`pdd.json`), read [Story harnesses](story-harnesses.md).
