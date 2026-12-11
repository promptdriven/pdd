# Stories and scenario JSON

A **Story** states one cohesive standalone user loop (`<= 35` lines, `1–6` criteria) so a person can read and approve it in about a minute.

## 1. When to write, edit, or skip a Story

- **`0` Stories + `"No Story: <reason>"` PR line:** Internal refactors, `kind: native-only` plumbing, or changes already covered by an existing Story.
- **Edit the existing Story:** When extending an existing user-facing slice, update its Story and scenario rather than minting a duplicate.
- **`1` Story per cohesive standalone user loop:** Keep related steps of one loop together (`1–3` Stories for small apps; `<= 35` lines, `1–6` criteria each).
- **Technical invariants belong in `.prompt.md`:** Keep schema edge cases, normalization, buffer limits, and security invariants in `.prompt.md` (verified natively), never in `user_stories/*.md`.

## 2. Story structure

1. `# Title`: the user loop in plain words.
2. One role line: `As a <specific role>, I want <action>, so that <reason>.`
3. `## Acceptance criteria`: `1` to `6` numbered items starting at `1.` (the only numbered list in the file), one item per line, straight quotes (`"`). AC1 names the real user-facing surface.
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

- **Authoring rules:** Name a specific role and concrete values (`"Sam"`, `"08:30"`, `"$9.00"`), never `"a user"` or vague fillers (`"correctly"`, `"gracefully"`). Keep implementation code out of Stories, put large fixtures in `tests/`, and ground negative criteria with `calls = 0`, unchanged `world`, or `simulation_overrides`.

## 3. Compact scenario JSON (`tests/<slug>.json`)

Place `<slug>.json` in `tests/` or `test/` (or `tests/runtime/` when native tests live in `tests/`). Omit `schema_version`, `story_path`, and `criteria` — PDD infers `user_stories/<slug>.md` and binds numbered criteria automatically.

- **Let fast offline `pdd lint` catch schema issues:** Run `pdd lint` right after editing to verify pointers, operators, simulation mocks, and criterion coverage with zero network or AI calls.
- **Setup steps & coverage:** Omit `"checks"` on intermediate setup/steering steps. Every Story criterion still needs `>= 1` exact check across the file (`result`, `error`, `world`, `calls`, `html_exists`, `html_text`, `html_attr`; exact operators `=`, `!=`, `<`, `<=`, `>`, `>=`, `not_contains`, `one_of`, `count`, `all_in`, `integer_relation`; supplemental `contains`/`exists` must pair with an exact check).
- **Chaining & shared state:** Chain prior step results in `"input"` via `{"$step": "step-id#/state"}` (never in `"checks"` — write expected values literally). Reuse shared worlds with `"initial_world": {"$seed": "contracts/seed-world.json", "set": {...}}`.
- **Size discipline:** Keep scenarios lean (`5–8` steps typical, cap `15`, `<= 16 KiB` world/seeds, omit `"model"`). Split large suites into `tests/<Story>.<focus>.json`.

### Template 1: UI screen test

**Record clicks instead of hand-typing 600 lines:** drive the live screen with `pdd mcp` (`try_open` → `try_run` → `try_save_case`), then trim to the Story's checks. Open with `render` (`{"state": {}}`), send actions via `handle_event` (`button`, `key`, `submit`, `link`, `tick`), check `html_*` (with explicit tags like `span#score`) on initial render or major view changes, and check `/state/...` for in-screen updates.

```json
{
  "entry_path": "prompts/counter.prompt.md",
  "steps": [
    {
      "id": "open",
      "op": "render",
      "input": {"state": {}},
      "checks": {
        "1": [["html_exists", "button#start"], ["html_text", "span#score", "=", "0"]]
      }
    },
    {
      "id": "start",
      "op": "handle_event",
      "input": {"state": {"$step": "open#/state"}, "event": {"kind": "button", "target": "start", "value": "start"}}
    },
    {
      "id": "move-up",
      "op": "handle_event",
      "input": {"state": {"$step": "start#/state"}, "event": {"kind": "key", "target": "board", "value": "ArrowUp"}},
      "checks": {
        "2": [["result", "/state/running", "=", true], ["result", "/state/score", "=", 1]]
      }
    }
  ]
}
```

### Template 2: CLI / logic test

Use 1-line compact simulation mocks (`"kv.get(key=/key)"`, `"kv.put(key=/key, value=/value)"`, `"world.read(/path)"`, `"world.write(/path, value=/value)"`), omit `"checks"` on setup steps, and rely on fast offline `pdd lint` to catch any schema or pointer error.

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
    "world_store.get": "kv.get(key=/key)",
    "world_store.put": "kv.put(key=/key, value=/value)"
  },
  "steps": [
    {
      "id": "seed-extra",
      "op": "main",
      "input": {"argv": ["add", "Pay rent"]}
    },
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
        "3": [["result", "/stderr", "=", "todo: no task #9\n"], ["result", "/exit_code", "=", 1], ["calls", "world_store.put", "=", 0]]
      }
    }
  ]
}
```

## 4. Simulation port bindings and `--live-local`

- **1-line shorthands:** `"kv.get(key=/key)"` (or `"kv.get(/path, key=/key)"`), `"kv.put(key=/key, value=/value)"`, `"world.read(/path)"`, `"world.write(/path, value=/value)"`.
- **Other built-in actions** *(omitted `null` pointers auto-fill; `pdd lint` validates every key and pointer offline)*: `collection.get|get-or-null|merge`, `sql.execute`, `blob.read|write|stat`, `compute` (`compute.hash_utf8`, `compute.hash_json` — keep keyed crypto/HMAC native), `fixture.lookup` (varying replies by `call_index`), `port.write`.
- **Peers & per-step faults:** Assert peer calls with `["calls", "internal:<peer>", "=", 1]`; inject single-step faults via step-level `"simulation_overrides"`.
- **Owner-local commands (`--live-local`):** Run against allow-listed local commands with `pdd test <STORY> --live-local --command-manifest <path>` (manifest outside Git; add `--allow-live-writes` for confirmed writes; see `pdd test --help --all`).
- **Dates, money & gate:** Use integer minor units ([prompting.md §4](prompting.md#4-behavioral-preservation-and-numerical-meaning)) and ISO-8601 strings with injected clocks. Follow the Prompt-Space gate (`pdd lint`, `pdd test --jit`, `pdd test --read --details`) in [SKILL.md](../SKILL.md) Step 3.
