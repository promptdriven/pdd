# Stories and scenario JSON

A Story gives a person one standalone user loop to approve in about a minute. Keep it within 35 lines and 1–6 criteria. Each criterion names an observable outcome and its paired scenario checks that outcome.

## 1. When to write, edit, or skip a Story

- Keep related steps together, one Story per loop (1–3 Stories for a focused app). Extend an existing Story and scenario when extending its loop.
- For internal refactoring, `kind: native-only` plumbing, or covered behavior, add no duplicate Story and record `No Story: <reason>` in the PR.
- Put technical invariants (schema edges, normalization, buffer limits, security rules) in the owning prompt and verify them natively; capture visible behavior in the Story.
- Sweep responsive layouts externally with `pdd test --screen` or a headless browser; keep viewport switchers and test controls out of Stories, contracts, and production UI. [Screen checks](ui-and-screens.md#6-run-and-test-the-screen)

## 2. Story structure

Use `# Title` and one role line `As a <specific role>, I want <action>, so that <reason>.` Under `## Acceptance criteria`, number one item per line from `1.` starting with a short **bold kebab-case name**. Item 1 exercises the real user-facing surface. Use straight quotes and concrete names, inputs, outcomes, and values; keep code out of Stories. Optional `## What must not change` and `## Rules to check` take bullets on user-visible forbidden outcomes. Keep numbering exclusive to criteria.

```markdown
# Finish a task

As a person who keeps a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. **done-task** `todo done 4` prints "Done #4: Call mom", exits with code 0 and saves task #4 as done.
2. **other-task** Task #1 stays not done.
3. **missing-task** `todo done 9` prints "todo: no task #9" to stderr, exits with code 1 and saves nothing.
```

Keep a criterion name when moving, renumbering, or clarifying the same promise; rename it and its checks only if the outcome changes. `pdd migrate` names unnamed criteria and updates paired tests.

## 3. Compact scenario JSON (`tests/<slug>.json`)

PDD pairs `tests/<slug>.json` with `user_stories/<slug>.md` by name (or `test/` / `tests/runtime/`). Put the prompt in `entry_path` and list steps with `id`, `op`, and `input`. Omit `model`, `schema_version`, `story_path`, `criteria`, `criteria_scope`, and `check_exemptions`.

```json
{
  "entry_path": "prompts/counter.prompt.md",
  "steps": [
    {
      "id": "open", "op": "render", "input": {"state": {}},
      "checks": {"render-controls": [["html_exists", "button#start"], ["html_text", "span#score", "=", "0"], ["html_count", "button", "=", 2]]}
    },
    {
      "id": "start", "op": "handle_event",
      "input": {"state": {"$step": "open#/state"}, "event": {"kind": "button", "target": "start", "value": "start"}}
    },
    {
      "id": "score", "op": "handle_event",
      "input": {"state": {"$step": "start#/state"}, "event": {"kind": "key", "target": "board", "value": "ArrowUp"}},
      "checks": {"score-move": [["result", "/state/running", "=", true], ["result", "/state/score", "=", 1]]}
    }
  ]
}
```

### Checks and transitions

- Group `checks` by literal Story criterion names; omit `checks` on pure setup/steering steps. Derive expected values while drafting per [approval rules](prompting.md#5-expected-values-approvals-and-merges). Give every criterion at least one exact check across its scenarios.
- Use `result`, `error`, `world`, `calls`, `html_exists`, `html_text`, `html_attr`, or `html_count`. Exact operators: `=`, `!=`, `<`, `<=`, `>`, `>=`, `not_contains`, `one_of`, `count`, `all_in`, `integer_relation` (`calls`: `=`, `!=`, `one_of`, `count`; `error`: `=`, `!=`, `one_of`, e.g., `["error", "/code", "=", "not_found"]`). Pair `contains`/`exists` with an exact check.
- Prefer focused fields (`/exit_code`, `/state/score`, `/body#json:/field`). For JSON CLI `/stdout`, assert parsed JSON fields (e.g., `/stdout#json:/field`) rather than fragile raw JSON key-order strings unless the Story explicitly requires fixed key order. On formatted text, pair a substring with an exact field/status check; avoid full HTML or raw serialized JSON strings.
- For Client JIT (`pdd test --jit` or `pdd jit compile`), compilation-vector steps need literal JSON object `input` (no `$` refs) and whole-outcome `=` checks (`["result", "", "=", {...}]`, `["world", "", "=", {...}]`, `["error", "", "=", {...}]`, or `["error", "/code", "=", "..."]`).
- Check forbidden calls with unchanged `world` or `["calls", "<port>.<op>", "=", 0]` ([call counts](story-harnesses.md#call-counts) for peer ports). Lets `pdd lint` skip that binding only when the Story forbids the call; bind any port that can run. Check failure effects (audit/retries) and use [per-step faults](story-harnesses.md#per-step-faults) for port failures.
- Chain real transitions in `input` with `{"$step": "step-id#/field"}` (retries, save/reload, pause/resume). Write literal check expectations; assert changed outcomes and protected invariants without repeating unchanged fields every step.

### Screen scenarios

Open with `render` (`{"state": {}}`) and send `button`, `key`, `submit`, `link`, or `tick` via `handle_event` (`submit` puts fields in `event.value` by name or ID). Record via `pdd mcp` (`try_open` → `try_run` → `try_save_case`) or write JSON directly (workers draft from the locked contract).

Assert rendered `html_*` on initial `render` and genuine view, screen, modal, or status switches (e.g., error, win, or game-over overlay), and assert repeated in-screen ticks or updates via `/state/...` so the runtime skips full HTML re-renders on those steps. Target elements with simple tag-prefixed selectors (`span#score`, `div.cell`; no combinators or bare IDs). Check boolean attrs via `html_attr` `=` `""` or `html_exists` `[attr=""]` paired with an exact check. [UI and screens](ui-and-screens.md)

### Keep scenarios focused

Aim for 5–8 readable steps (advisory cap 15, `scenario-oversized`). Keep compact single-Story flows (`<12` steps) in one scenario file instead of unnecessarily splitting into 3+ files; split genuinely long flows into `<slug>.<variant>.json` siblings with independent starting worlds. Check coverage across siblings (one variant is partial evidence) and keep negative/security probes.

Run offline `pdd lint` after integrating prompt, Story, and scenario and before [Prompt Space proof](../SKILL.md#3-prove-and-review-in-prompt-space) (checks pointers, operators, mocks, coverage; zero AI/network). See [Story harnesses](story-harnesses.md) for ports/fixtures/local proof (default; `--mock` simulated-only)/cross-space runs and [Ports and native code](ports-and-native.md) for CLI/native adapters.

### Full Story & test coverage

Before reporting done, every requirement rule, UI control/state, error path, and security guard needs an exact check from its part's real entry, with expected values derived from the PRD/contract (never copied from prompt prose):
- **Negative & security probes:** every guard, role limit, disabled toggle, or secret-masking rule needs a refusal/suppression/synthetic-secret check (`calls = 0`, unchanged `world`).
- **Real logic, round-trips & boundaries:** no canned stubs/pre-computed booleans bypassing prompt logic; assert computed outputs, world deltas, refusal precedence, secondary UI states, replays, Cancel/Revert, and pause→resume (split `<slug>.<variant>.json` instead of dropping checks). Report gaps under `Not proved:`. [Checklists](story-harnesses.md#coverage-checklists-for-high-signal-scenarios)

### Real dependencies

Draft `pdd.json` (`runtime_parts`, `needs`, `proof_clauses`; [harnesses](story-harnesses.md#local-proof-pddjson)) from the PRD—never ask users to edit it. Run `pdd doctor` and surface `You need to do once:` steps (approval, install, AppArmor, `pdd connect`) or manual `--real` steps. `pdd test <STORY>` runs Prompt/Code Space in a sandbox by default (`--mock` for simulated-only; `3` = `Not proved`). Report each part `Simulated`, `Live-local`, or `Not proved`; one part never covers another.
