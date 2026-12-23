# Stories and scenario JSON

A Story gives a person one standalone user loop to approve in about a minute. Keep it within 35 lines and 1–6 criteria. Each criterion names an observable outcome and its paired scenario checks that outcome.

## 1. When to write, edit, or skip a Story

- Keep related steps together, one Story per loop. A focused app typically needs 1–3 Stories. Extend the existing Story and scenario when extending its loop.
- For internal refactoring, `kind: native-only` plumbing, or behavior already covered, add no duplicate Story and record `No Story: <reason>` in the PR.
- Put technical invariants such as schema edges, normalization, buffer limits, and security rules in the owning prompt and verify them natively. Capture what the person can see in the Story.
- Sweep responsive layouts externally with `pdd test --screen` or a headless browser. Keep viewport switchers and contrast or overlay test controls out of Stories, contracts, and production UI. [Screen checks](ui-and-screens.md#6-run-and-test-the-screen)

## 2. Story structure

Use a plain `# Title` and one role line of the form `As a <specific role>, I want <action>, so that <reason>.` Under `## Acceptance criteria`, number one item per line from `1.` and start each item with a short **bold kebab-case name**. The first item exercises the real user-facing surface. Use straight quotes, concrete names, inputs, outcomes, and values. Keep implementation code out of the Story. Optional `## What must not change` and `## Rules to check` take bullets about user-visible forbidden outcomes. Keep numbering exclusive to the criteria.

```markdown
# Finish a task

As a person who keeps a to-do list in the terminal, I want to mark a task as done, so that I see what is left.

## Acceptance criteria

1. **done-task** `todo done 4` prints "Done #4: Call mom", exits with code 0 and saves task #4 as done.
2. **other-task** Task #1 stays not done.
3. **missing-task** `todo done 9` prints "todo: no task #9" to stderr, exits with code 1 and saves nothing.
```

Keep a criterion name when moving, renumbering, or clarifying the same promise. If the outcome changes, rename the criterion and its checks. `pdd migrate` names unnamed criteria and updates their paired tests.

## 3. Compact scenario JSON (`tests/<slug>.json`)

PDD pairs `tests/<slug>.json` with `user_stories/<slug>.md` by name. Use `test/` or `tests/runtime/` when appropriate. Put the prompt in `entry_path` and list steps with `id`, `op`, and `input`. Omit `model`, `schema_version`, `story_path`, `criteria`, `criteria_scope`, and `check_exemptions`.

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
      "checks": {"score-move": [["html_text", "span#score", "=", "1"], ["result", "/state/running", "=", true], ["result", "/state/score", "=", 1]]}
    }
  ]
}
```

### Checks and transitions

- On each step, group `checks` by the literal Story criterion names. Omit `checks` on pure setup or steering steps. Derive expected values while drafting, following the [approval rules](prompting.md#5-expected-values-approvals-and-merges). Give every criterion at least one exact check across its scenarios.
- Use `result`, `error`, `world`, `calls`, `html_exists`, `html_text`, `html_attr`, or `html_count`. Exact operators are `=`, `!=`, `<`, `<=`, `>`, `>=`, `not_contains`, `one_of`, `count`, `all_in`, and `integer_relation`. For `calls`, use `=`, `!=`, `one_of`, or `count`. For `error`, use `=`, `!=`, or `one_of`, as in `["error", "/code", "=", "not_found"]`. Pair supplemental `contains` or `exists` with an exact check.
- Prefer focused fields such as `/exit_code`, `/state/score`, and `/body#json:/field` for JSON-encoded HTTP bodies. On formatted outputs, pair a relevant substring with an exact field or status check. Avoid full HTML and serialized JSON strings with incidental formatting or dynamic suffixes.
- For Client JIT (`pdd test --jit` or `pdd jit compile`), steps that supply compilation vectors need a literal JSON object `input` without `$` references and must use only whole-outcome `=` checks (`["result", "", "=", {...}]`, `["world", "", "=", {...}]`, `["error", "", "=", {...}]`, or `["error", "/code", "=", "..."]`).
- Check rejected operations or branches that must never call an external dependency with unchanged `world` or a zero-call step check: `["calls", "<port>.<op>", "=", 0]` (target `calls`, fully qualified port operation, and `=` numeric `0`; see [call counts](story-harnesses.md#call-counts) for peer ports). That check asserts the dependency stays unused on that step and lets local lint omit its simulation binding; use it only when the Story forbids the call, and supply a binding whenever the dependency can run. Also check required failure effects such as audit writes or retry counts, and use [per-step faults](story-harnesses.md#per-step-faults) for failures requiring an external port.
- Chain real transitions in `input` with `{"$step": "step-id#/field"}` (for example retries, save/reload, and pause/resume). Write literal expectations in checks. Assert changed outcomes and protected invariants without repeating unchanged fields on every step.

### Screen scenarios

Open with `render` and `{"state": {}}`. Send events through `handle_event` with a `button`, `key`, `submit`, `link`, or `tick` kind. For submit, put the fields map in `event.value`, keyed by input name or by ID for unnamed inputs. Once the prompt exists, record a case with `pdd mcp` (`try_open` → `try_run` → `try_save_case`) and trim it, or write JSON directly. Workers can draft from a locked contract.

Check rendered HTML on open, screen or status changes, errors and modals, and promised visible outcomes. Use `/state/...` for intermediate state. Target elements with simple tag-prefixed selectors such as `span#score` or `div.cell`, without combinators or bare IDs. Check boolean attributes as empty strings, using `html_attr` with `=` and `""` or `html_exists` with `[attr=""]` paired with an exact check. [UI and screens](ui-and-screens.md)

### Keep scenarios focused

Aim for 5–8 readable steps and use the advisory 15-step limit (`scenario-oversized`). Split a long flow into `<slug>.<variant>.json` siblings with independent starting worlds. Check coverage across siblings. A run of one variant is partial evidence. Keep Prompt Space assertions and negative and security probes even when splitting.

Run offline `pdd lint` after the prompt, Story, and scenario are integrated and before [Prompt Space proof](../SKILL.md#3-prove-and-review-in-prompt-space). It checks pointers, operators, mocks, and coverage without AI or network. Read [Story harnesses](story-harnesses.md) when binding ports, reusing fixture worlds, using `--live-local`, or staging cross-space scenarios. Read [Ports and native code](ports-and-native.md) when the boundary uses a CLI or native adapter.

### Full multi-part Story coverage

Before reporting done on a multi-part product, list each part that runs on its own (such as an app/UI, a server/relay, or a local host/worker). For each part, list every PRD requirement, hard rule, limit, expiry, masking/security guard, and negative/error edge case it must meet, and write deterministic Story assertions starting at that part's real entry verifying an observable result for the user or the next part (reusing one part's exact output shape as the next part's input fixture so mocked boundaries never drift). Add cross-part Journeys, and report any requirement without a Story honestly under `Not proved:`.
