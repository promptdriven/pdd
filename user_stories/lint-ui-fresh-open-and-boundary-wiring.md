# Warn on unlinked product boundaries and UI screens without fresh-open tests

As a developer authoring a PDD application, I want `pdd lint` to warn when a built product boundary has zero prompt dependency links or when a root UI screen is only tested with pre-seeded state, so that live Prompt Interpreter runs stay wired end-to-end and never strand users on dead-end opening screens.

## Acceptance criteria

1. **warn-unlinked-boundary** When `product/plan.md` declares a `web` to `api` boundary on line 6 with runnable prompts in `prompts/web/app.prompt.md` and `prompts/api/orders.prompt.md` and zero `web` prompts link any `api` prompt under `## Dependencies`, offline lint exits `0` with one `boundary-unlinked-prompts` warning at `product/plan.md` line 6 and exits `1` when `max_warnings` is `0`.
2. **pass-linked-boundary** When `prompts/web/app.prompt.md` links `../api/orders.prompt.md` under `## Dependencies`, offline lint reports zero `boundary-unlinked-prompts` warnings and exits `0` when `max_warnings` is `0`.
3. **skip-unbuilt-and-native-only-parts** When `product/plan.md` declares boundaries from `web` to an unbuilt `billing` part with zero prompts and to a `transport` part containing only a `kind: native-only` prompt, offline lint emits zero `boundary-unlinked-prompts` warnings.
4. **warn-ui-seeded-only** When root UI screen `prompts/home.prompt.md` is targeted by `tests/home.json` whose only `render` step passes pre-seeded state `{"state":{"session_id":"sess-1"}}`, offline lint exits `0` with one `ui-missing-fresh-open` warning on `prompts/home.prompt.md` and exits `1` when `max_warnings` is `0`.
5. **pass-ui-fresh-open** When `tests/home.json` includes a `render` step with empty state `{"state":{}}` targeting `prompts/home.prompt.md`, offline lint reports zero `ui-missing-fresh-open` warnings and exits `0` when `max_warnings` is `0`.
6. **exempt-child-ui-screen** When child UI screen `prompts/detail.prompt.md` is linked under `## Dependencies` by parent UI screen `prompts/home.prompt.md` and tested only with pre-seeded state `{"state":{"order_id":"ord-1"}}`, offline lint emits zero `ui-missing-fresh-open` warnings on `prompts/detail.prompt.md`.

## Rules to check

- Advisory warnings default to `warn` and count toward `max_warnings` / `--fail-on-warning`. Forbidden: failing plain `pdd lint` on warnings alone or false-warning on unbuilt parts, purely `native-only` parts, or child UI screens.
