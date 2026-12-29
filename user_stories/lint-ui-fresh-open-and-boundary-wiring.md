# Warn when a product boundary has no prompt link

As a developer building an app from several parts, I want `pdd lint` to warn when the plan connects two parts but no prompt links them, so that the parts really work together.

## Acceptance criteria

1. **warn-unlinked-boundary** When `product/plan.md` declares a `web` to `api` boundary on line 6 with runnable prompts in `prompts/web/app.prompt.md` and `prompts/api/orders.prompt.md` and zero `web` prompts link any `api` prompt under `## Dependencies`, offline lint exits `0` with one `boundary-unlinked-prompts` warning at `product/plan.md` line 6 and exits `1` when `max_warnings` is `0`.
2. **pass-linked-boundary** When `prompts/web/app.prompt.md` links `../api/orders.prompt.md` under `## Dependencies`, offline lint reports zero `boundary-unlinked-prompts` warnings and exits `0` when `max_warnings` is `0`.
3. **skip-unbuilt-and-native-only-parts** When `product/plan.md` declares boundaries from `web` to an unbuilt `billing` part with zero prompts and to a `transport` part containing only a `kind: native-only` prompt, offline lint emits zero `boundary-unlinked-prompts` warnings.

## Rules to check

- Advisory warnings default to `warn` and count toward `max_warnings` / `--fail-on-warning`. Forbidden: failing plain `pdd lint` on warnings alone or a false warning on unbuilt parts or purely `native-only` parts.
