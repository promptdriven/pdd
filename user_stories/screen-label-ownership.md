# Keep required labels inside their matched regions

As a developer comparing a rendered screen with `pdd test --screen`, I want drawing labels inside a matched region to match only text owned by that region, so that outside copies cannot mask a missing label.

## Acceptance criteria

1. With `pdd test --screen`, a painted `#ready-box` passes its ID check. A "READY" copy outside that box leaves the owned label `missing` and the comparison fails.
2. A visible READY label nested in the matched box or painted on the box itself passes when geometry and order match.
3. A hidden READY label inside the matched box remains hidden and fails, even when a visible READY copy exists outside.
4. A reference label without a matched enclosing id can still match visible page text globally.

## Rules to check

- When a drawing label belongs to a uniquely matched enclosing id, candidates are only that page element's own text and descendants: an empty owned candidate set means `missing`, hidden owned candidates mean `hidden`, and outside copies cannot turn either result into `pass`.
- Forbidden: a painted matched box with only an outside READY copy producing a passing owned READY row or passing comparison.
- Native browser and snapshot tests in `crates/pdd-lint` (`crates/pdd-lint/src/ui/screen_compare.rs`) verify DOM capture, label ownership, and CLI exit codes alongside [Keep linked screen drawings structurally safe and aligned](svg-layout-spec.md).

```pdd-boundary
prompts/cli/screen-compare.prompt.md
```
