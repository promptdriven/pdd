# Check oversized Stories by authored line count

As a developer authoring Compact JSON Stories, I want offline lint and the runtime bridge to measure authored scenario lines rather than expanded compiled v1 lines, so that compact scenarios under 1,000 lines stay quiet while genuinely oversized authored scenarios emit one clear warning.

## Acceptance criteria

1. **compact-under-limit-stays-quiet** A compact scenario with 1 step, 103 authored lines, and 1,365 compiled lines produces zero `scenario-oversized` findings, and the exact boundary of 15 steps and 1,000 authored lines also produces zero findings.
2. **oversized-authored-lines-warns** An authored scenario with 1,004 authored lines (and 1,365 compiled lines) or 1,001 authored lines emits one non-blocking `warn` `scenario-oversized` finding quoting the authored line count (limit 1,000) and sibling-split guidance.
3. **combined-steps-and-lines-single-warning** A scenario with 16 steps and 1,004 authored lines emits one `scenario-oversized` warning reporting both the 16-step limit and the 1,004-line limit together.
4. **forward-root-relative-counts** `resolve_authored_line_count` resolves both `"tests/app.json"` and `"./tests/app.json"` from root-relative `forwarded_counts` ahead of pre-overlay counts.
5. **pre-overlay-fallback-and-invalid-rejection** When `forwarded_counts` omits a path, `resolve_authored_line_count` falls back to `pre_overlay_counts` joined with `root`, and returns `null` for missing, negative, or path-escaping (`../outside.json`) lookups.

## Rules to check

- Compiled v1 expansion must never trigger a false `scenario-oversized` warning on an authored scenario at or under 1,000 lines. Forbidden: warning on 103 or 1,000 authored lines when compiled lines exceed 1,000.
- Path-traversal or negative line-count values must never be accepted. Forbidden: returning a non-null count for `../outside.json` or `-1`.
