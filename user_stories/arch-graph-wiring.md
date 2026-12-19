# Attach architecture graph and parse world writers

As a developer using the hosted Debugger Architecture View, I want `pdd <PROMPT.md|STORY|.>` and `pdd test` to attach a valid `.pdd/arch-graph.json` path (skipping dry-run and non-session invocations) and parse `contracts/world.md` writers for product composition and hygiene checks, so that live sessions show the architecture graph and check world ownership accurately.

## Acceptance criteria

1. **attach-hosted-check-and-try** Calling `plan_arch_graph_attachment` with `has_git_root: true` and empty flags returns `attach: true` and `path: ".pdd/arch-graph.json"` for both `"check"` and `"try"`.
2. **skip-dry-run-check-flags** Calling `plan_arch_graph_attachment` for `"check"` with `has_git_root: true` and `"--files"`, `"--read"`, or `"--explain-bindings"` returns `attach: false` with no `path`.
3. **skip-stop-and-non-git** Calling `plan_arch_graph_attachment` for `"try"` with `"--stop"` or for `"check"` with `has_git_root: false` returns `attach: false`.
4. **parse-world-writers-table** Calling `parse_product_world_writers` with a `Key | Writer` table parses `` `orders` `` and `` `prompts/orders.prompt.md` `` on line 3, ignores a fenced example table, and skips a row with `"-"`.
5. **reject-ambiguous-world-tables** Calling `parse_product_world_writers` with two `Key | Writer` tables or no matching table returns `writers: []`.

## Rules to check

- Dry-run check flags and non-session `try` flags never attach or write `.pdd/arch-graph.json`. Forbidden: returning `attach: true` when `--files`, `--read`, `--explain-bindings`, or `--stop` is passed, or when `has_git_root` is `false`.
- Ambiguous `contracts/world.md` tables never guess a writer list. Forbidden: returning non-empty `writers` when two tables declare both `Key` and `Writer`.
