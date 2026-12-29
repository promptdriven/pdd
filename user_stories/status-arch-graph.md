# Inspect the architecture graph with pdd status --graph

As a developer inspecting repository structure offline, I want `pdd status --graph` to emit the `pdd.arch-graph.v1` JSON graph and `pdd lint --graph` to point me to `pdd status --graph`, so that offline inspection lives under `pdd status` and `pdd lint` stays focused on checking errors.

## Acceptance criteria

1. **status-help-lists-graph** `pdd status --help` lists `pdd status --graph` and `--no-git`, prints nothing to stderr, and exits with code 0.
2. **lint-graph-removed-pointer** `pdd lint --graph`, `pdd lint --no-git --graph`, and `pdd help lint --graph` exit with code 2, leave stdout empty, and print `pdd lint --graph was removed. Run pdd status --graph instead.` to stderr.
3. **status-graph-flag-guards** `pdd status --graph prompts/app.prompt.md`, `pdd status --graph --files`, and `pdd status --no-git` exit with code 2, leave stdout empty, and print usage guidance to stderr.
4. **status-graph-emits-json** Running `run_arch_graph` offline with `--no-git` emits valid `pdd.arch-graph.v1` JSON with sorted nodes and edges, empty stderr, and exit code 0.

## What must not change

- `pdd lint` keeps `--fix`, `--diff`, `--ai`, `--fail-on-warning`, and `--max-warnings` intact and never writes `.pdd/arch-graph.json`.
- `pdd status --graph` makes zero AI or network calls and never writes `.pdd/arch-graph.json`.
