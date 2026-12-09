# Architecture graph

Own `crates/pdd-core/src/graph/mod.rs`, `crates/pdd-core/src/graph/facts.rs`, `crates/pdd-core/src/graph/product.rs` and `crates/pdd-core/src/graph/run.rs`. Build one graph of a repository's prompts, contracts, drawings, Stories, scenarios, app maps and owned code from files the repository already has, so every consumer reads the same facts (#3895). The format is `pdd.arch-graph.v1`, named in the top-level `schema_version` field. The field names follow the cross-repo spec, because the Prompt Debugger and other repositories read the same JSON. The graph is Rust only: the JS fallback in `src/` is frozen and does not build it. Checked-in fixtures in `test/fixtures/arch-graph/` pin the exact JSON.

## Domain decisions

- **No new syntax.** The graph comes only from what authors already write: Markdown links, `kind: native-only` frontmatter, `pdd-bindings.json`, code headers (`// Prompt: …` and the other forms `pdd_core::ownership::header_entries` reads), scenario `entry_path` fields, app maps, the product tables (`product/map.md`, `product/plan.md`, `contracts/world.md`) and build manifests. Nothing else is guessed from folder names.
- **Shared helpers.** Reuse what lint already uses instead of new parsers:
  - `extract_relative_markdown_links` and `is_native_only_prompt` from `pdd_core::prompt_meta`. Each link also reports its `#anchor` (the text after `#`, trimmed, or none) and `anchors`: every distinct non-empty fragment written for that target on that line, in order (the graph uses the first). Links are deduplicated exactly as before, so path-only callers see no change.
  - `header_entries` from `pdd_core::ownership`.
  - `graph/facts.rs` holds the small path and file facts that both the graph and offline lint need: `is_fixture_dir`, `is_contract_doc_path`, `is_lintable_story_path`, `scenario_prompt_refs` and `extract_bound_modules`. They moved here from `pdd-lint` unchanged, and `pdd-lint` re-exports them, so lint behaves the same.
- **Pure.** `derive_arch_graph` gets the file list and two read functions (whole file, and the first 4 KiB of a code file). It does no file access, Git calls or AI calls of its own. The same files always give the same graph.
- **Node ids are repo paths.** Every node id is the file's canonical repo-relative path (`prompts/orders/checkout.prompt.md`), never a bare stem, so two files with the same name in different folders stay apart. A contract node id is the file path only (`contracts/world.md`) with any heading fragment removed.
- **Which files become nodes.** Files under `.pdd/` or a `fixtures/` folder are skipped. The rest are classified in this order:
  - `prompt`: ends in `.prompt.md`.
  - `contract`: a `.md` file under a `contracts/` folder.
  - `drawing`: ends in `.ui.svg`.
  - `story`: a Story file, as `is_lintable_story_path` decides.
  - `scenario`: a scenario JSON file under a test folder (`is_test_scenario_json_path`).
  - `app_map`: `app-map.json`, `*.app-map.json` or `app/maps/*.json`.
  - `code`: any other file that a prompt owns. A file nobody owns is not a node.
- **Node fields.** Each node has `id` and `kind`. Prompts, contracts and Stories add `title`, the first `# Heading` outside frontmatter and code fences, when there is one. Prompts add `native_only` (`true` or `false`). Multi-part repos add `part`, and code nodes add `build_module` (see below).
- **Edges.** Each edge has `from`, `to` and `kind`. An edge is kept only when both ends are nodes. A link to a missing file is dropped here; finding broken links is lint's job.
  - `depends_prompt`: a prompt links to another prompt under `## Dependencies`. Adds `source_line`, the line of the link.
  - `uses_contract`: a prompt links to a contract under `## Dependencies`. Adds `source_line`, and `anchor` when the link has one (a link to the world contract with fragment `ledger` gives `anchor: "ledger"`).
  - `uses_drawing`: a prompt links to a drawing anywhere in its text. Adds `source_line`.
  - `owns_code`: a prompt owns a code file. Adds `via`: `bindings` (from `pdd-bindings.json`), `header` (from the file's first 4 KiB), or both, sorted.
  - `tests_scenario`: a scenario names a prompt in `entry_path`, `entry_paths`, `steps[].entry_path` or `context`.
  - `verifies_story`: a scenario belongs to a Story: its `story_path`, or else the one Story whose file name matches the scenario's name (`tempconv.json` or `tempconv.edge.json` for `tempconv.md`). No edge when the match is not unique.
  - `maps`: an app map names a prompt, drawing or Story. A string counts when it resolves to a known file, as written or relative to the app map.
  - `world_writer`: a prompt writes a key of the shared world. For each row of the `Key | Writer` table in `contracts/world.md`, there is one edge from each prompt of the writing part (or from the prompt the Writer cell names) to `contracts/world.md`. Adds `source_line` (the row) and `anchor` (the key).
- **Duplicates.** Two edges with the same `from`, `to`, `kind` and `anchor` are one edge, which keeps the lowest `source_line`.
- **Multi-part repos.** These files are read only at the repo root, and only their tables. Lint and `pdd product` check them; the graph does not report problems in them.
  - `parts`: the `## Parts` table in `product/map.md`. Each row gives `{id, folder?, what?, line}` from the `Part`, `Folder` and `What it is` columns, in table order. A repeated part keeps its first row.
  - `boundaries`: the `## Boundaries` table in `product/plan.md` (`From | To | What crosses | Contract`). Each row gives `{from, to, what_crosses, contract?, contracts?, source, line}`, in table order. `from` and `to` are comma-separated lists as written, including `all`, `*` and outside actors. `what_crosses` holds the cell text. `source` is `product/plan.md`.
    - The last column accepts either `Contract` or `Contracts`. Collect Markdown link destinations, backticked paths, and plain Markdown file paths together in cell order. Link titles, angle delimiters, and surrounding punctuation are syntax. Strip each reference's heading fragment independently.
    - A reference beginning with `../` resolves relative to the plan's `product/` directory. Existing repository-relative spellings keep their root. Reject absolute paths, backslashes, traversal above the repository root, and references without a Markdown file path. Parts folder cells retain their existing single-folder parsing.
    - Deduplicate resolved paths in first-seen order. The optional string `contract` holds the first valid path. The optional string array `contracts` holds the complete list when it has more than one distinct path. With no valid paths, omit both fields.
  - `architecture_docs`: the repo paths of the architecture docs: `["product/architecture.md"]` when it exists. It is free-form text for people and is never parsed.
  - `world_writers`: one `{key, writer, source, line}` for each row of the world writer table, in table order. `writer` is the Writer cell as written, and `source` is `contracts/world.md`.
  - The world writer table is the one table in `contracts/world.md` with `Key` and `Writer` columns, outside code fences. With none, or more than one, there are no `world_writer` edges.
- **Part of a node.** A non-code node is in the part whose `Folder` holds it (the longest folder wins). A code node takes the part of the prompts that own it, never one guessed from its own folder. When its owners are in different parts, it has no `part`.
- **Build module.** A code node's `build_module` is the folder of the nearest `build.gradle`, `build.gradle.kts`, `Cargo.toml`, `package.json`, `pyproject.toml` or `go.mod` above it (`.` for the repo root), so two build modules that share one prompt stay apart. With no manifest above it, there is no `build_module`.
- **Single-app repos.** `parts`, `architecture_docs`, `boundaries` and `world_writers` are always present, as `[]` when the repo has none of the files above.
- **Stable order.** The top-level fields come in this order: `schema_version`, `parts`, `architecture_docs`, `nodes`, `edges`, `boundaries`, `world_writers`. Nodes are sorted by `id`. Edges are sorted by `from`, `to`, `kind`, then `anchor` (no anchor first). Strings compare by UTF-16 code units. Optional fields are left out when empty, never written as `null`.
- **Saved copy.** A command that saves the graph for reuse writes it to `.pdd/arch-graph.json`, a derived cache that is never checked in. `pdd lint --graph` only prints it.

## Interface

- `ARCH_GRAPH_SCHEMA`: `"pdd.arch-graph.v1"`.
- `derive_arch_graph(files, read, read_head) -> ArchGraph`: `files` is the repo-relative file list; `read` returns a whole file and `read_head` the first 4 KiB of one, or `None`.
- `format_arch_graph(graph) -> String`: pretty JSON with two-space indent and a trailing newline. This is the exact text the fixtures check.
- `run_arch_graph(cwd, no_git) -> (exit_code, stdout, stderr)`: lists and reads the files, then formats the graph.

## Output (`pdd lint --graph [--no-git]`)

- The CLI lists the repository's files the same way offline `pdd lint` does: Git-visible files from the Git root, or a `.gitignore`-aware walk of the current folder outside Git or with `--no-git`. Files are read with the same safe readers (2 MiB per file; 4 KiB plus one byte for a code head).
- stdout gets `format_arch_graph(graph)` and the exit code is `0`. The output is always JSON, so `--json` is accepted and changes nothing.
- Any target, or any option other than `--no-git` and `--json`, exits `2` with: `pdd lint --graph prints the graph of the whole repository, so it takes no targets. It accepts only --no-git and --json.`
- When the files cannot be listed, exit `2` with: `pdd lint --graph could not list the repository files. Run it inside a Git repository, or add --no-git.`

## Dependencies

None.
