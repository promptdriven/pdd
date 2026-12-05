# Architecture graph

Own the Rust architecture graph: the pure builder in `crates/pdd-core/src/graph/mod.rs` and the repository loader and `pdd product graph` command in `crates/pdd-product/src/graph.rs`. Derive `pdd.arch-graph.v1` from files a repository already has, so pictures, lint facts and the Debugger share one map. People write no new syntax for it. There is no JavaScript copy.

## Domain decisions

- **Deterministic, offline, no AI.** The graph comes only from Git-visible files. The same files give byte-identical JSON: every array is sorted by a stable key, maps are ordered, and the output has no timestamps, absolute paths, hostnames or counts of elapsed time. The command never writes files.
- **Works on every repository.** A repository without `product/` files, contracts or Stories still gives a valid graph with empty `parts`, `boundaries`, `world_writers` and `architecture_docs`. A product file that a strict reader refuses (missing column, two writer tables) adds one sorted `warnings` line naming the file and the reader's reason. Its array stays empty, and the rest of the graph is still built.
- **Visible files.** Use the discovery file list with nested fixture projects excluded (a folder with both `user_stories/` and `tests/` below the root). Secret paths are never read. Read at most the shared safe-file size per file; an unreadable file keeps its node but gets no title, summary or edges.
- **Node ids are canonical repo-relative paths**, never bare stems, so two files with the same basename stay apart. A `contract_section` id is the contract path, `#`, and the anchor exactly as linked.
- **Node kinds:**
  - `prompt`: every `*.prompt.md`. `native_only: true` when its frontmatter says `kind: native-only`.
  - `contract`: every `.md` or `.json` file under a `contracts/` folder, and every other non-prompt, non-Story `.md` or non-scenario `.json` file that a prompt links as a dependency.
  - `contract_section`: one per distinct `(contract, anchor)` that a `uses_contract` edge names. `title` is the heading the anchor selects with the shared Markdown section rules, when one matches.
  - `code`: every other non-prompt file with an explicit owner (a `// Prompt:`-style header in its first 4 KiB, a legacy `Generated from` header, or a `pdd-bindings.json` entry), using the shared owner lookup. Filename matches and prose mentions never make an owner.
  - `story`: every Story path under `user_stories/` (journeys included). `scenario`: every test-folder JSON file that the shared scenario check accepts as a PDD scenario.
  - `drawing`: every `.svg` file that is a `.ui.svg` or that a prompt links. `app_map`: every `app-map.json` and every `.json` under an `app/maps/` folder.
  - `architecture_doc`: `product/architecture.md` and `architecture.md` directly inside a part folder or a top-level folder named after a part. Their text is never read or parsed.
- **Node fields:** `id`, `kind`, optional `part`, `display_name` (basename without `.prompt.md`; the heading text for a section), `title` (first `# ` line outside fences and frontmatter) and `summary` (first sentence of the first prose paragraph after the title, at most 240 characters). Architecture docs, app maps, drawings and code carry no title or summary.
- **Parts.** A prompt's `part` is the `## Parts` row whose `Folder` is the longest folder prefix of the prompt path. A code node gets the `part` of its owning prompts only when they all share one part; it is never guessed from code folders.
- **Edges** have `from`, `to`, `kind`, optional `anchor` (the `#fragment` without `#`) and optional `operations`. One edge exists per distinct `(from, to, kind, anchor)`; a file linked whole and by a section gives two edges. Edges only join existing nodes. Kinds:
  - `depends_prompt`: prompt → prompt from `## Dependencies` links and explicit `## Calls` links.
  - `uses_contract`: prompt → contract from `## Dependencies` links and explicit `contracts/….md#anchor` mentions, read with the same reference rules as the Runtime upload.
  - `uses_drawing`: prompt → drawing from dependency links, image links and other appearance references.
  - `owns_code`: prompt → each file it explicitly owns (a `code` node, or an owned file of another kind); a file with several owners gets one edge per owner.
  - `tests_scenario`: entry prompt → scenario from the scenario's `entry_path`, `entry_paths[]` and each step's `entry_path`.
  - `verifies_story`: scenario → Story from the shared Story–test pairing and the scenario's text `story_path`.
  - `world_writer`: `contracts/world.md` → the record contract linked in a writer row's `What it holds` cell, with its anchor.
- **Operations.** A `depends_prompt` edge lists the sorted, distinct operations the caller names for that target: `## Calls` links with ``operation `x` ``, valid `Calls` column tokens `<module>.<op>` whose module is the target's stem or path, and legacy interface `calls[]` entries with `target` and `target_operation`. Calls that match no linked prompt (ports) add nothing.
- **Product tables.** `parts[]` (`name`, `folder`, `description`) comes from `product/map.md` `## Parts`. `boundaries[]` (`from`, `to`, `what_crosses`, `contract`, `line`) comes from the 4-column `product/plan.md` `## Boundaries` table, with `line` the 1-based file line of the row and `contract_links` the contract paths and anchors the `Contract` cell links or names. `world_writers[]` (`key`, `writer`, `part` when the writer's first word is a part name, `records` with `path` and `anchor`, `line`) comes from the single `Key`/`Writer` table in `contracts/world.md`, read by the existing product reader.
- **Sort keys:** nodes by `id`; edges by `(from, to, kind, anchor)`; parts by `name`; boundaries by `(line, from, to)`; world writers by `(key, line)`; record and contract links by `(path, anchor)`; `architecture_docs` and `warnings` as text.

## Public contract

- `pdd_core::graph::ARCH_GRAPH_SCHEMA = "pdd.arch-graph.v1"`.
- `pdd_core::graph::GraphSources { files: Vec<String>, texts: BTreeMap<String, String>, owners: BTreeMap<String, Vec<String>>, parts: Vec<GraphPart>, boundaries: Vec<BoundaryRow>, world_writers: Vec<WorldWriterRow>, warnings: Vec<String> }` holds already-read facts. `derive_arch_graph(&GraphSources) -> ArchGraph` does no file or network I/O.
- `ArchGraph` serializes as `{ schema, nodes, edges, parts, boundaries, world_writers, architecture_docs, warnings }`. Optional node and edge fields are omitted when absent or empty.
- `pdd_product::graph::build_arch_graph(root: &Path) -> Result<ArchGraph, String>` reads the repository with the shared discovery, owner and product readers and calls `derive_arch_graph`. `Err` only when Git-visible files cannot be listed.
- `pdd product graph` (Rust CLI only) prints the graph as pretty JSON with one final newline to stdout and exits `0`. It takes no options. Outside a Git repository it writes `pdd product graph needs a Git repository.` and `Fix: run it inside your project, or run \`git init\`.` to stderr and exits `2`. Other read failures exit `1` with the reason on stderr. Top-level `pdd graph` stays removed.

## Dependencies

- [Markdown contract sections](contract-markdown-sections.prompt.md) selects the heading an anchor names.
- [File owner lookup](file-owner.prompt.md) defines explicit ownership.
- [Product plans and progress](product.prompt.md) defines the map, plan and world readers.
