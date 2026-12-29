# Architecture graph

Builds one deterministic `pdd.arch-graph.v1` JSON map of a repository's prompts, contracts, drawings, Stories, scenarios, screen maps, owned code, product parts, boundaries, and world writers purely from repository files with zero AI or network calls.

Offline lint, AI review, and human reviewers all need the same ground-truth map of how prompts, contracts, and code connect. Deriving the graph strictly from existing repository files prevents invented syntax, tool drift, and noisy nondeterministic diffs.

**In short**
- Starts when a person runs `pdd status --graph`, or when offline lint or AI lint asks for repository graph facts.
- Limits: reads up to 2 MiB per file and 4 KiB per ownership header, and skips `.pdd/` and `fixtures/` trees.
- When it says no: extra targets or unknown flags exit `2`, and a failed file listing returns `list_files_failed` with exit `2`.

![Inputs, outputs and dependencies of cli/arch-graph](../../.pdd/cards/cli/arch-graph.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `derive_arch_graph` | `{ files: text[], read, read_head }` | [ArchGraphSnapshot](../../contracts/lint-and-prove.md#archgraphsnapshot) | — | `file-owner.header_entries` |
| `format_arch_graph` | `{ graph: ArchGraphSnapshot }` | `{ json: text }` | — | — |
| `run_arch_graph` | `{ cwd: text, no_git: bool }` | `{ exit_code: int, stdout, stderr }` | `list_files_failed` | `git.files`, `fs.read` |

## External ports

- `git.files` takes `{ cwd, no_git }` and returns `{ files }` (using Git when `no_git` is `false` or a `.gitignore`-aware filesystem walk when `no_git` is `true`).
- `fs.read` takes `{ path }` and returns `{ value }` (`{ kind: "file", content }` or `null`).

## Dependencies

- [File owner lookup](file-owner.prompt.md)
- [ArchGraphSnapshot](../../contracts/lint-and-prove.md#archgraphsnapshot)
- [PromptSpine](../../contracts/lint-and-prove.md#promptspine)

</details>

## One snapshot with Nora

Nora runs `pdd status --graph` in a two-part repository. PDD lists the Git-visible files, skips `.pdd/` and `fixtures/`, and reads each file within safe size limits. It classifies `prompts/orders.prompt.md` as a `prompt`, `contracts/orders.md` as a `contract`, and `src/orders.rs` (which has a `// Prompt:` header) as `code`, while leaving unowned code out. It connects the dependency, contract, and ownership edges and prints pretty 2-space `pdd.arch-graph.v1` JSON to `stdout` with exit `0`, without writing `.pdd/arch-graph.json`.

## Nodes, edges, and classification rules

**Every node and edge comes strictly from existing repository artifacts with no invented syntax.** Facts are extracted only from Markdown links (including `#anchor` fragments), `kind: native-only` frontmatter, top-of-file ownership headers (`header_entries`), scenario `entry_path` and `story_path` fields, product tables (`product/map.md`, `product/plan.md`, `contracts/world.md`), and build manifests.

Paths inside `.pdd/` and `fixtures/` are skipped. Every node ID is its canonical repo-relative path, and contract node IDs never include `#anchor`. Files are classified in strict top-to-bottom priority:

| # | File match | Node kind |
|---|---|---|
| 1 | `*.prompt.md` | `prompt` |
| 2 | `contracts/**/*.md` | `contract` |
| 3 | `*.ui.svg` | `drawing` |
| 4 | Lintable Story path | `story` |
| 5 | Scenario JSON path | `scenario` |
| 6 | Screen map JSON when present | screen map |
| 7 | Any other file explicitly owned by a prompt | `code` |

Unowned code files are omitted. Each node takes `title` from its first `# Heading`, `native_only` on prompts, `part` from the longest matching `product/map.md ## Parts` folder (code nodes inherit `part` when all owning prompts agree), and `build_module` on code nodes from the nearest `Cargo.toml`, `package.json`, `pyproject.toml`, `go.mod`, or `build.gradle[.kts]`.

Edges are emitted only when both endpoints are nodes: `depends_prompt` (`## Dependencies` prompt links), `uses_contract` (`## Dependencies` contract links plus `anchor`), `uses_drawing` (any drawing link), `owns_code` (`via: header`), `tests_scenario`, `verifies_story`, `maps`, and `world_writer` (from `contracts/world.md` `Key | Writer`). Duplicate `(from, to, kind, anchor)` edges collapse to one edge keeping the lowest `source_line`.

For example: `prompts/orders.prompt.md` links to the `order` section of `contracts/orders.md` on lines 18 and 42. The graph has one `contract` node for the file and one `uses_contract` edge with `anchor: "order"` and `source_line: 18`.

Resolve a boundary contract's Markdown destination relative to `product/plan.md`, including parent segments that stay inside the repository. Read every link in a cell with surrounding text and keep each section anchor. A bare path or a Markdown destination starting with `contracts/` identifies a repository file. When a cell names several contracts, the graph includes them in cell order and keeps the first one in `contract`. For example, `Uses [LintFinding](../contracts/lint-and-prove.md#lintfinding) in CI` yields `contracts/lint-and-prove.md#lintfinding`.

## Building, formatting, and printing the graph

### `derive_arch_graph`

Computes the complete, deterministic `ArchGraphSnapshot` in memory from `files`, `read`, and `read_head`.

**It performs zero Git, filesystem, or AI I/O of its own and shares classifiers with offline lint so `pdd lint`, `pdd lint --ai`, and `pdd status --graph` always agree.**

Single-app repositories without product tables emit `[]` for `parts`, `architecture_docs`, `boundaries`, and `world_writers`.

For example: a small repo with only `prompts/calc.prompt.md` and `src/calc.rs` returns 2 nodes, 1 `owns_code` edge, and `[]` for `parts`, `architecture_docs`, `boundaries`, and `world_writers`.

### `format_arch_graph`

Serializes an `ArchGraphSnapshot` into stable 2-space JSON with a trailing newline.

**Key order and sorting are fixed so two runs on the same repository produce identical bytes.**

Top-level keys appear in exact order: `schema_version` (`"pdd.arch-graph.v1"`), `parts`, `architecture_docs`, `nodes`, `edges`, `boundaries`, and `world_writers`. `nodes` sort by `id` and `edges` sort by `(from, to, kind, anchor)` in UTF-16 code-unit order. Empty optional fields are omitted rather than written as `null`.

For example: an edge to `contracts/a.md` always sorts ahead of an edge from the same prompt to `contracts/b.md`, and a prompt without `part` omits the `part` key instead of writing `null`.

### `run_arch_graph`

Lists Git-visible files (or walks the directory when `no_git` is `true`), reads files with 2 MiB full-read and 4 KiB header-read caps, and prints the JSON snapshot to `stdout`.

**`pdd status --graph` never writes `.pdd/arch-graph.json` and accepts only `--no-git` and `--json`.**

Any target operand or other option exits `2`. A clean run exits `0`; if repository files cannot be listed, it exits `2` with `list_files_failed`.

For example: Nora runs `pdd status --graph prompts/orders.prompt.md`; because `--graph` forbids target operands, it exits `2` without printing JSON.

It says no when:

- Git or directory file discovery fails → `list_files_failed`
