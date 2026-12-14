//! #3895: the graph must match the checked-in fixtures in `test/fixtures/arch-graph/` byte for
//! byte.

use pdd_core::graph::{derive_arch_graph, format_arch_graph, run_arch_graph, ARCH_GRAPH_SCHEMA};
use std::fs;
use std::path::{Path, PathBuf};

fn fixtures_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/arch-graph")
}

fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
    for entry in fs::read_dir(dir).expect("read fixture dir") {
        let path = entry.expect("entry").path();
        if path.is_dir() {
            walk(&path, root, out);
        } else {
            let rel = path.strip_prefix(root).expect("under root");
            out.push(
                rel.components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join("/"),
            );
        }
    }
}

fn fixture_graph(name: &str) -> String {
    graph_of(&fixtures_dir().join(name).join("repo"))
}

fn graph_of(root: &Path) -> String {
    let mut files = Vec::new();
    walk(root, root, &mut files);
    let read = |rel: &str| fs::read_to_string(root.join(rel)).ok();
    let read_head = |rel: &str| {
        let bytes = fs::read(root.join(rel)).ok()?;
        Some(String::from_utf8_lossy(&bytes[..bytes.len().min(4096)]).into_owned())
    };
    format_arch_graph(&derive_arch_graph(&files, &read, &read_head))
}

#[test]
fn shared_fixtures_match_expected_json_byte_for_byte() {
    let mut names: Vec<String> = fs::read_dir(fixtures_dir())
        .expect("fixtures")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .filter(|name| fixtures_dir().join(name).join("repo").is_dir())
        .collect();
    names.sort();
    assert!(
        names.len() >= 3,
        "expected the shared fixtures, found {names:?}"
    );
    for name in names {
        let expected = fs::read_to_string(fixtures_dir().join(&name).join("expected.json"))
            .expect("expected.json");
        assert_eq!(fixture_graph(&name), expected, "fixture {name}");
    }
}

#[test]
fn pure_skips_pdd_and_fixture_folders_and_reads_code_only_through_read_head() {
    let files: Vec<String> = [
        "prompts/a.prompt.md",
        "prompts/b.prompt.md",
        "src/a.js",
        ".pdd/run/a.prompt.md",
        "test/fixtures/x/prompts/c.prompt.md",
        "notes.txt",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let body = |p: &str| -> Option<String> {
        match p {
            "prompts/a.prompt.md" => Some(
                "# A\n\n## Dependencies\n\n- [b](b.prompt.md)\n- [gone](gone.prompt.md)\n".into(),
            ),
            "prompts/b.prompt.md" => Some("# B\n".into()),
            "src/a.js" => Some("// Prompt: prompts/a.prompt.md\n".into()),
            "notes.txt" => Some("plain text\n".into()),
            _ => None,
        }
    };
    let heads = std::cell::RefCell::new(Vec::new());
    let read_head = |p: &str| {
        heads.borrow_mut().push(p.to_string());
        body(p)
    };
    let graph = derive_arch_graph(&files, &body, &read_head);
    assert_eq!(graph.schema_version, ARCH_GRAPH_SCHEMA);
    let ids: Vec<&str> = graph.nodes.iter().map(|n| n.id.as_str()).collect();
    assert_eq!(
        ids,
        ["prompts/a.prompt.md", "prompts/b.prompt.md", "src/a.js"]
    );
    let kinds: Vec<&str> = graph.edges.iter().map(|e| e.kind).collect();
    assert_eq!(kinds, ["depends_prompt", "owns_code"]);
    let mut heads = heads.into_inner();
    heads.sort();
    assert_eq!(heads, ["notes.txt", "src/a.js"]);
}

#[test]
fn empty_repo_gives_an_empty_valid_graph() {
    let graph = derive_arch_graph(&[], &|_| None, &|_| None);
    assert_eq!(
        format_arch_graph(&graph),
        "{\n  \"schema_version\": \"pdd.arch-graph.v1\",\n  \"parts\": [],\n  \"architecture_docs\": [],\n  \"nodes\": [],\n  \"edges\": [],\n  \"boundaries\": [],\n  \"world_writers\": []\n}\n"
    );
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("mkdir");
    for entry in fs::read_dir(from).expect("read dir") {
        let path = entry.expect("entry").path();
        let dest = to.join(path.file_name().expect("name"));
        if path.is_dir() {
            copy_dir(&path, &dest);
        } else {
            fs::copy(&path, &dest).expect("copy");
        }
    }
}

#[test]
fn run_arch_graph_no_git_prints_the_fixture_graph() {
    let dir = tempfile::tempdir().expect("tempdir");
    copy_dir(&fixtures_dir().join("single-app").join("repo"), dir.path());
    let expected = fs::read_to_string(fixtures_dir().join("single-app").join("expected.json"))
        .expect("expected");
    let (code, out, err) = run_arch_graph(dir.path(), true);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, expected);
    assert_eq!(err, "");
}

#[test]
fn relative_links_report_their_anchor() {
    let raw = "# P\n\nSee [units](../contracts/units.md#kelvin) and [plain](../contracts/units.md).\n\n## Dependencies\n\n- [world][w]\n- [<angle>](<../contracts/world.md#ledger>)\n\n[w]: ../contracts/world.md#accounts";
    let links: Vec<(String, usize, bool, Option<String>)> =
        pdd_core::prompt_meta::extract_relative_markdown_links(raw, "prompts/p.prompt.md")
            .into_iter()
            .map(|l| {
                (
                    l.target().to_string(),
                    l.line(),
                    l.in_dependencies(),
                    l.anchor().map(str::to_string),
                )
            })
            .collect();
    assert_eq!(
        links,
        vec![
            (
                "contracts/units.md".to_string(),
                3,
                false,
                Some("kelvin".to_string())
            ),
            (
                "contracts/world.md".to_string(),
                7,
                true,
                Some("accounts".to_string())
            ),
            (
                "contracts/world.md".to_string(),
                8,
                true,
                Some("ledger".to_string())
            ),
        ]
    );
}

/// The multi-part example lives in `examples/coffee-pickup/` today and moves to
/// `test/fixtures/coffee-pickup/` with #3918. Read whichever is there.
#[test]
fn coffee_pickup_multi_part_graph_matches_expected_json() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let root = ["test/fixtures/coffee-pickup", "examples/coffee-pickup"]
        .iter()
        .map(|p| repo.join(p))
        .find(|p| p.join("product/map.md").is_file())
        .expect("the coffee-pickup example");
    let expected = fs::read_to_string(fixtures_dir().join("coffee-pickup/expected.json"))
        .expect("expected.json");
    assert_eq!(graph_of(&root), expected);
}

#[test]
fn two_writer_tables_or_none_give_no_world_writer_edges() {
    let files: Vec<String> = [
        "product/map.md",
        "contracts/world.md",
        "prompts/a/a.prompt.md",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let map = "# M\n\n## Parts\n| Part | Folder |\n|---|---|\n| a | prompts/a |\n";
    let table = "| Key | Writer |\n|---|---|\n| k | a |\n";
    for (world, want) in [
        (format!("# W\n\n{table}"), 1),
        (format!("# W\n\n{table}\ntext\n\n{table}"), 0),
        ("# W\n\nNo table.\n".to_string(), 0),
    ] {
        let read = |p: &str| -> Option<String> {
            match p {
                "product/map.md" => Some(map.to_string()),
                "contracts/world.md" => Some(world.clone()),
                "prompts/a/a.prompt.md" => Some("# A\n".to_string()),
                _ => None,
            }
        };
        let graph = derive_arch_graph(&files, &read, &read);
        let writers = graph
            .edges
            .iter()
            .filter(|e| e.kind == "world_writer")
            .count();
        assert_eq!(writers, want, "{world}");
        assert_eq!(graph.world_writers.len(), want, "{world}");
        assert_eq!(graph.parts.len(), 1);
        assert_eq!(graph.nodes[1].id, "prompts/a/a.prompt.md");
        assert_eq!(graph.nodes[1].part.as_deref(), Some("a"));
    }
}

/// A boundary cell may list several parts. `from` and `to` keep each name; `what_crosses` keeps
/// the cell text, so prose with commas is not cut apart.
#[test]
fn boundary_rows_list_their_parts_and_keep_what_crosses_as_written() {
    let plan = "# P\n\n## Boundaries\n| From | To | What crosses | Contract |\n|---|---|---|---|\n| phone, board | server | menu, orders, and the status of each order | `contracts/a.md` |\n";
    let files = vec!["product/plan.md".to_string()];
    let read = |p: &str| (p == "product/plan.md").then(|| plan.to_string());
    let graph = derive_arch_graph(&files, &read, &read);
    let row = &graph.boundaries[0];
    assert_eq!(row.from, ["phone", "board"]);
    assert_eq!(row.to, ["server"]);
    assert_eq!(
        row.what_crosses,
        "menu, orders, and the status of each order"
    );
    assert_eq!(row.contract.as_deref(), Some("contracts/a.md"));
    assert_eq!(row.source, "product/plan.md");
}

#[test]
fn boundary_contracts_keep_order_anchors_and_plan_relative_links() {
    use pdd_core::graph::product::parse_boundaries;

    let plan = "# Plan\n\n## Boundaries\n| From | To | Contract |\n|---|---|---|\n| buyer | store | See [order](contracts/order.md#record) and [status](../contracts/status.md#ready). |\n| buyer | store | `contracts/legacy.md` |\n";
    let rows = parse_boundaries(plan);
    assert_eq!(
        rows[0].contract.as_deref(),
        Some("product/contracts/order.md#record")
    );
    assert_eq!(
        rows[0].contracts,
        [
            "product/contracts/order.md#record",
            "contracts/status.md#ready"
        ]
    );
    assert_eq!(rows[1].contract.as_deref(), Some("contracts/legacy.md"));
    assert!(rows[1].contracts.is_empty());
}
