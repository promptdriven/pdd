//! `pdd.arch-graph.v1` goldens and invariants on small fixture repositories.
//! Set `PDD_UPDATE_GRAPH_GOLDEN=1` to rewrite the goldens after an intended change.

use pdd_product::graph::build_arch_graph;
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixtures() -> PathBuf {
    repo_root().join("test/fixtures/arch-graph")
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn git(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .status()
        .unwrap();
    assert!(status.success(), "git {args:?} failed");
}

/// Copy a fixture into a fresh Git repository so discovery sees it as a root.
fn fixture_repo(name: &str) -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    copy_dir(&fixtures().join(name), tmp.path());
    git(tmp.path(), &["init", "-q"]);
    git(tmp.path(), &["add", "-A"]);
    tmp
}

fn graph_json(name: &str) -> String {
    let repo = fixture_repo(name);
    build_arch_graph(repo.path()).unwrap().to_json()
}

fn check_golden(name: &str) -> Value {
    let actual = graph_json(name);
    let golden = fixtures().join(format!("{name}.graph.json"));
    if std::env::var_os("PDD_UPDATE_GRAPH_GOLDEN").is_some() {
        fs::write(&golden, &actual).unwrap();
    }
    let expected = fs::read_to_string(&golden).unwrap();
    assert_eq!(
        actual,
        expected,
        "{name}: graph differs from {}",
        golden.display()
    );
    serde_json::from_str(&actual).unwrap()
}

fn edges<'a>(graph: &'a Value, kind: &str) -> Vec<&'a Value> {
    graph["edges"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["kind"] == kind)
        .collect()
}

fn node<'a>(graph: &'a Value, id: &str) -> &'a Value {
    graph["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|n| n["id"] == id)
        .unwrap_or_else(|| panic!("missing node {id}"))
}

fn has_edge(graph: &Value, from: &str, to: &str, kind: &str, anchor: Option<&str>) -> bool {
    edges(graph, kind).iter().any(|e| {
        e["from"] == from && e["to"] == to && e.get("anchor").and_then(Value::as_str) == anchor
    })
}

#[test]
fn single_app_without_product_files_matches_golden() {
    let g = check_golden("single-app");
    assert_eq!(g["schema"], "pdd.arch-graph.v1");
    for key in [
        "parts",
        "boundaries",
        "world_writers",
        "architecture_docs",
        "warnings",
    ] {
        assert_eq!(g[key], Value::Array(Vec::new()), "{key} must be empty");
    }
    // The #fragment survives on the edge; the target stays the file node.
    assert!(has_edge(
        &g,
        "prompts/greeter.prompt.md",
        "contracts/greeting.md",
        "uses_contract",
        Some("greeting"),
    ));
    assert!(has_edge(
        &g,
        "prompts/format.prompt.md",
        "contracts/greeting.md",
        "uses_contract",
        None
    ));
    assert_eq!(
        node(&g, "contracts/greeting.md#greeting")["title"],
        "Greeting"
    );
    let dep = edges(&g, "depends_prompt");
    assert_eq!(dep.len(), 1);
    assert_eq!(dep[0]["operations"], serde_json::json!(["render"]));
    assert!(has_edge(
        &g,
        "prompts/greeter.prompt.md",
        "src/greeter.js",
        "owns_code",
        None
    ));
    assert!(has_edge(
        &g,
        "prompts/greeter.prompt.md",
        "tests/greet.json",
        "tests_scenario",
        None
    ));
    assert!(has_edge(
        &g,
        "tests/greet.json",
        "user_stories/greet.md",
        "verifies_story",
        None
    ));
    assert!(!g["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .any(|n| n["id"] == "src/util.js"));
    assert_eq!(
        node(&g, "prompts/greeter.prompt.md")["summary"],
        "Greet a person by name."
    );
}

#[test]
fn brownfield_keeps_same_basenames_apart_and_reads_every_owner_source() {
    let g = check_golden("brownfield");
    let orders = node(&g, "prompts/orders/checkout.prompt.md");
    let billing = node(&g, "prompts/billing/checkout.prompt.md");
    assert_eq!(orders["display_name"], billing["display_name"]);
    assert!(has_edge(
        &g,
        "prompts/orders/checkout.prompt.md",
        "prompts/billing/checkout.prompt.md",
        "depends_prompt",
        None,
    ));
    // `## Calls` and legacy interface calls[] both name operations on the linked prompt.
    let deps = edges(&g, "depends_prompt");
    assert_eq!(deps.len(), 1);
    assert_eq!(
        deps[0]["operations"],
        serde_json::json!(["charge", "refund"])
    );
    // A bound JSON file that a prompt links stays a contract and still shows its owner.
    assert_eq!(node(&g, "data/rates.json")["kind"], "contract");
    assert!(has_edge(
        &g,
        "prompts/billing/checkout.prompt.md",
        "data/rates.json",
        "uses_contract",
        None,
    ));
    for (owner, code) in [
        ("prompts/orders/checkout.prompt.md", "src/orders/index.ts"),
        ("prompts/billing/checkout.prompt.md", "src/billing/index.ts"),
        ("prompts/orders/checkout.prompt.md", "src/shared/money.ts"),
        ("prompts/billing/checkout.prompt.md", "src/shared/money.ts"),
        ("prompts/billing/checkout.prompt.md", "src/legacy.ts"),
        ("prompts/billing/checkout.prompt.md", "data/rates.json"),
    ] {
        assert!(
            has_edge(&g, owner, code, "owns_code", None),
            "{owner} -> {code}"
        );
    }
    assert!(has_edge(
        &g,
        "prompts/orders/checkout.prompt.md",
        "views/cart.ui.svg",
        "uses_drawing",
        None,
    ));
    assert!(has_edge(
        &g,
        "prompts/orders/checkout.prompt.md",
        "tests/checkout.json",
        "tests_scenario",
        None,
    ));
    assert!(!g["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .any(|n| n["id"] == "src/orphan.ts"));
}

#[test]
fn multi_part_product_reads_parts_boundaries_and_world_writers() {
    let g = check_golden("coffee");
    let parts: Vec<&str> = g["parts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| p["name"].as_str().unwrap())
        .collect();
    assert_eq!(parts, ["barista", "phone", "server"]);
    assert_eq!(node(&g, "prompts/phone/phone.prompt.md")["part"], "phone");
    // Code takes its owning prompt's part, never a part guessed from its own folder.
    assert_eq!(node(&g, "src/server/orders.ts")["part"], "server");
    // Owners in two different parts give no part.
    assert!(node(&g, "src/shared/ids.ts").get("part").is_none());
    assert!(has_edge(
        &g,
        "prompts/phone/phone.prompt.md",
        "src/shared/ids.ts",
        "owns_code",
        None
    ));
    assert!(has_edge(
        &g,
        "prompts/server/server.prompt.md",
        "src/shared/ids.ts",
        "owns_code",
        None
    ));
    let boundary = &g["boundaries"][0];
    assert_eq!(boundary["from"], "phone");
    assert_eq!(boundary["to"], "server");
    assert_eq!(boundary["line"], 9);
    assert_eq!(
        boundary["contract_links"],
        serde_json::json!([
            {"path": "contracts/orders.md", "anchor": "order"},
            {"path": "contracts/orders.md", "anchor": "orderrequest"}
        ])
    );
    let tickets = g["world_writers"]
        .as_array()
        .unwrap()
        .iter()
        .find(|w| w["key"] == "tickets")
        .unwrap();
    assert_eq!(tickets["part"], "barista");
    assert!(has_edge(
        &g,
        "contracts/world.md",
        "contracts/tickets.md",
        "world_writer",
        Some("ticket"),
    ));
    assert!(has_edge(
        &g,
        "prompts/server/server.prompt.md",
        "contracts/orders.md",
        "uses_contract",
        Some("orderview"),
    ));
    assert_eq!(
        g["architecture_docs"],
        serde_json::json!(["product/architecture.md", "prompts/server/architecture.md"])
    );
    assert_eq!(node(&g, "prompts/server/architecture.md")["part"], "server");
    assert!(node(&g, "product/architecture.md").get("title").is_none());
    assert!(has_edge(
        &g,
        "tests/J1-coffee-pickup.json",
        "user_stories/journeys/J1-coffee-pickup.md",
        "verifies_story",
        None,
    ));
}

#[test]
fn the_same_files_give_byte_identical_graphs() {
    for name in ["single-app", "brownfield", "coffee"] {
        assert_eq!(graph_json(name), graph_json(name), "{name}");
    }
}

#[test]
fn unreadable_product_tables_become_warnings_not_failures() {
    let repo = fixture_repo("coffee");
    let world = repo.path().join("contracts/world.md");
    let mut text = fs::read_to_string(&world).unwrap();
    text.push_str("\n| Key | Writer |\n|---|---|\n| extra | phone |\n");
    fs::write(&world, text).unwrap();
    let map = repo.path().join("product/map.md");
    let map_text = fs::read_to_string(&map)
        .unwrap()
        .replace("| Part | Folder |", "| Name | Folder |");
    fs::write(&map, map_text).unwrap();
    let g: Value = serde_json::from_str(&build_arch_graph(repo.path()).unwrap().to_json()).unwrap();
    assert_eq!(g["world_writers"], Value::Array(Vec::new()));
    assert_eq!(g["parts"], Value::Array(Vec::new()));
    assert_eq!(
        g["warnings"],
        serde_json::json!([
            "contracts/world.md: ambiguous writer tables.",
            "product/map.md: Parts is missing column Part."
        ])
    );
    assert!(g["boundaries"].as_array().is_some_and(|b| b.len() == 2));
    assert!(g["edges"].as_array().is_some_and(|e| !e.is_empty()));
}
