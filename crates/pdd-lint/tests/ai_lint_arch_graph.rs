//! #3895: `pdd lint --ai` reads its linked-file manifest and graph facts from the architecture
//! graph, using the same fixtures as `pdd lint --graph`.

use pdd_lint::ai_lint::{
    build_adaptive_lint_prompt, build_ai_lint_target, collect_linked_manifest,
};
use std::fs;
use std::path::{Path, PathBuf};

fn fixture_repo(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../test/fixtures/arch-graph")
        .join(name)
        .join("repo")
}

fn files(root: &Path) -> Vec<String> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
        for entry in fs::read_dir(dir).expect("read_dir") {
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
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out.sort();
    out
}

#[test]
fn single_app_manifest_lists_drawings_owned_code_and_paired_files() {
    let root = fixture_repo("single-app");
    let target = build_ai_lint_target(&root, "prompts/tempconv.prompt.md", false).expect("target");
    let (manifest, facts) = collect_linked_manifest(&root, &files(&root), &[target]);

    assert_eq!(manifest.outgoing_links, ["prompts/format.prompt.md"]);
    assert_eq!(manifest.incoming_links, ["prompts/host.prompt.md"]);
    assert_eq!(manifest.contracts, ["contracts/units.md"]);
    assert_eq!(manifest.svg_drawings, ["drawings/main.ui.svg"]);
    assert_eq!(manifest.owned_code, ["src/tempconv.mjs"]);
    assert_eq!(manifest.paired_scenarios, ["tests/tempconv.json"]);
    assert_eq!(manifest.paired_stories, ["user_stories/tempconv.md"]);
    for path in ["drawings/main.ui.svg", "src/tempconv.mjs"] {
        assert!(manifest.all_linked.iter().any(|p| p == path), "{path}");
    }

    assert_eq!(facts.declared_links.len(), 1);
    let link = &facts.declared_links[0];
    assert_eq!(link.from, "prompts/tempconv.prompt.md");
    assert_eq!(link.kind, "checkable");
    assert_eq!(link.to, ["contracts/units.md", "prompts/format.prompt.md"]);
    assert_eq!(
        link.anchors,
        ["contracts/units.md#celsius", "contracts/units.md#kelvin"]
    );
    assert!(facts.boundaries.is_empty());
}

#[test]
fn multi_part_facts_keep_the_boundaries_of_the_target_part() {
    let root = fixture_repo("multi-part");
    let target = build_ai_lint_target(&root, "prompts/home/home.prompt.md", false).expect("target");
    let targets = [target];
    let (manifest, facts) = collect_linked_manifest(&root, &files(&root), &targets);

    assert_eq!(
        manifest.owned_code,
        ["home-ui/src/main/kotlin/Home.kt", "shared/Money.kt"]
    );
    assert_eq!(facts.boundaries.len(), 1);
    assert_eq!(facts.boundaries[0].from, ["home"]);
    assert_eq!(facts.boundaries[0].to, ["core"]);
    assert_eq!(
        facts.boundaries[0].contract.as_deref(),
        Some("contracts/cart.md")
    );
    assert_eq!(
        facts.declared_links[0].anchors,
        ["contracts/cart.md#totals"]
    );

    let prompt = build_adaptive_lint_prompt(&targets, &[], &manifest, &facts, &[]);
    let graph_facts = prompt
        .split("=== GRAPH FACTS ===")
        .nth(1)
        .expect("graph facts section");
    for needle in [
        "\"declared_links\"",
        "contracts/cart.md#totals",
        "\"boundaries\"",
        "\"what_crosses\"",
    ] {
        assert!(graph_facts.contains(needle), "missing {needle}");
    }
    assert!(prompt.contains("- shared/Money.kt"));
}

#[test]
fn ai_architecture_summary_lists_all_resolved_boundary_contracts() {
    let repo = tempfile::tempdir().unwrap();
    let root = repo.path();
    fs::create_dir(root.join("product")).unwrap();
    fs::write(
        root.join("product/plan.md"),
        concat!(
            "## Boundaries\n\n",
            "| From | To | What crosses | Contract |\n",
            "| --- | --- | --- | --- |\n",
            "| home | core | Cart | [Cart](../contracts/cart.md#totals), `contracts/orders.md` |\n",
            "| home | core | Account | contracts/account.md |\n",
            "| home | core | Event | — |\n",
        ),
    )
    .unwrap();

    let (_, facts) = collect_linked_manifest(root, &files(root), &[]);
    let summary = facts.architecture.expect("architecture summary");
    let rows = summary["boundaries"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for (row, expected) in rows.iter().zip([
        serde_json::json!(["contracts/cart.md", "contracts/orders.md"]),
        serde_json::json!(["contracts/account.md"]),
        serde_json::json!([]),
    ]) {
        assert_eq!(row["contracts"], expected);
        assert_eq!(row["contract"], expected[0]);
    }
}
