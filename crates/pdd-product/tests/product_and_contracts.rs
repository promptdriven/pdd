//! Native tests for `pdd-product`: multi-part `product/map.md` + `product/plan.md` parsing,
//! wave DAG ordering, and `pdd contracts` / `pdd contracts sync`.

use pdd_product::contracts::{discover_contracts, run_contracts};
use pdd_product::documents::{
    compute_product_waves, parse_product_documents, parse_product_world_writers,
};
use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use tempfile::tempdir;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn parse_real_product_status_fixture_and_compute_waves() {
    let raw = fs::read_to_string(repo_root().join("test/runtime/product-status.json")).unwrap();
    let doc: Value = serde_json::from_str(&raw).unwrap();
    let files = doc["initial_world"]["files"].as_object().unwrap();
    let map_text = files["/project/product/map.md"]["content"]
        .as_str()
        .unwrap();
    let plan_text = files["/project/product/plan.md"]["content"]
        .as_str()
        .unwrap();

    let parsed = parse_product_documents(map_text, plan_text).expect("parse product docs");
    assert!(!parsed.product.parts.is_empty());
    assert!(!parsed.product.stories.is_empty());
    assert!(!parsed.product.runs.is_empty());

    let waves = compute_product_waves(&parsed.product.runs);
    assert!(!waves.is_empty());
    let total_runs: usize = waves.iter().map(|w| w.runs.len()).sum();
    assert_eq!(total_runs, parsed.product.runs.len());
}

#[test]
fn parse_world_writers_and_contracts_discovery_and_sync() {
    let world_md = "# World\n\n## Shared keys\n\n| Key | Writer |\n| --- | --- |\n| orders | server/orders |\n| menu | admin/catalog |\n";
    let writers = parse_product_world_writers(world_md).unwrap();
    assert_eq!(writers.len(), 2);
    assert_eq!(writers[0].key, "orders");
    assert_eq!(writers[0].writer, "server/orders");

    let conflict_md = "| Key | Writer |\n| --- | --- |\n| orders | server |\n| orders | client |\n";
    assert!(parse_product_world_writers(conflict_md)
        .unwrap_err()
        .contains("has two writers"));

    let tmp = tempdir().unwrap();
    fs::create_dir_all(tmp.path().join("contracts")).unwrap();
    fs::create_dir_all(tmp.path().join("prompts")).unwrap();
    fs::write(
        tmp.path().join("contracts/order.md"),
        "# Order Contract\n\n### order\n\n```json\n{\"type\":\"object\",\"properties\":{\"id\":{\"type\":\"string\"},\"total\":{\"type\":\"number\"}}}\n```\n",
    )
    .unwrap();
    fs::write(
        tmp.path().join("prompts/checkout.prompt.md"),
        "# Checkout\n\nUses [order](../contracts/order.md).\n",
    )
    .unwrap();

    let contracts = discover_contracts(tmp.path());
    assert_eq!(contracts.len(), 1);
    assert_eq!(contracts[0].id, "contracts/order.md#order");

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_contracts(tmp.path(), false, false, &mut out, &mut err);
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    assert!(!String::from_utf8_lossy(&out).is_empty());

    let mut sync_out = Vec::new();
    let mut sync_err = Vec::new();
    let sync_code = run_contracts(tmp.path(), true, false, &mut sync_out, &mut sync_err);
    assert_eq!(sync_code, 0);
    assert!(
        String::from_utf8_lossy(&sync_out).contains("Preview: 0 files."),
        "stdout={}",
        String::from_utf8_lossy(&sync_out)
    );

    // Inline contract copy in prompt triggers `Preview: 1 files. Use --write to apply.`
    fs::write(
        tmp.path().join("prompts/linked.prompt.md"),
        "# Linked\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"entries\":[{\"operation\":\"get\",\"result_schema\":{\"type\":\"object\",\"properties\":{\"id\":{\"type\":\"string\"},\"total\":{\"type\":\"number\"}}}}]}\n```\n</details>\n",
    )
    .unwrap();
    let mut sync_one_out = Vec::new();
    let mut sync_one_err = Vec::new();
    assert_eq!(
        run_contracts(
            tmp.path(),
            true,
            false,
            &mut sync_one_out,
            &mut sync_one_err
        ),
        0
    );
    let preview_txt = String::from_utf8_lossy(&sync_one_out);
    assert!(
        preview_txt.contains("Preview: 1 files. Use --write to apply."),
        "expected exact 0.1.54 pluralization, got: {preview_txt}"
    );
}

#[test]
fn native_product_ports_delegates_saved_evidence_reader_hook() {
    use pdd_product::tracker::github_state::{
        NativeProductPorts, ProductPorts, SavedStoryEvidenceReply, SavedStoryEvidenceRow,
    };
    use std::collections::BTreeMap;
    use std::path::Path;

    let mut env = BTreeMap::new();
    env.insert(
        "PDD_RUNTIME_URL".to_string(),
        "invalid-reader-must-not-resolve-runtime".to_string(),
    );
    let ports =
        NativeProductPorts::new(env).with_saved_evidence_reader(Box::new(|root, comp, env| {
            assert_eq!(
                env.get("PDD_RUNTIME_URL").map(String::as_str),
                Some("invalid-reader-must-not-resolve-runtime")
            );
            assert_eq!(comp, Some(root));
            Ok(SavedStoryEvidenceReply {
                stories: vec![SavedStoryEvidenceRow {
                    story: "user_stories/S01-saved.md".to_string(),
                    pass: true,
                    current: true,
                    remote: false,
                    result: "✓".to_string(),
                    at: 2000,
                }],
                warnings: vec![],
            })
        }));
    let reply = ports
        .saved_story_evidence(Path::new("/project"), Some(Path::new("/project")))
        .unwrap();
    assert_eq!(reply.stories.len(), 1);
    assert!(reply.stories[0].pass && reply.stories[0].current);
}
