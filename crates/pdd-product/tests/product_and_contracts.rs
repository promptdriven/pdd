//! Native tests for `pdd-product`: multi-part `product/map.md` + `product/plan.md` parsing,
//! wave DAG ordering, and `pdd contracts` / `pdd contracts sync`.

use pdd_product::documents::{compute_product_waves, parse_product_documents};
use serde_json::Value;
use std::fs;
use std::path::PathBuf;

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
