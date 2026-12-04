use pdd_core::discovery::preflight::parse_plain_markdown_operations;
use pdd_core::discovery::read_prompt;
use pdd_core::workspace::WorkspacePolicy;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;

#[test]
fn prose_operations_match_the_hosted_parser() {
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test/fixtures/prose-operations");
    let expected: BTreeMap<String, BTreeSet<String>> =
        serde_json::from_slice(&fs::read(fixtures.join("expected.json")).unwrap()).unwrap();
    let repo = tempfile::tempdir().unwrap();
    let mut mismatches = Vec::new();

    for (fixture, operations) in expected {
        let path = format!("{fixture}.prompt.md");
        let source = fs::read(fixtures.join(&fixture)).unwrap();
        fs::write(repo.path().join(&path), source).unwrap();
        let prompt = read_prompt(
            repo.path(),
            &HashSet::from([path.clone()]),
            &path,
            &WorkspacePolicy::unconfigured(),
        )
        .unwrap();
        let found = parse_plain_markdown_operations(&prompt);
        if found != operations {
            mismatches.push(format!("{fixture}: expected {operations:?}, got {found:?}"));
        }
    }

    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}
