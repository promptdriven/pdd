use pdd_core::discovery::preflight::{
    parse_plain_markdown_operations, plain_markdown_calls_problems, PreflightCache,
};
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

#[test]
fn preflight_refuses_operations_absent_from_the_resolved_peer() {
    let repo = tempfile::tempdir().unwrap();
    let workspace = WorkspacePolicy::unconfigured();
    let targets = [
        (
            "ledger.prompt.md",
            include_bytes!("../../../test/fixtures/prose-operations/legacy-interface.md")
                .as_slice(),
        ),
        (
            "records.prompt.md",
            include_bytes!("../../../test/fixtures/prose-operations/bullets.md").as_slice(),
        ),
        (
            "empty.prompt.md",
            include_bytes!("../../../test/fixtures/prose-operations/no-operations.md").as_slice(),
        ),
        (
            "orders.prompt.md",
            include_bytes!("../../../test/fixtures/prose-operations/headings.md").as_slice(),
        ),
    ];
    let caller_path = "caller.prompt.md";
    let mut visible = HashSet::from([caller_path.to_owned()]);
    for (path, source) in targets {
        fs::write(repo.path().join(path), source).unwrap();
        visible.insert(path.to_owned());
    }

    for (call, expected_code) in [
        ("ledger.prose_only", None),
        ("ledger.legacy_read", Some("unknown-target-operation")),
        ("records.records_query", None),
        ("records.missing_records", Some("unknown-target-operation")),
        ("records.records_qurey", Some("unknown-target-operation")),
        ("records.create_order", Some("unknown-target-operation")),
        ("empty.records_query", Some("unknown-target-operation")),
    ] {
        fs::write(
            repo.path().join(caller_path),
            format!("## Operations\n\nCalls: `{call}`\n"),
        )
        .unwrap();
        let caller = read_prompt(repo.path(), &visible, caller_path, &workspace).unwrap();
        let problems = plain_markdown_calls_problems(
            repo.path(),
            &visible,
            &caller,
            &mut PreflightCache::default(),
            &workspace,
            None,
        );
        let codes: Vec<_> = problems.iter().map(|problem| problem.code()).collect();
        assert_eq!(
            codes,
            expected_code.into_iter().collect::<Vec<_>>(),
            "{call}"
        );
    }
}
