use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(root)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn write(root: &Path, rel: &str, text: &str) {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

const CONTRACT: &str = "# Orders\n\n## Records\n\n### Order\nWriter: server.\n\n| Field | Type | Req | Rules |\n|---|---|---|---|\n| id | text | yes | |\n\n## Messages\n\n#### Order view\nThe phone gets this back.\n\n```\n### Ghost\n```\n";

fn prompt(link: &str) -> String {
    format!("# Server\n\nKeep orders.\n\n## Dependencies\n\n- [Orders]({link})\n")
}

fn repo() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(root, "contracts/orders.md", CONTRACT);
    write(
        root,
        "prompts/h2.prompt.md",
        &prompt("../contracts/orders.md#records"),
    );
    write(
        root,
        "prompts/h3.prompt.md",
        &prompt("../contracts/orders.md#order"),
    );
    write(
        root,
        "prompts/h4.prompt.md",
        &prompt("../contracts/orders.md#order-view"),
    );
    write(
        root,
        "prompts/h1.prompt.md",
        &prompt("../contracts/orders.md#orders"),
    );
    write(
        root,
        "prompts/whole.prompt.md",
        &prompt("../contracts/orders.md"),
    );
    dir
}

fn lint(root: &Path, diff: Option<Option<&str>>) -> (i32, Value, String) {
    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words: &[],
            json: true,
            diff,
            base_ref: None,
            run_commands: false,
            trust_working_tree: false,
            include_svg: true,
            include_upstream: false,
        },
        &mut out,
        &mut err,
    );
    (rc, serde_json::from_str(&out).expect("json"), out)
}

fn anchor_findings(doc: &Value) -> Vec<(String, u64)> {
    doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "contract-anchor-missing")
        .map(|f| {
            (
                f["path"].as_str().unwrap().to_string(),
                f["line"].as_u64().unwrap(),
            )
        })
        .collect()
}

#[test]
fn h1_h2_h3_and_h4_section_links_pass() {
    let dir = repo();
    let (rc, doc, _) = lint(dir.path(), None);
    assert_eq!(rc, 0, "{doc}");
    assert!(anchor_findings(&doc).is_empty(), "{doc}");
}

#[test]
fn missing_anchor_fails_at_the_link_line() {
    let dir = repo();
    let root = dir.path();
    write(
        root,
        "prompts/bad.prompt.md",
        "# Bad\n\nKeep orders.\n\n## Dependencies\n\n- [Orders](../contracts/orders.md#order)\n- [Typo](../contracts/orders.md#orderz) and [ghost](../contracts/orders.md#ghost)\n",
    );
    let (rc, doc, first) = lint(root, None);
    assert_eq!(rc, 1, "{doc}");
    assert_eq!(
        anchor_findings(&doc),
        vec![
            ("prompts/bad.prompt.md".to_string(), 8),
            ("prompts/bad.prompt.md".to_string(), 8),
        ],
        "{doc}"
    );
    let problems = doc["problems"].to_string();
    assert!(
        problems.contains("contracts/orders.md#orderz"),
        "{problems}"
    );
    assert!(problems.contains("contracts/orders.md#ghost"), "{problems}");
    // Facts are deterministic: the same files give the same bytes.
    let (_, _, second) = lint(root, None);
    assert_eq!(first, second);
}

#[test]
fn diff_pulls_in_prompts_that_link_a_renamed_or_removed_heading() {
    let dir = repo();
    let root = dir.path();
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);

    // Rename `### Order` and remove `## Records`; prompts stay unchanged.
    let changed = CONTRACT
        .replace("## Records\n", "## Saved\n")
        .replace("### Order\n", "### Purchase\n");
    write(root, "contracts/orders.md", &changed);
    let (rc, doc, _) = lint(root, Some(Some("main")));
    assert_eq!(rc, 1, "{doc}");
    let mut found = anchor_findings(&doc);
    found.sort();
    assert_eq!(
        found,
        vec![
            ("prompts/h2.prompt.md".to_string(), 7),
            ("prompts/h3.prompt.md".to_string(), 7),
        ],
        "{doc}"
    );

    // A contract edit that keeps every linked heading reports nothing.
    write(
        root,
        "contracts/orders.md",
        &format!("{CONTRACT}\n## Notes\nMore text.\n"),
    );
    let (rc, doc, _) = lint(root, Some(Some("main")));
    assert_eq!(rc, 0, "{doc}");
    assert!(anchor_findings(&doc).is_empty(), "{doc}");
}
