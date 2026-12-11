use pdd_lint::runner::{run_local_lint_buffered, LocalLintRequest};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

fn init_git(root: &Path) {
    for args in [
        &["init", "-q", "-b", "main"][..],
        &["add", "-A"][..],
        &["commit", "-q", "-m", "init"][..],
    ] {
        let out = Command::new("git")
            .args(args)
            .current_dir(root)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .unwrap();
        assert!(out.status.success(), "{args:?}: {out:?}");
    }
}

#[test]
fn unified_offline_runner_reports_unchecked_criteria_and_ignores_legacy_prompt_health_config() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write(
        root,
        "pdd.json",
        &json!({
            "lint": {
                "prompt_health": { "max_bytes": 100 }
            }
        })
        .to_string(),
    );
    write(
        root,
        "prompts/calc.prompt.md",
        "# Calc\n\nAdds two numbers.\n\n## Dependencies\n\nNone.\n",
    );
    write(
        root,
        "user_stories/calc.md",
        "# Calc\n\n## Acceptance criteria\n\n1. Adding 1 and 2 returns 3.\n2. Adding 2 and 2 returns 4.\n",
    );
    write(
        root,
        "tests/calc.json",
        r#"{"entry_path":"prompts/calc.prompt.md","steps":[{"id":"s1","op":"add","input":{"a":1,"b":2},"checks":{"1":[["result","/sum","=",3]]}}]}"#,
    );
    init_git(root);

    let mut out = String::new();
    let mut err = String::new();
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    let rc = run_local_lint_buffered(&req, &mut out, &mut err);
    assert_eq!(rc, 1, "out={out} err={err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let codes: Vec<&str> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|f| f["code"].as_str())
        .collect();
    assert!(
        codes.contains(&"unchecked-criteria"),
        "buffered Tier-0 runner must emit canonical unchecked-criteria: {codes:?}"
    );
    assert!(
        !codes.contains(&"story-unbound-criteria"),
        "deleted story-unbound-criteria must not fire: {codes:?}"
    );
    assert!(
        !codes.contains(&"lint-config-invalid"),
        "legacy lint.prompt_health must be ignored gracefully: {codes:?}"
    );
    assert!(
        doc["notes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n.as_str().is_some_and(|s| s.contains("lint.prompt_health"))),
        "expected deprecation note for lint.prompt_health: {doc}"
    );
}

#[test]
fn plan_missing_prompt_warns_without_unlisted_nag_or_prose_boundary_scraping() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    write(
        root,
        "product/map.md",
        "# App: map\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| api | prompts/api | API |\n| web | prompts/web | Web |\n",
    );
    write(
        root,
        "product/plan.md",
        "# App: plan\n\n## Boundaries\n| Alpha | Beta | Gamma |\n|---|---|---|\n| a | b | c |\n\n## Prompts\n\n- `prompts/api/present.prompt.md`\n- `prompts/api/missing.prompt.md`\n",
    );
    write(
        root,
        "prompts/api/present.prompt.md",
        "# Present\n\n## Dependencies\n\nNone.\n",
    );
    write(
        root,
        "prompts/web/extra.prompt.md",
        "# Extra\n\nUnlisted prompt on disk.\n\n## Dependencies\n\nNone.\n",
    );
    init_git(root);

    let mut out = String::new();
    let mut err = String::new();
    let mut req = LocalLintRequest::new(root, &[]);
    req.json = true;
    let rc = run_local_lint_buffered(&req, &mut out, &mut err);
    assert_eq!(rc, 0, "out={out} err={err}");
    let doc: Value = serde_json::from_str(&out).unwrap();
    let findings = doc["findings"].as_array().unwrap();
    let codes: Vec<&str> = findings.iter().filter_map(|f| f["code"].as_str()).collect();
    assert_eq!(
        codes,
        vec!["product-prompt-inventory-drift"],
        "expected only missing-prompt drift, got: {findings:?}"
    );
    assert!(findings[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/api/missing.prompt.md"));
    assert!(!findings[0]["message"]
        .as_str()
        .unwrap()
        .contains("prompts/web/extra.prompt.md"));
}
