use pdd_infra::subprocess::{install_sigpipe_ignore, write_stdout_epipe_safe};
use pdd_infra::test_paths::{
    is_candidate_scenario_json_path, is_pdd_scenario_document, is_pdd_scenario_json_file,
    looks_like_pdd_scenario_text, DEFAULT_SCENARIO_SNIFF_BYTES,
};
use serde_json::json;
use std::fs;
use tempfile::tempdir;

#[test]
fn pr3779_unified_scenario_json_path_and_document_classification() {
    // Non-scenario filenames and fixture subdirectories are rejected.
    assert!(!is_candidate_scenario_json_path("tests/cases.json", false));
    assert!(!is_candidate_scenario_json_path(
        "tests/login.cases.json",
        false
    ));
    assert!(!is_candidate_scenario_json_path(
        "tests/login-cases.json",
        false
    ));
    assert!(!is_candidate_scenario_json_path(
        "tests/app-map.json",
        false
    ));
    assert!(!is_candidate_scenario_json_path("tests/pdd.json", false));
    assert!(!is_candidate_scenario_json_path(
        "tests/fixtures/user.json",
        false
    ));
    assert!(!is_candidate_scenario_json_path(
        "tests/testdata/sample.json",
        false
    ));
    assert!(!is_candidate_scenario_json_path(
        "__tests__/login.json",
        false
    ));
    assert!(is_candidate_scenario_json_path(
        "__tests__/login.json",
        true
    ));
    assert!(is_candidate_scenario_json_path("tests/login.json", false));
    assert!(is_candidate_scenario_json_path(
        "pkg/test/checkout.JSON",
        false
    ));

    // Document classification: non-PDD JSON fixtures return false; PDD scenarios return true.
    assert!(!is_pdd_scenario_document(&json!({"users": [{"id": 1}]})));
    assert!(!is_pdd_scenario_document(
        &json!({"cases": [{"name": "a"}]})
    ));
    assert!(!is_pdd_scenario_document(&json!({
        "schema_version": "pdd.native-cases.v1",
        "cases": []
    })));
    assert!(!is_pdd_scenario_document(&json!({
        "schema_version": "prompt-runtime.app-map.v1",
        "routes": []
    })));
    assert!(!is_pdd_scenario_document(&json!({
        "schema_version": "other.tool.v1",
        "story_path": "user_stories/x.md"
    })));
    assert!(is_pdd_scenario_document(&json!({
        "schema_version": "prompt-runtime.program-scenario.v1",
        "steps": []
    })));
    assert!(is_pdd_scenario_document(&json!({
        "schema_version": "pdd.scenario.short.v1",
        "steps": []
    })));
    assert!(is_pdd_scenario_document(&json!({
        "story_path": "user_stories/login.md",
        "steps": [{"step_id": "s1"}]
    })));

    // Truncated / malformed JSON fallback text sniffing.
    assert!(looks_like_pdd_scenario_text(
        r#"{"schema_version": "pdd.scenario.short.v1", "steps": ["#
    ));
    assert!(!looks_like_pdd_scenario_text(
        r#"{"schema_version": "pdd.native-cases.v1", "story_path": "user_stories/a.md""#
    ));
    assert!(!looks_like_pdd_scenario_text(
        r#"{"users": [{"name": "alice""#
    ));

    // Disk sniffing via is_pdd_scenario_json_file.
    let dir = tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("tests")).expect("mkdir");
    fs::write(
        dir.path().join("tests/fixture_payload.json"),
        r#"{"items": [1, 2, 3]}"#,
    )
    .expect("write");
    fs::write(
        dir.path().join("tests/real_story.json"),
        r#"{"schema_version": "pdd.scenario.short.v1", "story_path": "user_stories/real_story.md", "steps": []}"#,
    )
    .expect("write");

    assert!(!is_pdd_scenario_json_file(
        dir.path(),
        "tests/fixture_payload.json",
        DEFAULT_SCENARIO_SNIFF_BYTES
    ));
    assert!(is_pdd_scenario_json_file(
        dir.path(),
        "tests/real_story.json",
        DEFAULT_SCENARIO_SNIFF_BYTES
    ));
}

#[test]
fn sigpipe_ignore_and_epipe_safe_write_do_not_panic() {
    install_sigpipe_ignore();
    let _ = write_stdout_epipe_safe("");
}
