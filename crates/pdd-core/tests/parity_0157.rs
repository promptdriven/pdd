use pdd_core::discovery::{discover_project, has_acceptance, match_tests_with_root};
use pdd_core::ownership::changed_map::{analyze_changed_map, ChangedMapRequest};
use pdd_core::ownership::update_sync::{analyze_update, UpdateRequest};
use pdd_core::ownership::{header_entries, prompt_header_hash};
use pdd_core::scenario::{
    compile_scenario_text, extract_story_criteria, has_acceptance_heading, normalize_line_endings,
    numbered_story_criteria,
};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn git(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .status()
        .expect("run git");
    assert!(status.success(), "git {:?} failed", args);
}

#[test]
fn pr3768_update_flags_prompt_changed_when_code_untouched() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("prompts")).expect("mkdir");
    fs::create_dir_all(root.join("src")).expect("mkdir");

    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calc\n\nAdds two integers.\n",
    )
    .expect("write prompt");
    fs::write(
        root.join("src/calc.rs"),
        "// Prompt: prompts/calc.prompt.md\npub fn add(a: i32, b: i32) -> i32 { a + b }\n",
    )
    .expect("write code");
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "initial"]);

    // Edit ONLY the owning prompt, leave owned code file untouched.
    fs::write(
        root.join("prompts/calc.prompt.md"),
        "# Calc\n\nAdds two integers and rejects overflow.\n",
    )
    .expect("edit prompt");

    let map = analyze_changed_map(ChangedMapRequest {
        cwd: root,
        files: &[],
        from: None,
        all: false,
        branch: false,
    });
    assert!(map.ok(), "changed map failed: {:?}", map.error());
    let report = map.report().expect("report");
    assert_eq!(report.modules().len(), 1);
    assert_eq!(report.modules()[0].status(), "prompt-changed");
    assert_eq!(report.prompts()[0].status(), "prompt-changed");

    // Also verify --files scope targeting the code file directly sees prompt-changed.
    let files_arg = vec!["src/calc.rs".to_string()];
    let by_files = analyze_changed_map(ChangedMapRequest {
        cwd: root,
        files: &files_arg,
        from: None,
        all: false,
        branch: false,
    });
    assert!(
        by_files.ok(),
        "files changed map failed: {:?}",
        by_files.error()
    );
    assert_eq!(
        by_files.report().expect("report").modules()[0].status(),
        "prompt-changed"
    );

    // pdd update emits reminder for prompt-changed without failing check mode.
    let upd = analyze_update(UpdateRequest {
        cwd: root,
        files: &[],
        from: None,
        all: false,
        branch: false,
        check: true,
        write: false,
    });
    assert!(upd.ok());
    assert_eq!(upd.exit_code(), 0);
    let rep = upd.report().expect("report");
    assert_eq!(rep.reminders().len(), 1);
    assert!(rep.reminders()[0]
        .message()
        .contains("prompts/calc.prompt.md changed; regenerate or verify src/calc.rs"));
    let text = upd.format_text();
    assert!(text.contains("src/calc.rs [prompt-changed]"));
    assert!(text.contains("prompts/calc.prompt.md changed; regenerate or verify src/calc.rs"));
}

#[test]
fn pr3778_windows_crlf_and_cr_only_stories_parse_cleanly() {
    let crlf_bom = "\u{FEFF}# Login Flow\r\n\r\n## Acceptance criteria\r\n1. Valid credentials return 200.\r\n2. Wrong password returns 401.\r\n";
    let cr_only = "# Checkout\r\r## Acceptance Criteria\r- Cart totals match item sum.\r- Empty cart is refused.\r";

    assert_eq!(
        normalize_line_endings(crlf_bom),
        "# Login Flow\n\n## Acceptance criteria\n1. Valid credentials return 200.\n2. Wrong password returns 401.\n"
    );
    assert!(has_acceptance_heading(crlf_bom));
    assert!(has_acceptance(crlf_bom));
    assert!(has_acceptance_heading(cr_only));
    assert!(has_acceptance(cr_only));

    assert_eq!(
        numbered_story_criteria(Some(crlf_bom), true),
        vec![
            "Valid credentials return 200.",
            "Wrong password returns 401.",
        ]
    );
    assert_eq!(
        extract_story_criteria(Some(cr_only)),
        vec!["Cart totals match item sum.", "Empty cart is refused."]
    );

    let dir = tempdir().expect("tempdir");
    git(dir.path(), &["init", "-q", "-b", "main"]);
    fs::create_dir_all(dir.path().join("user_stories")).expect("mkdir");
    fs::write(dir.path().join("user_stories/login.md"), crlf_bom).expect("write");
    fs::write(dir.path().join("user_stories/checkout.md"), cr_only).expect("write");
    let found = discover_project(dir.path(), false).expect("discover");
    assert_eq!(found.stories().len(), 2);
    // Matches runtime-preflight.mjs::titleOf (`text.split('\n')` + `.trim()`):
    // CRLF titles trim trailing `\r`, while classic bare-CR files have no `\n` line breaks.
    assert!(found.stories()[0]
        .title()
        .is_some_and(|t| t.starts_with("Checkout\r")));
    assert_eq!(found.stories()[1].title(), Some("Login Flow"));
}

#[test]
fn pr3779_non_pdd_json_fixtures_are_not_flagged_as_orphan_stories() {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    fs::create_dir_all(root.join("user_stories")).expect("mkdir");
    fs::create_dir_all(root.join("tests")).expect("mkdir");

    fs::write(
        root.join("user_stories/ping.md"),
        "# Ping\n\n## Acceptance criteria\n1. Returns pong.\n",
    )
    .expect("write story");
    fs::write(
        root.join("tests/go_http_fixture.json"),
        r#"{"status": 200, "body": {"hello": "world"}}"#,
    )
    .expect("write go fixture");
    fs::write(
        root.join("tests/cases.json"),
        r#"{"cases": [{"id": "c1"}]}"#,
    )
    .expect("write cases");
    fs::write(
        root.join("tests/orphan_scenario.json"),
        r#"{"schema_version": "pdd.scenario.short.v1", "story_path": "user_stories/missing.md", "steps": []}"#,
    )
    .expect("write real orphan");

    let matched = match_tests_with_root(
        &["user_stories/ping.md".to_string()],
        &[
            "tests/go_http_fixture.json".to_string(),
            "tests/cases.json".to_string(),
            "tests/orphan_scenario.json".to_string(),
        ],
        Some(root),
    );
    assert_eq!(matched.orphans().len(), 1);
    assert_eq!(matched.orphans()[0].path(), "tests/orphan_scenario.json");

    let found = discover_project(root, false).expect("discover");
    assert_eq!(found.orphans().len(), 1);
    assert_eq!(found.orphans()[0].path(), "tests/orphan_scenario.json");
}

#[test]
fn pr3765_refuses_step_ref_inside_scenario_checks() {
    let story = "# Order\n\n## Acceptance criteria\n1. Order returns id.\n";
    let scenario = r#"{
  "schema_version": "pdd.scenario.short.v1",
  "story_path": "user_stories/order.md",
  "entry_path": "prompts/order.prompt.md",
  "criteria": [1],
  "steps": [
    {
      "step_id": "create",
      "operation": "create_order",
      "input": {"item": "book"},
      "checks": [[1, "result", "/id", "exists"]]
    },
    {
      "step_id": "fetch",
      "operation": "get_order",
      "input": {"id": {"$step": "create#/id"}},
      "checks": [[1, "result", "/id", "equals", {"$step": "create#/id"}]]
    }
  ]
}"#;
    let res = compile_scenario_text(
        scenario,
        "tests/order.json",
        Some("user_stories/order.md"),
        Some(story),
    );
    let compiled = res.expect("compile");
    let refusal = compiled.refusal().expect("must refuse $step inside check");
    assert_eq!(refusal.code(), "invalid-step-ref");
    assert!(refusal
        .message()
        .contains("\"$step\" resolves only in step \"input\""));

    // Object-form check with $step must also be refused.
    let obj_scenario = r#"{
  "schema_version": "pdd.scenario.short.v1",
  "story_path": "user_stories/order.md",
  "entry_path": "prompts/order.prompt.md",
  "criteria": [1],
  "steps": [
    {
      "step_id": "create",
      "operation": "create_order",
      "input": {"item": "book"},
      "checks": [[1, "result", "/id", "exists"]]
    },
    {
      "step_id": "fetch",
      "operation": "get_order",
      "input": {"id": {"$step": "create#/id"}},
      "checks": [
        {"criterion_id": 1, "target": "result", "path": "/id", "op": "equals", "value": {"$step": "create#/id"}}
      ]
    }
  ]
}"#;
    let obj_res = compile_scenario_text(
        obj_scenario,
        "tests/order.json",
        Some("user_stories/order.md"),
        Some(story),
    );
    assert_eq!(
        obj_res
            .expect("compile")
            .refusal()
            .expect("must refuse object check $step")
            .code(),
        "invalid-step-ref"
    );
}

#[test]
fn bom_preserving_prompt_header_hash_matches_js_oracle() {
    let plain = "# Prompt\n\nBody.\n";
    let with_bom = "\u{FEFF}# Prompt\n\nBody.\n";
    // BOM-preserving hash differs between BOM and non-BOM inputs (matches JS TextDecoder ignoreBOM: true).
    assert_ne!(prompt_header_hash(plain), prompt_header_hash(with_bom));
    // Header parsing still strips leading BOM so frontmatter/headers parse cleanly.
    let bom_code = "\u{FEFF}// Prompt: prompts/foo.prompt.md\nfn main() {}\n";
    let entries = header_entries(bom_code);
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].prompt(), "prompts/foo.prompt.md");
}
