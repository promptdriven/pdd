//! Cross-crate compatibility checks for the current `pdd-bindings.json`
//! consumers. They run on the pre-migration code and must keep passing after
//! the shared reader replaces the duplicated parsers.

use pdd_core::graph::facts::extract_bound_modules;
use pdd_core::ownership::changed_map::{analyze_changed_map, ChangedMapRequest};
use pdd_core::ownership::find_owners;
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
    assert!(status.success(), "git {args:?} failed");
}

fn repo(files: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempdir().expect("tempdir");
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    for (path, content) in files {
        let full = root.join(path);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(full, content).expect("write");
    }
    git(root, &["add", "."]);
    git(root, &["commit", "-q", "-m", "initial"]);
    dir
}

const DUPLICATE_AND_PLANNED: &str = r#"{"schema_version":"pdd.bindings.v1","modules":[
    {"module":"src/shared.mjs","prompt":"prompts/a.prompt.md"},
    {"module":"src/shared.mjs","prompt":"prompts/b.prompt.md"},
    {"module":"src/planned.mjs","reason":"planned","port_attempt":"none"}
]}"#;

#[test]
fn find_owners_keeps_document_order_dedupes_and_notes_planned_entries() {
    let dir = repo(&[
        ("pdd-bindings.json", DUPLICATE_AND_PLANNED),
        ("prompts/a.prompt.md", "# A\n"),
        ("prompts/b.prompt.md", "# B\n"),
        ("src/shared.mjs", "export {};\n"),
        ("src/planned.mjs", "export {};\n"),
    ]);
    let paths = vec!["src/shared.mjs".to_string(), "src/planned.mjs".to_string()];
    let report = find_owners(dir.path(), &paths, None);
    let shared = &report.files()[0];
    assert_eq!(
        shared.owners(),
        ["prompts/a.prompt.md", "prompts/b.prompt.md"]
    );
    assert_eq!(shared.owner(), Some("prompts/a.prompt.md"));
    assert_eq!(shared.source(), Some("binding"));
    assert!(shared.is_certain());

    let planned = &report.files()[1];
    assert!(planned.owners().is_empty());
    assert_eq!(planned.source(), Some("binding"));
    assert!(planned.is_certain());
    assert!(
        planned.note().contains("declares it with no prompt"),
        "{}",
        planned.note()
    );
}

#[test]
fn find_owners_marks_unowned_rows_uncertain_for_bad_manifests() {
    for manifest in [
        "{not-json".to_string(),
        r#"{"schema_version":"pdd.bindings.v2","modules":[]}"#.to_string(),
        r#"{"schema_version":"pdd.bindings.v1"}"#.to_string(),
    ] {
        let dir = repo(&[
            ("pdd-bindings.json", &manifest),
            ("src/a.mjs", "export {};\n"),
        ]);
        let report = find_owners(dir.path(), &["src/a.mjs".to_string()], None);
        let row = &report.files()[0];
        assert!(!row.is_certain(), "{manifest}");
        assert_eq!(
            row.note(),
            "pdd-bindings.json could not be read, so a binding may be missing",
            "{manifest}"
        );
    }
}

#[test]
fn changed_map_fails_closed_on_bad_manifests_and_planned_modules() {
    for manifest in [
        "{not-json".to_string(),
        r#"{"schema_version":"pdd.bindings.v2","modules":[]}"#.to_string(),
        r#"{"schema_version":"pdd.bindings.v1"}"#.to_string(),
    ] {
        let dir = repo(&[
            ("pdd-bindings.json", &manifest),
            ("src/a.mjs", "export {};\n"),
        ]);
        let result = analyze_changed_map(ChangedMapRequest {
            cwd: dir.path(),
            files: &[],
            from: None,
            all: false,
            branch: false,
        });
        assert!(!result.ok(), "{manifest}");
        assert_eq!(result.exit_code(), 2, "{manifest}");
    }

    let dir = repo(&[
        (
            "pdd-bindings.json",
            r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"src/planned.mjs","reason":"planned","port_attempt":"none"}]}"#,
        ),
        ("src/planned.mjs", "export {};\n"),
    ]);
    let result = analyze_changed_map(ChangedMapRequest {
        cwd: dir.path(),
        files: &[],
        from: None,
        all: true,
        branch: false,
    });
    assert!(!result.ok());
    assert_eq!(result.exit_code(), 1);
    assert!(
        result.error().unwrap_or_default().contains(
            "Owning prompt path is invalid or missing in pdd-bindings.json for src/planned.mjs"
        ),
        "{:?}",
        result.error()
    );
}

#[test]
fn changed_map_accepts_a_valid_binding() {
    let dir = repo(&[
        (
            "pdd-bindings.json",
            r#"{"schema_version":"pdd.bindings.v1","modules":[{"module":"src/a.mjs","prompt":"prompts/a.prompt.md"}]}"#,
        ),
        ("prompts/a.prompt.md", "# A\n"),
        ("src/a.mjs", "export {};\n"),
    ]);
    let result = analyze_changed_map(ChangedMapRequest {
        cwd: dir.path(),
        files: &[],
        from: None,
        all: true,
        branch: false,
    });
    assert!(result.ok(), "{:?}", result.error());
    assert_eq!(result.exit_code(), 0);
}

#[test]
fn graph_facts_normalise_dot_slash_and_drop_invalid_paths() {
    let raw = r#"{"schema_version":"pdd.bindings.v1","modules":[
        {"module":"./src/a.mjs","prompt":"./prompts/a.prompt.md"},
        {"module":"src/b.mjs"},
        {"module":"/absolute.mjs","prompt":"prompts/a.prompt.md"},
        {"module":"src/c.mjs","prompt":"../outside.prompt.md"}
    ]}"#;
    let entries = extract_bound_modules(Some(raw));
    let rows: Vec<(&str, &str)> = entries.iter().map(|e| (e.module(), e.prompt())).collect();
    assert_eq!(
        rows,
        [
            ("src/a.mjs", "prompts/a.prompt.md"),
            ("src/b.mjs", ""),
            ("src/c.mjs", ""),
        ]
    );

    // Tolerant callers see malformed or unsupported manifests as no bindings.
    for raw in [
        None,
        Some(""),
        Some("{not-json"),
        Some(r#"{"schema_version":"pdd.bindings.v2","modules":[]}"#),
        Some(r#"{"schema_version":"pdd.bindings.v1"}"#),
    ] {
        assert!(extract_bound_modules(raw).is_empty(), "{raw:?}");
    }
}
