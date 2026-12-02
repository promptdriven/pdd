use pdd_core::discovery::project_files::inspect_project_files_with_fixtures;
use std::fs;
use std::process::Command;
use tempfile::TempDir;

fn git(dir: &std::path::Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .output()
        .expect("git failed");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn inspect_project_files_with_fixtures_toggles_fixture_discovery() {
    let td = TempDir::new().unwrap();
    let root = td.path();
    git(root, &["init", "-q"]);
    git(root, &["config", "user.email", "test@example.com"]);
    git(root, &["config", "user.name", "Test"]);

    fs::create_dir_all(root.join("test/fixtures/demo/user_stories")).unwrap();
    fs::create_dir_all(root.join("test/fixtures/demo/tests")).unwrap();
    fs::write(
        root.join("test/fixtures/demo/user_stories/greet.md"),
        "# Greet\n\n## Acceptance criteria\n- AC1: greets\n",
    )
    .unwrap();
    fs::write(
        root.join("test/fixtures/demo/tests/greet.json"),
        r#"{"story_path":"user_stories/greet.md","steps":[]}"#,
    )
    .unwrap();
    git(root, &["add", "."]);

    let excluded = inspect_project_files_with_fixtures(root, true).unwrap();
    assert!(excluded.tests().is_empty());

    let included = inspect_project_files_with_fixtures(root, false).unwrap();
    assert_eq!(included.tests().len(), 1);
    assert_eq!(
        included.tests()[0].path(),
        "test/fixtures/demo/tests/greet.json"
    );
}
