//! Project discovery in plain non-Git folders: the shared root/file helper backs
//! `discover_project`, workspace policy loading and `pdd status` without changing
//! Git-tracked semantics.

use pdd_core::discovery::discover_project;
use pdd_core::status::{inspect_status, inspect_status_with_options, StatusRequest};
use pdd_core::workspace::discovery_visible_files;
use std::fs;
use std::path::Path;

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

fn project(root: &Path) {
    write(root, "prompts/app.prompt.md", "# App\n\nAdds numbers.\n");
    write(
        root,
        "user_stories/add.md",
        "# Add\n\n## Acceptance criteria\n1. Adds numbers.\n",
    );
    write(
        root,
        "tests/add.json",
        r#"{"entry_path":"prompts/app.prompt.md","steps":[]}"#,
    );
    write(
        root,
        "src/app.rs",
        "// Prompt: prompts/app.prompt.md\npub fn add() {}\n",
    );
}

#[test]
fn non_git_project_discovers_prompts_stories_and_tests() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    project(root);

    let found = discover_project(root, true).expect("discover");
    assert_eq!(found.root(), root);
    assert_eq!(
        found.visible(),
        &[
            "prompts/app.prompt.md".to_string(),
            "src/app.rs".to_string(),
            "tests/add.json".to_string(),
            "user_stories/add.md".to_string(),
        ]
    );
    assert_eq!(found.discovery_visible(), found.visible());
    assert_eq!(found.stories().len(), 1);
    assert_eq!(found.tests().len(), 1);
    assert!(found.warnings().is_empty(), "{:?}", found.warnings());
}

#[test]
fn empty_non_git_directory_discovers_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let found = discover_project(dir.path(), true).expect("discover");
    assert!(found.visible().is_empty());
    assert!(found.stories().is_empty());
    assert!(found.tests().is_empty());
    assert!(found.warnings().is_empty());
}

#[test]
fn non_git_discovery_skips_default_ignored_dirs_and_secret_paths() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    project(root);
    for hidden in [
        "node_modules/pkg/prompts/hidden.prompt.md",
        "build/prompts/hidden.prompt.md",
        "dist/prompts/hidden.prompt.md",
        "target/prompts/hidden.prompt.md",
        "prompts/.env.prompt.md",
    ] {
        write(root, hidden, "# Hidden\n");
    }
    write(root, "id_rsa", "key");

    let found = discover_project(root, true).expect("discover");
    assert!(
        !found.visible().iter().any(|p| p.contains("hidden")),
        "{:?}",
        found.visible()
    );
    assert!(!found.visible().iter().any(|p| p.contains(".env")));
    assert!(!found.visible().iter().any(|p| p == "id_rsa"));
}

#[test]
fn git_subdirectory_discovery_returns_paths_relative_to_the_caller() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let out = std::process::Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .output()
        .expect("git");
    assert!(
        out.status.success(),
        "git init: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    write(root, "toplevel.prompt.md", "# Top\n");
    write(root, "sub/prompts/app.prompt.md", "# App\n");
    let sub = root.join("sub");

    let found = discover_project(&sub, true).expect("discover from a Git subdirectory");
    assert_eq!(found.root(), sub.as_path());
    assert!(!found.visible().is_empty(), "{:?}", found.visible());
    for path in found.visible() {
        assert!(
            found.root().join(path).exists(),
            "discovery path must resolve from the base it returns: {path}"
        );
    }
    assert!(
        !found.visible().iter().any(|p| p == "toplevel.prompt.md"),
        "a subdirectory caller must not receive top-level-relative paths: {:?}",
        found.visible()
    );
}

#[test]
fn non_git_discovery_respects_gitignore_and_is_deterministically_ordered() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    write(root, ".gitignore", "ignored/\n");
    write(root, "zzz/last.txt", "z");
    write(root, "aaa/first.txt", "a");
    write(root, "mmm/mid.txt", "m");
    write(root, "ignored/nope.txt", "n");

    let (visible, discovery_visible, _policy) = discovery_visible_files(root, None, false).unwrap();
    assert_eq!(
        visible,
        vec![
            ".gitignore".to_string(),
            "aaa/first.txt".to_string(),
            "mmm/mid.txt".to_string(),
            "zzz/last.txt".to_string(),
        ]
    );
    assert_eq!(discovery_visible, visible);
}

#[test]
fn non_git_workspace_policy_missing_valid_invalid_and_ignored_config() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    project(root);

    // Missing config: unconfigured, everything allowed.
    let found = discover_project(root, true).expect("missing config");
    assert!(!found.workspace().is_configured());

    // Invalid config is a clear workspace error, not an unsafe-read error.
    write(root, "pdd-workspace.json", "{not-json");
    let err = discover_project(root, true).unwrap_err();
    assert_eq!(err.code(), "workspace-config-invalid", "{err:?}");

    // A valid policy limits discovery but not the visible file list.
    write(
        root,
        "pdd-workspace.json",
        r#"{"allowed_paths":["prompts/"]}"#,
    );
    let found = discover_project(root, true).expect("valid config");
    assert!(found.workspace().is_configured());
    assert!(found.visible().iter().any(|p| p == "tests/add.json"));
    assert!(found
        .discovery_visible()
        .iter()
        .all(|p| p.starts_with("prompts/")));

    // An ignored policy file cannot silently apply outside Git either.
    fs::write(root.join(".gitignore"), "pdd-workspace.json\n").unwrap();
    let err = discover_project(root, true).unwrap_err();
    assert_eq!(err.code(), "workspace-config-unsafe", "{err:?}");

    // A symlinked policy file stays unsafe.
    fs::remove_file(root.join(".gitignore")).unwrap();
    fs::remove_file(root.join("pdd-workspace.json")).unwrap();
    write(root, "real-policy.json", r#"{"allowed_paths":[]}"#);
    if make_symlink(
        &root.join("real-policy.json"),
        &root.join("pdd-workspace.json"),
    ) {
        let err = discover_project(root, true).unwrap_err();
        assert_eq!(err.code(), "workspace-config-unsafe", "{err:?}");
    }
}

#[test]
fn non_git_symlinked_prompt_is_not_followed() {
    let outside = tempfile::tempdir().unwrap();
    write(outside.path(), "real.prompt.md", "# Outside\n");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    project(root);
    fs::create_dir_all(root.join("prompts")).unwrap();
    if !make_symlink(
        &outside.path().join("real.prompt.md"),
        &root.join("prompts/link.prompt.md"),
    ) {
        // Not exercised on this run: Windows without symlink privilege.
        eprintln!("skipping symlinked-prompt assertions: symlinks are unavailable here");
        return;
    }
    let found = discover_project(root, true).expect("discover");
    assert!(
        !found.visible().iter().any(|p| p.contains("link.prompt")),
        "{:?}",
        found.visible()
    );
}

#[test]
fn status_works_outside_git_while_changed_mode_still_requires_git() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    project(root);

    let view = inspect_status(root, &[], false).expect("status outside Git");
    let view_json = serde_json::to_value(&view).unwrap();
    assert_eq!(view_json["counts"]["prompts"], 1);
    let changed = inspect_status(root, &[], true).expect_err("changed needs Git");
    assert_eq!(changed.0, 2);
    assert!(changed.1.contains("needs a Git repository"));
    assert!(changed.1.contains("git init"));

    // Explicit paths still resolve owners outside Git by using the discovered file list.
    let owned = inspect_status(root, &["src/app.rs".to_string()], false).expect("owned status");
    let owned_json = serde_json::to_value(&owned).unwrap();
    assert_eq!(owned_json["files"].as_array().unwrap().len(), 1);
    assert_eq!(owned_json["files"][0]["owner"], "prompts/app.prompt.md");
}

#[test]
fn status_files_mode_lists_inventory_outside_git() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    project(root);
    let view = inspect_status_with_options(StatusRequest {
        cwd: root,
        paths: &[],
        files: true,
        changed: false,
        from: None,
        branch: false,
        all: true,
        check: false,
        json: false,
    })
    .expect("status --files outside Git");
    assert_eq!(view.instruction_file(), None);
}

#[cfg(unix)]
fn make_symlink(target: &Path, link: &Path) -> bool {
    std::os::unix::fs::symlink(target, link).is_ok()
}

#[cfg(windows)]
fn make_symlink(target: &Path, link: &Path) -> bool {
    std::os::windows::fs::symlink_file(target, link).is_ok()
}

#[cfg(not(any(unix, windows)))]
fn make_symlink(_target: &Path, _link: &Path) -> bool {
    false
}
