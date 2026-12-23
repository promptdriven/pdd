//! Advisory `ui-missing-fresh-open` lint tests: root UI screens tested only with pre-seeded
//! state warn, fresh-open `render` steps pass, child UI screens are exempt, and `--diff` keeps
//! full-repo awareness of parent UI screens and sibling fresh-open Story tests.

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

fn new_repo() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    git(dir.path(), &["init", "-q", "-b", "main"]);
    dir
}

fn lint(root: &Path, words: &[String], diff: Option<Option<&str>>) -> (i32, Value) {
    let mut out = String::new();
    let mut err = String::new();
    let rc = run_local_lint_buffered(
        &LocalLintRequest {
            cwd: root,
            words,
            json: true,
            diff,
            base_ref: None,
            include_svg: true,
        },
        &mut out,
        &mut err,
    );
    (rc, serde_json::from_str(&out).expect("json"))
}

fn found(doc: &Value, code: &str) -> Vec<String> {
    let mut list: Vec<String> = doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == code)
        .map(|f| f["path"].as_str().unwrap().to_string())
        .collect();
    list.sort();
    list
}

const VALID_SVG: &str =
    "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 390 844\" width=\"390\" height=\"844\"><text x=\"16\" y=\"40\">Start</text></svg>\n";

#[test]
fn root_ui_screen_warns_when_seeded_only_and_passes_with_fresh_open_render() {
    let dir = new_repo();
    let root = dir.path();
    write(
        root,
        "prompts/home.prompt.md",
        "# Home screen\n\nShows the home screen.\n\n## Appearance\n\nFidelity: Relational\n\n![Home](views/home.ui.svg)\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Sign in | `button#sign-in` | `click` | `state.signed_in` | — |\n",
    );
    write(root, "prompts/views/home.ui.svg", VALID_SVG);
    write(
        root,
        "user_stories/home.md",
        "# Home\n\nAs a shopper, I want to open the home screen, so that I see my orders.\n\n## Acceptance criteria\n\n1. **open-home** Opening shows the home screen.\n",
    );
    write(
        root,
        "tests/home.json",
        r#"{
  "entry_path": "prompts/home.prompt.md",
  "steps": [
    {
      "id": "seeded-open",
      "op": "render",
      "input": {"state": {"session_id": "sess-1"}},
      "checks": {"open-home": [["html_exists", "button#sign-in"]]}
    }
  ]
}
"#,
    );

    let (rc, doc) = lint(root, &[], None);
    assert_eq!(rc, 0, "advisory warning only: {doc}");
    assert_eq!(
        found(&doc, "ui-missing-fresh-open"),
        vec!["prompts/home.prompt.md"],
        "{doc}"
    );

    write(
        root,
        "tests/unpaired.json",
        r#"{"entry_path":"prompts/home.prompt.md","steps":[{"id":"open","op":"render","input":{"state":{}}}]}"#,
    );
    let (_, doc) = lint(root, &[], None);
    assert_eq!(
        found(&doc, "ui-missing-fresh-open"),
        vec!["prompts/home.prompt.md"],
        "{doc}"
    );
    fs::remove_file(root.join("tests/unpaired.json")).unwrap();

    // Adding a sibling test file with a fresh-open render clears the warning.
    write(
        root,
        "tests/home.fresh.json",
        r#"{
  "entry_path": "prompts/home.prompt.md",
  "steps": [
    {
      "id": "fresh-open",
      "op": "render",
      "patch": {"state": {}},
      "checks": {"open-home": [["html_exists", "button#sign-in"]]}
    }
  ]
}
"#,
    );
    let (rc, doc) = lint(root, &[], None);
    assert_eq!(rc, 0, "{doc}");
    assert!(
        found(&doc, "ui-missing-fresh-open").is_empty(),
        "sibling fresh-open test must clear ui-missing-fresh-open: {doc}"
    );

    // Even under --diff touching only the seeded test file, sibling fresh-open test prevents false warning.
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);
    write(
        root,
        "tests/home.json",
        r#"{
  "entry_path": "prompts/home.prompt.md",
  "steps": [
    {
      "id": "seeded-open-v2",
      "op": "render",
      "input": {"state": {"session_id": "sess-2"}},
      "checks": {"open-home": [["html_exists", "button#sign-in"]]}
    }
  ]
}
"#,
    );
    let (rc, doc) = lint(root, &[], Some(Some("main")));
    assert_eq!(rc, 0, "{doc}");
    assert!(
        found(&doc, "ui-missing-fresh-open").is_empty(),
        "--diff must see sibling fresh-open test across the repo: {doc}"
    );
}

#[test]
fn child_ui_screen_is_exempt_while_native_only_link_never_demotes_root_screen() {
    let dir = new_repo();
    let root = dir.path();
    write(
        root,
        "prompts/shell.prompt.md",
        "---\nkind: native-only\nreason: Browser PWA shell.\n---\n# PWA Shell\n\n## Dependencies\n\n- [Home](home.prompt.md)\n",
    );
    write(
        root,
        "prompts/home.prompt.md",
        "# Home screen\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Open | `button#open` | `click` | `state.selected` | — |\n\n## Dependencies\n\n- [Detail](detail.prompt.md)\n",
    );
    write(
        root,
        "prompts/detail.prompt.md",
        "# Detail screen\n\n## Appearance\n\nFidelity: Relational\n\n![Detail](views/detail.ui.svg)\n",
    );
    write(root, "prompts/views/detail.ui.svg", VALID_SVG);
    write(
        root,
        "user_stories/home.md",
        "# Home\n\nAs a shopper, I want to open home, so that I see items.\n\n## Acceptance criteria\n\n1. **open-home** Shows open button.\n",
    );
    write(
        root,
        "tests/home.json",
        r#"{
  "entry_path": "prompts/home.prompt.md",
  "steps": [
    {
      "id": "seeded",
      "op": "render",
      "input": {"state": {"user": "maya"}},
      "checks": {"open-home": [["html_exists", "button#open"]]}
    }
  ]
}
"#,
    );
    write(
        root,
        "user_stories/detail.md",
        "# Detail\n\nAs a shopper, I want to view detail, so that I inspect an item.\n\n## Acceptance criteria\n\n1. **open-detail** Shows detail.\n",
    );
    write(
        root,
        "tests/detail.json",
        r#"{
  "entry_path": "prompts/detail.prompt.md",
  "steps": [
    {
      "id": "seeded-detail",
      "op": "render",
      "input": {"state": {"item_id": "item-1"}},
      "checks": {"open-detail": [["result", "/state/item_id", "=", "item-1"]]}
    }
  ]
}
"#,
    );

    let (rc, doc) = lint(root, &[], None);
    assert_eq!(rc, 0, "{doc}");
    assert_eq!(
        found(&doc, "ui-missing-fresh-open"),
        vec!["prompts/home.prompt.md"],
        "only root UI screen home.prompt.md should warn (child detail.prompt.md exempt; native-only shell must not demote home): {doc}"
    );

    // Targeting the child screen directly must also stay silent.
    let (rc, doc) = lint(root, &["prompts/detail.prompt.md".to_string()], None);
    assert_eq!(rc, 0, "{doc}");
    assert!(
        found(&doc, "ui-missing-fresh-open").is_empty(),
        "targeting child UI screen directly must not false-warn: {doc}"
    );
}

#[test]
fn untested_ui_screen_and_step_level_entry_path_behave_accurately() {
    let dir = new_repo();
    let root = dir.path();
    write(
        root,
        "prompts/untested.prompt.md",
        "# Untested screen\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Go | `button#go` | `click` | `state.go` | — |\n",
    );
    write(
        root,
        "prompts/backend.prompt.md",
        "# Backend\n\nCreates items.\n",
    );
    write(
        root,
        "prompts/portal.prompt.md",
        "# Portal screen\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Go | `button#go` | `click` | `state.go` | — |\n",
    );
    write(
        root,
        "user_stories/journey.md",
        "# Journey\n\nAs a shopper, I want a flow, so that orders work.\n\n## Acceptance criteria\n\n1. **flow** Portal opens.\n",
    );
    write(
        root,
        "tests/journey.json",
        r#"{
  "entry_path": "prompts/backend.prompt.md",
  "steps": [
    {
      "id": "open-portal-seeded",
      "entry_path": "prompts/portal.prompt.md",
      "op": "render",
      "input": {"state": {"token": "abc"}},
      "checks": {"flow": [["html_exists", "button#go"]]}
    }
  ]
}
"#,
    );

    let (rc, doc) = lint(root, &[], None);
    assert_eq!(rc, 0, "{doc}");
    assert_eq!(
        found(&doc, "ui-missing-fresh-open"),
        vec!["prompts/portal.prompt.md"],
        "step-level entry_path should catch portal.prompt.md while untested.prompt.md stays quiet: {doc}"
    );
}
