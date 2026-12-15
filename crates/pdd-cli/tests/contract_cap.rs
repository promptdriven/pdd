#[path = "parity/mock_lint.rs"]
mod mock_lint;

use serde_json::Value;
use std::{fs, path::Path, process::Command};

fn write(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

#[test]
fn over_budget_test_is_refused_by_preview_and_check_before_auth() {
    let repo = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let root = repo.path();
    write(
        root,
        "user_stories/read.md",
        "# Read\n\n## Acceptance criteria\n\n1. Reading returns true.\n",
    );
    write(
        root,
        "tests/read.json",
        r#"{"entry_path":"prompts/read.prompt.md","steps":[{"id":"read","op":"read","input":{},"checks":{"1":[["result","/ok","=",true]]}}]}"#,
    );
    write(root, "prompts/read.prompt.md", "# Read\n\n## Operations\n\n### `read`\nReturn ok.\n\n## Dependencies\n\n[Terms](../contracts/terms.md)\n");
    write(
        root,
        "contracts/terms.md",
        &format!("# Terms\n\n{}", "é".repeat(33_000)),
    );
    for args in [["init", "-q"], ["add", "."]] {
        assert!(Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    for args in [&["test", "--files", "--json"][..], &["test", "--json"][..]] {
        let result = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .current_dir(root)
            .env("HOME", home.path())
            .env("PDD_STATE_DIR", home.path())
            .envs(mock_lint::HOSTED_TEST_ENV)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(4), "{result:?}");
        let json: Value = serde_json::from_slice(&result.stdout).unwrap();
        let reason = if args.contains(&"--files") {
            assert_eq!(json["files"].as_array().unwrap().len(), 0);
            &json["rows"][0]["refusals"][0]
        } else if json["reason"]["code"].is_string() {
            &json["reason"]
        } else {
            &json["rows"][0]["refusals"][0]
        };
        assert_eq!(reason["code"], "referenced-contract-cap-exceeded");
    }
}
