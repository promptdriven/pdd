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

#[test]
fn lint_counts_prose_operation_table_outside_interface_and_exempts_interface_table() {
    let repo = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let root = repo.path();

    write(
        root,
        "contracts/base.md",
        &format!("# Base\n\n{}\n", "b".repeat(58_000)),
    );
    write(
        root,
        "prompts/store.prompt.md",
        &format!(
            "---\nkind: native-only\nreason: Persists immutable profile bindings.\n---\n\n# Bridge store\n\n### Track 5c immutable profile binding\n\nSee [Lease](lease.prompt.md#track-5c-signed-metadata-and-lease-transitions).\n\n| Operation | Ordered durable commits under the shared fences |\n|---|---|\n| `save_profile` | Writes binding row then epoch |\n\n{}\n",
            "Durable fence invariant.\n".repeat(260)
        ),
    );
    write(
        root,
        "prompts/lease.prompt.md",
        &format!(
            "# Lease continuity\n\n### Track 5c signed metadata and lease transitions\n\n{}\n",
            "Signed lease invariant.\n".repeat(140)
        ),
    );
    write(
        root,
        "prompts/worker.prompt.md",
        &format!(
            "# Worker\n\n## Interface\n\n| Operation | Takes | Returns |\n|---|---|---|\n| `render` | Object | Object |\n\nSee [Base](../contracts/base.md).\n\n{}\n",
            "Worker prose.\n".repeat(1_000)
        ),
    );
    write(
        root,
        "prompts/caller_prose.prompt.md",
        "# Caller prose\n\n## Operations\n\n### `render`\n\nSee [Base](../contracts/base.md) and [Store](store.prompt.md#track-5c-immutable-profile-binding).\n",
    );
    write(
        root,
        "prompts/caller_interface.prompt.md",
        "# Caller interface\n\n## Operations\n\n### `render`\n\nSee [Worker](worker.prompt.md).\n",
    );
    for args in [["init", "-q"], ["add", "."]] {
        assert!(Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }

    let prose_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(root)
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .args(["lint", "--json", "prompts/caller_prose.prompt.md"])
        .output()
        .unwrap();
    assert_eq!(prose_out.status.code(), Some(1), "{prose_out:?}");
    let prose_doc: Value = serde_json::from_slice(&prose_out.stdout).unwrap();
    let cap_findings: Vec<&Value> = prose_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "referenced-contract-cap-exceeded")
        .collect();
    assert_eq!(cap_findings.len(), 1, "{prose_doc:#}");
    let msg = cap_findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("prompts/store.prompt.md"), "{msg}");
    assert!(msg.contains("prompts/lease.prompt.md"), "{msg}");

    let iface_out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .current_dir(root)
        .env("HOME", home.path())
        .env("PDD_STATE_DIR", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .args(["lint", "--json", "prompts/caller_interface.prompt.md"])
        .output()
        .unwrap();
    assert_eq!(iface_out.status.code(), Some(0), "{iface_out:?}");
    let iface_doc: Value = serde_json::from_slice(&iface_out.stdout).unwrap();
    let iface_cap_findings: Vec<&Value> = iface_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "referenced-contract-cap-exceeded")
        .collect();
    assert!(iface_cap_findings.is_empty(), "{iface_doc:#}");
}
