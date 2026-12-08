//! Commit-pinned real-binary CLI regression tests for promptdriven/pdd #3827:
//! 1. Single-part `--focused` diff with `host-e2e` recipe exits 0 (`Proved`).
//! 2. Multi-part and mapped+unattributed `--focused` diffs without executing an
//!    explicit cross-part recipe exit 3 (`[multi-part-integration-not-executed]`).
//! 3. Newly introduced `verify/**` files and dedicated repo-relative harness
//!    scripts referenced by `verify.paths[].run` avoid uncovered-production
//!    diagnostics, while an unmapped production file control still exits 3.

use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;

const PDD_BIN: &str = env!("CARGO_BIN_EXE_pdd");

fn git(root: &Path, args: &[&str]) -> String {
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
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

fn write_file(root: &Path, rel: &str, body: &str) {
    let path = root.join(rel);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
}

fn commit_all(root: &Path, msg: &str) -> String {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", msg]);
    git(root, &["rev-parse", "HEAD"])
}

fn run_pdd_prove(root: &Path, args: &[&str]) -> (i32, Value, String, String) {
    let out = Command::new(PDD_BIN)
        .args(args)
        .current_dir(root)
        .output()
        .expect("run pdd prove");
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let doc: Value = serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!("expected JSON receipt (exit={code}): {e}\nstdout={stdout}\nstderr={stderr}")
    });
    (code, doc, stdout, stderr)
}

fn reasons(doc: &Value) -> Vec<String> {
    doc["notProvedReasons"]
        .as_array()
        .expect("notProvedReasons")
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_string())
        .collect()
}

fn init_three_part_repo(root: &Path, verify: Value) -> String {
    git(root, &["init", "-q", "-b", "main"]);
    write_file(
        root,
        "product/map.md",
        "# Sample Product\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| host | host | Host daemon |\n| app | app | Client application |\n| landing | landing | Static site |\n",
    );
    write_file(
        root,
        "product/plan.md",
        "# Sample Plan\n\n## Boundaries\n| From | To | Contract |\n|---|---|---|\n| app | host | contracts/host-app.md |\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| host-1 | host | 1 | H1 | - |\n| app-1 | app | 1 | A1 | host-1 |\n| landing-1 | landing | 1 | L1 | - |\n",
    );
    write_file(root, "contracts/host-app.md", "# Host-App Contract\n");
    write_file(root, "host/server.py", "VERSION = 1\n");
    write_file(root, "app/client.js", "export const v = 1;\n");
    write_file(root, "landing/index.html", "<h1>v1</h1>\n");
    write_file(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({ "verify": verify })).unwrap(),
    );
    let base_sha = commit_all(root, "base");
    git(root, &["checkout", "-q", "-b", "feat"]);
    base_sha
}

#[test]
fn cli_focused_single_part_passes_and_multi_part_or_unattributed_enforces_guard() {
    // 1. Single-part `--focused` diff on wired `app/` with `host-e2e` recipe -> exit 0.
    let dir_single = tempfile::tempdir().unwrap();
    let root_single = dir_single.path();
    let base_single = init_three_part_repo(
        root_single,
        json!({
            "test": "echo suite-ok",
            "paths": [
                { "id": "host-e2e", "name": "Host E2E", "when": ["host/**"], "run": "echo host-e2e-ok" },
                { "id": "landing-check", "name": "Landing check", "when": ["landing/**"], "run": "echo landing-ok" },
                { "id": "app-check", "name": "App check", "when": ["app/**"], "run": "echo app-ok" }
            ]
        }),
    );
    write_file(root_single, "app/client.js", "export const v = 2;\n");
    commit_all(root_single, "single-part app edit");

    let (code, doc, _, _) = run_pdd_prove(
        root_single,
        &["prove", "--base", &base_single, "--focused", "--json"],
    );
    assert_eq!(code, 0, "{doc:#}");
    assert_eq!(doc["outcome"], json!("Proved"));
    assert!(reasons(&doc).is_empty(), "{doc:#}");

    // 2. Multi-part `--focused` diff without executing explicit cross-part recipe -> exit 3.
    let dir_multi = tempfile::tempdir().unwrap();
    let root_multi = dir_multi.path();
    let base_multi = init_three_part_repo(
        root_multi,
        json!({
            "test": "echo suite-ok",
            "paths": [
                { "id": "host-e2e", "name": "Host E2E", "when": ["host/**"], "run": "echo host-e2e-ok" },
                { "id": "app-check", "name": "App check", "when": ["app/**"], "run": "echo app-ok" },
                {
                    "id": "product-cross-part",
                    "cross_part": true,
                    "when": ["product/contracts/**"],
                    "run": "echo cross-part-ok"
                }
            ]
        }),
    );
    write_file(root_multi, "host/server.py", "VERSION = 2\n");
    write_file(root_multi, "app/client.js", "export const v = 2;\n");
    commit_all(root_multi, "multi-part host+app edit");

    let (code, doc, _, _) = run_pdd_prove(
        root_multi,
        &["prove", "--base", &base_multi, "--focused", "--json"],
    );
    assert_eq!(code, 3, "{doc:#}");
    assert_eq!(doc["outcome"], json!("Not proved"));
    assert!(
        reasons(&doc)
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{doc:#}"
    );

    // 3. Mapped part + unattributed production surface in `--focused` -> exit 3.
    let dir_unattr = tempfile::tempdir().unwrap();
    let root_unattr = dir_unattr.path();
    let base_unattr = init_three_part_repo(
        root_unattr,
        json!({
            "test": "echo suite-ok",
            "paths": [
                { "id": "host-e2e", "name": "Host E2E", "when": ["host/**"], "run": "echo host-e2e-ok" },
                { "id": "shared-check", "name": "Shared check", "when": ["shared/**"], "run": "echo shared-ok" },
                {
                    "id": "product-cross-part",
                    "cross_part": true,
                    "when": ["product/contracts/**"],
                    "run": "echo cross-part-ok"
                }
            ]
        }),
    );
    write_file(root_unattr, "host/server.py", "VERSION = 2\n");
    write_file(root_unattr, "shared/common.py", "X = 1\n");
    commit_all(root_unattr, "host + unattributed shared edit");

    let (code, doc, _, _) = run_pdd_prove(
        root_unattr,
        &["prove", "--base", &base_unattr, "--focused", "--json"],
    );
    assert_eq!(code, 3, "{doc:#}");
    assert!(
        reasons(&doc)
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "{doc:#}"
    );
}

#[test]
fn cli_verify_harnesses_avoid_uncovered_surface_while_production_control_fails() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "-b", "main"]);
    write_file(root, "src/app.py", "VAL = 1\n");
    write_file(
        root,
        "scripts/verify-app.sh",
        "#!/bin/sh\necho verify-app-ok\n",
    );
    write_file(
        root,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "echo suite-ok",
                "paths": [
                    {
                        "id": "app-check",
                        "when": ["src/app.py"],
                        "run": "sh scripts/verify-app.sh"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    let base = commit_all(root, "base");
    git(root, &["checkout", "-q", "-b", "feat"]);

    // 1. Newly introduced `verify/verify_smoke.sh` (and a dedicated harness outside `verify/`)
    //    must NOT be misclassified as uncovered production surfaces.
    write_file(
        root,
        "verify/verify_smoke.sh",
        "#!/bin/sh\necho verify-smoke-ok\n",
    );
    write_file(
        root,
        "scripts/verify-app.sh",
        "#!/bin/sh\necho verify-app-v2\n",
    );
    commit_all(root, "add verify script and update harness");

    let (code, doc, _, _) = run_pdd_prove(root, &["prove", "--base", &base, "--json"]);
    let changed = doc["changedSurfaces"]
        .as_array()
        .expect("changedSurfaces")
        .iter()
        .map(|v| v.as_str().unwrap_or(""))
        .collect::<Vec<_>>();
    assert!(
        !changed.contains(&"verify/verify_smoke.sh"),
        "verify/** must be excluded from changedSurfaces: {changed:?}"
    );
    assert!(
        !changed.contains(&"scripts/verify-app.sh"),
        "referenced dedicated harness scripts/verify-app.sh must be excluded from changedSurfaces: {changed:?}"
    );
    let rs = reasons(&doc);
    assert!(
        !rs.iter()
            .any(|r| r.contains("No verify.paths recipe covers changed production surface")),
        "harness scripts must not trigger uncovered-surface errors (exit={code}): {rs:?}"
    );

    // 2. Production-path control: adding an unmapped production file MUST fail closed
    //    with an uncovered-production-surface diagnostic.
    let dir_ctrl = tempfile::tempdir().unwrap();
    let root_ctrl = dir_ctrl.path();
    git(root_ctrl, &["init", "-q", "-b", "main"]);
    write_file(root_ctrl, "src/app.py", "VAL = 1\n");
    write_file(
        root_ctrl,
        "pdd.json",
        &serde_json::to_string_pretty(&json!({
            "verify": {
                "test": "echo suite-ok",
                "paths": [
                    {
                        "id": "app-check",
                        "when": ["src/app.py"],
                        "run": "echo app-ok"
                    }
                ]
            }
        }))
        .unwrap(),
    );
    let base_ctrl = commit_all(root_ctrl, "base");
    git(root_ctrl, &["checkout", "-q", "-b", "feat"]);
    write_file(root_ctrl, "verify/verify_smoke.sh", "#!/bin/sh\necho ok\n");
    write_file(root_ctrl, "src/unmapped_prod.py", "X = 2\n");
    commit_all(root_ctrl, "add verify script and unmapped prod file");

    let (code_ctrl, doc_ctrl, _, _) = run_pdd_prove(
        root_ctrl,
        &["prove", "--base", &base_ctrl, "--focused", "--json"],
    );
    assert_eq!(code_ctrl, 3, "{doc_ctrl:#}");
    let rs_ctrl = reasons(&doc_ctrl);
    assert!(
        rs_ctrl
            .iter()
            .any(|r| r.contains("No verify.paths recipe covers changed production surface(s): src/unmapped_prod.py")),
        "production control must report only src/unmapped_prod.py (not verify/verify_smoke.sh): {rs_ctrl:?}"
    );
    assert!(
        !rs_ctrl.iter().any(|r| r.contains("verify/verify_smoke.sh")),
        "verify/verify_smoke.sh must not appear in uncovered surfaces: {rs_ctrl:?}"
    );
}
