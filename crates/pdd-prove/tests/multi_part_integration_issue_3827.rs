//! Regression tests for promptdriven/pdd #3827:
//! - Cross-part integration recipes are identified ONLY by explicit `pdd.json` attributes
//!   (`"cross_part": true` or `"scope": "integration" | "cross-part" | "journey"`), never by
//!   substring-matching `e2e` in recipe `id` or `name`.
//! - In `--focused` mode, cross-part integration is required only when the diff crosses >=2
//!   distinct product parts, touches a declared cross-part contract boundary
//!   (`product/contracts/**` or a `## Boundaries` `Contract` path), or modifies a production
//!   surface outside any declared part.

use pdd_prove::runner::{
    run_prove_with_options, ProveOptions, ProveOutput, ProveRequest, EXIT_FAILED, EXIT_NOT_PROVED,
    EXIT_PROVED,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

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

fn prove(root: &Path, base: &str, focused: bool) -> ProveOutput {
    let env: BTreeMap<String, String> = std::env::vars().collect();
    run_prove_with_options(
        &ProveRequest {
            cwd: root,
            base: Some(base),
            test: None,
            expect: None,
            overlay: None,
            setup: None,
            timeout_minutes: 1,
            json: true,
            env: &env,
        },
        &ProveOptions {
            focused,
            verbose: false,
            explicit_timeout_minutes: Some(1),
            idle_timeout_ms: None,
            repeat_loop_threshold: None,
        },
    )
}

fn reasons(rec: &Value) -> Vec<String> {
    rec["notProvedReasons"]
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
        "# Sample Product\n\n## Parts\n| Part | Folder | What it is |\n|---|---|---|\n| host | host | Host daemon |\n| app | app | Client application |\n| landing | landing | Static marketing site |\n",
    );
    write_file(
        root,
        "product/plan.md",
        "# Sample Plan\n\n## Boundaries\n| From | To | Contract |\n|---|---|---|\n| app | host | contracts/host-app.md |\n\n## Runs\n| Run | Part | Slice | Stories | Needs |\n|---|---|---|---|---|\n| host-1 | host | 1 | H1 | - |\n| app-1 | app | 1 | A1 | host-1 |\n| landing-1 | landing | 1 | L1 | - |\n",
    );
    write_file(root, "contracts/host-app.md", "# Host-App Contract\n");
    write_file(root, "product/contracts/wire.md", "# Wire Contract\n");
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

fn locate_or_build_pdd_binary() -> PathBuf {
    if let Ok(explicit) = std::env::var("PDD_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return p;
        }
    }
    let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root.join("target"));
    let bin_name = if cfg!(windows) { "pdd.exe" } else { "pdd" };
    let candidate = target_dir.join("debug").join(bin_name);
    if candidate.is_file() {
        return candidate;
    }
    let build = Command::new("cargo")
        .args([
            "build", "--locked", "--quiet", "-p", "pdd-cli", "--bin", "pdd",
        ])
        .current_dir(workspace_root)
        .status()
        .expect("cargo build pdd-cli");
    assert!(build.success(), "cargo build -p pdd-cli failed");
    assert!(
        candidate.is_file(),
        "expected built pdd binary at {}",
        candidate.display()
    );
    candidate
}

#[test]
fn single_part_e2e_recipe_is_not_heuristically_promoted_to_cross_part() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let base = init_three_part_repo(
        root,
        json!({
            "test": "echo suite-ok",
            "paths": [
                { "id": "host-e2e", "name": "Host E2E", "when": ["host/**"], "run": "echo host-e2e-ok" },
                { "id": "app-check", "name": "App unit", "when": ["app/**"], "run": "echo app-ok" },
                { "id": "landing-check", "name": "Landing check", "when": ["landing/**"], "run": "echo landing-ok" }
            ]
        }),
    );

    // Non-focused change on wired `host`: `host-e2e` runs and passes, but because `host-e2e`
    // has neither `cross_part: true` nor an integration/cross-part/journey `scope`, it is NOT
    // promoted to a product-wide cross-part integration recipe.
    write_file(root, "host/server.py", "VERSION = 2\n");
    commit_all(root, "edit host");

    let out = prove(root, &base, false);
    assert_eq!(out.exit_code, EXIT_NOT_PROVED, "{:#?}", out.receipt);
    let rs = reasons(out.receipt.as_ref().expect("receipt"));
    assert!(
        rs.iter()
            .any(|r| r.contains("[multi-part-integration-missing]")),
        "expected [multi-part-integration-missing], got: {rs:?}"
    );
    assert!(
        !rs.iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "host-e2e must not be treated as a cross-part integration recipe: {rs:?}"
    );
}

#[test]
fn explicit_cross_part_and_scope_attributes_work_and_edge_cases_are_handled() {
    for (label, extra_fields) in [
        (
            "cross_part_true_with_unit_scope",
            json!({ "scope": "unit", "cross_part": true }),
        ),
        ("scope_cross_part", json!({ "scope": "cross-part" })),
        ("scope_integration", json!({ "scope": "integration" })),
        ("scope_journey", json!({ "scope": "journey" })),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut recipe = json!({
            "id": "part-a-part-b-flow",
            "when": ["host/**", "app/**"],
            "run": "echo cross-part-ok"
        });
        for (k, v) in extra_fields.as_object().unwrap() {
            recipe.as_object_mut().unwrap().insert(k.clone(), v.clone());
        }
        let base = init_three_part_repo(
            root,
            json!({
                "test": "echo suite-ok",
                "paths": [
                    recipe,
                    { "id": "landing-check", "when": ["landing/**"], "run": "echo landing-ok" }
                ]
            }),
        );
        write_file(root, "host/server.py", "VERSION = 2\n");
        commit_all(root, "edit host");

        let out = prove(root, &base, false);
        assert_eq!(
            out.exit_code, EXIT_PROVED,
            "case {label} should prove: {:#?}",
            out.receipt
        );
    }

    // `cross_part: false` must NOT promote a recipe to cross-part integration.
    let dir_false = tempfile::tempdir().unwrap();
    let root_false = dir_false.path();
    let base_false = init_three_part_repo(
        root_false,
        json!({
            "test": "echo suite-ok",
            "paths": [
                {
                    "id": "host-e2e",
                    "scope": "integration",
                    "cross_part": false,
                    "when": ["host/**"],
                    "run": "echo host-ok"
                }
            ]
        }),
    );
    write_file(root_false, "host/server.py", "VERSION = 2\n");
    commit_all(root_false, "edit host");
    let out_false = prove(root_false, &base_false, false);
    assert_eq!(
        out_false.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        out_false.receipt
    );
    let rs_false = reasons(out_false.receipt.as_ref().expect("receipt"));
    assert!(
        rs_false
            .iter()
            .any(|r| r.contains("[multi-part-integration-missing]")),
        "cross_part: false must opt out of cross-part designation: {rs_false:?}"
    );

    // Non-boolean `cross_part` fails cleanly as a config error (exit 1, no panic).
    let dir_bad = tempfile::tempdir().unwrap();
    let root_bad = dir_bad.path();
    let base_bad = init_three_part_repo(
        root_bad,
        json!({
            "test": "echo suite-ok",
            "paths": [
                {
                    "id": "bad-recipe",
                    "cross_part": "yes",
                    "when": ["host/**"],
                    "run": "echo host-ok"
                }
            ]
        }),
    );
    write_file(root_bad, "host/server.py", "VERSION = 2\n");
    commit_all(root_bad, "edit host");
    let out_bad = prove(root_bad, &base_bad, false);
    assert_eq!(out_bad.exit_code, EXIT_FAILED, "{:#?}", out_bad.receipt);
    let rec_bad = out_bad.receipt.expect("receipt");
    let cfg_errs = rec_bad["configErrors"].as_array().expect("configErrors");
    assert!(
        cfg_errs.iter().any(|e| e
            .as_str()
            .unwrap_or("")
            .contains("cross_part must be a boolean")),
        "{cfg_errs:?}"
    );
}

#[test]
fn focused_single_part_diff_passes_without_cross_part_integration() {
    // Even with an explicit cross-part recipe that only matches `product/contracts/**`,
    // a single-part `--focused` diff touching only `host/` or only `landing/` must pass
    // without `[multi-part-integration-not-executed]`.
    for (part_file, content, expected_recipe) in [
        ("landing/index.html", "<h1>v2</h1>\n", "landing-check"),
        ("host/server.py", "VERSION = 2\n", "host-e2e"),
        ("app/client.js", "export const v = 2;\n", "app-check"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let base = init_three_part_repo(
            root,
            json!({
                "test": "echo SHOULD_NOT_RUN_IN_FOCUSED; exit 1",
                "paths": [
                    { "id": "host-e2e", "name": "Host E2E", "when": ["host/**"], "run": "echo host-e2e-ok" },
                    { "id": "landing-check", "name": "Landing check", "when": ["landing/**"], "run": "echo landing-ok" },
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
        write_file(root, part_file, content);
        commit_all(root, "single-part edit");

        let out = prove(root, &base, true);
        assert_eq!(
            out.exit_code, EXIT_PROVED,
            "focused single-part diff on {part_file} should exit 0: {:#?}",
            out.receipt
        );
        let rec = out.receipt.expect("receipt");
        assert!(rec["test"].is_null(), "--focused must skip verify.test");
        let paths = rec["paths"].as_array().expect("paths");
        assert!(
            paths
                .iter()
                .any(|p| p["id"] == json!(expected_recipe) && p["status"] == json!("proved")),
            "expected {expected_recipe} to run and prove: {paths:?}"
        );
        assert!(reasons(&rec).is_empty(), "{rec:#}");
    }
}

#[test]
fn focused_multi_part_and_contract_diffs_still_require_cross_part_integration() {
    let verify_cfg = json!({
        "test": "echo suite-ok",
        "paths": [
            { "id": "host-e2e", "name": "Host E2E", "when": ["host/**"], "run": "echo host-e2e-ok" },
            { "id": "app-check", "name": "App check", "when": ["app/**"], "run": "echo app-ok" },
            { "id": "landing-check", "name": "Landing check", "when": ["landing/**"], "run": "echo landing-ok" },
            {
                "id": "product-cross-part",
                "cross_part": true,
                "when": ["product/plan.md"],
                "run": "echo cross-part-ok"
            }
        ]
    });

    // Case 1: --focused diff crosses 2 parts (host + app) without executing cross-part recipe.
    let dir_multi = tempfile::tempdir().unwrap();
    let root_multi = dir_multi.path();
    let base_multi = init_three_part_repo(root_multi, verify_cfg.clone());
    write_file(root_multi, "host/server.py", "VERSION = 2\n");
    write_file(root_multi, "app/client.js", "export const v = 2;\n");
    commit_all(root_multi, "multi-part edit");

    let out_multi = prove(root_multi, &base_multi, true);
    assert_eq!(
        out_multi.exit_code, EXIT_NOT_PROVED,
        "{:#?}",
        out_multi.receipt
    );
    let rs_multi = reasons(out_multi.receipt.as_ref().expect("receipt"));
    assert!(
        rs_multi
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "multi-part --focused diff must still require cross-part integration: {rs_multi:?}"
    );

    // Case 2: --focused diff touches `product/contracts/**` without executing cross-part recipe.
    let dir_pc = tempfile::tempdir().unwrap();
    let root_pc = dir_pc.path();
    let base_pc = init_three_part_repo(root_pc, verify_cfg.clone());
    write_file(root_pc, "product/contracts/wire.md", "# Wire Contract v2\n");
    commit_all(root_pc, "edit product contract");

    let out_pc = prove(root_pc, &base_pc, true);
    assert_eq!(out_pc.exit_code, EXIT_NOT_PROVED, "{:#?}", out_pc.receipt);
    let rs_pc = reasons(out_pc.receipt.as_ref().expect("receipt"));
    assert!(
        rs_pc
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "product/contracts/** --focused diff must require cross-part integration: {rs_pc:?}"
    );

    // Case 3: --focused diff touches declared `## Boundaries` contract path without executing cross-part recipe.
    let dir_bc = tempfile::tempdir().unwrap();
    let root_bc = dir_bc.path();
    let base_bc = init_three_part_repo(root_bc, verify_cfg);
    write_file(root_bc, "contracts/host-app.md", "# Host-App Contract v2\n");
    commit_all(root_bc, "edit boundary contract");

    let out_bc = prove(root_bc, &base_bc, true);
    assert_eq!(out_bc.exit_code, EXIT_NOT_PROVED, "{:#?}", out_bc.receipt);
    let rs_bc = reasons(out_bc.receipt.as_ref().expect("receipt"));
    assert!(
        rs_bc
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "declared boundary contract --focused diff must require cross-part integration: {rs_bc:?}"
    );
}

#[test]
fn real_pdd_binary_focused_single_part_passes_and_multi_part_enforces_guard() {
    let pdd_bin = locate_or_build_pdd_binary();

    // 1. Temp multi-part git repo with a `host-e2e` recipe + single-part `--focused` diff on
    //    wired part `app` (and unwired `landing`) -> exit 0.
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

    let single_out = Command::new(&pdd_bin)
        .args(["prove", "--base", &base_single, "--focused", "--json"])
        .current_dir(root_single)
        .output()
        .expect("run pdd prove");
    let single_stdout = String::from_utf8_lossy(&single_out.stdout);
    let single_stderr = String::from_utf8_lossy(&single_out.stderr);
    assert_eq!(
        single_out.status.code(),
        Some(EXIT_PROVED),
        "expected exit 0 on single-part --focused diff: stdout={single_stdout} stderr={single_stderr}"
    );
    let single_doc: Value = serde_json::from_str(&single_stdout).expect("valid json receipt");
    assert_eq!(single_doc["outcome"], json!("Proved"));
    assert!(reasons(&single_doc).is_empty(), "{single_doc:#}");

    // 2. Multi-part `--focused` diff without running the explicit cross-part recipe -> exit 3
    //    with `[multi-part-integration-not-executed]`.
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

    let multi_out = Command::new(&pdd_bin)
        .args(["prove", "--base", &base_multi, "--focused", "--json"])
        .current_dir(root_multi)
        .output()
        .expect("run pdd prove");
    let multi_stdout = String::from_utf8_lossy(&multi_out.stdout);
    let multi_stderr = String::from_utf8_lossy(&multi_out.stderr);
    assert_eq!(
        multi_out.status.code(),
        Some(EXIT_NOT_PROVED),
        "expected exit 3 on multi-part --focused diff without running cross-part recipe: stdout={multi_stdout} stderr={multi_stderr}"
    );
    let multi_doc: Value = serde_json::from_str(&multi_stdout).expect("valid json receipt");
    assert_eq!(multi_doc["outcome"], json!("Not proved"));
    let multi_reasons = reasons(&multi_doc);
    assert!(
        multi_reasons
            .iter()
            .any(|r| r.contains("[multi-part-integration-not-executed]")),
        "expected [multi-part-integration-not-executed]: {multi_reasons:?}"
    );
}
