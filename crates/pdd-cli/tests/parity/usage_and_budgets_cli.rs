//! End-to-end CLI tests for `pdd usage`, `pdd metrics --runtime`, budget flags,
//! and `pdd lint` validation of `pdd.json` `budget`/`telemetry` settings.

use pdd_infra::git::git_context;
use pdd_infra::glob_regex::sha256_hex;
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

fn run_pdd(cwd: &Path, args: &[&str], extra_env: &[(&str, &str)]) -> (i32, String, String) {
    let mut cmd = Command::new(pdd_bin());
    cmd.args(args)
        .current_dir(cwd)
        .env("PDD_NO_UPDATE_CHECK", "1");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn pdd_usage_and_metrics_runtime_work_offline_on_real_binary() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("demo");
    let state = tmp.path().join("state");
    fs::create_dir_all(&repo).unwrap();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success());

    let ctx = git_context(&repo).unwrap();
    let common_sha = sha256_hex(ctx.common_dir.to_string_lossy().as_bytes());
    let batch_dir = state.join("batches").join("20261216-090000-ab12");
    fs::create_dir_all(&batch_dir).unwrap();
    fs::write(
        batch_dir.join("summary.json"),
        json!({
            "batch": "20261216-090000-ab12",
            "worktree_root": fs::canonicalize(&repo).unwrap(),
            "git_common_dir_sha256": common_sha,
            "rows": [{
                "story": "place-order",
                "test": "tests/place-order.json",
                "state": "passed",
                "calls": 3,
                "seconds": 9.2,
                "input_tokens": 50000,
                "cached_input_tokens": 40000,
                "output_tokens": 2000
            }]
        })
        .to_string(),
    )
    .unwrap();

    let state_str = state.to_string_lossy().into_owned();

    // `pdd usage --json`
    let (code, stdout, stderr) = run_pdd(&repo, &["usage", "--json"], &[("PDD_STATE_DIR", &state_str)]);
    assert_eq!(code, 0, "stderr={stderr}");
    assert!(stderr.is_empty(), "expected clean stderr, got {stderr}");
    let doc: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(doc["schema"], "pdd.usage.v1");
    assert_eq!(doc["batches"], 1);
    assert_eq!(doc["outcomes"]["passed"], 1);
    assert_eq!(doc["tokens"]["cache_hit_pct"], 80.0);
    assert_eq!(doc["top_stories"][0]["story"], "place-order");

    // `pdd metrics --runtime --json`
    let (m_code, m_out, m_err) = run_pdd(
        &repo,
        &["metrics", "--runtime", "--json"],
        &[("PDD_STATE_DIR", &state_str)],
    );
    assert_eq!(m_code, 0, "stderr={m_err}");
    let m_doc: Value = serde_json::from_str(&m_out).unwrap();
    assert_eq!(m_doc["schema"], "pdd.usage.v1");
    assert_eq!(m_doc["batches"], 1);

    // `pdd usage --help` fits within 80 columns
    let (h_code, h_out, _) = run_pdd(&repo, &["usage", "--help"], &[]);
    assert_eq!(h_code, 0);
    assert!(h_out.contains("Usage: pdd usage"));
    for line in h_out.lines() {
        assert!(line.chars().count() <= 80, "line > 80 cols: {line:?}");
    }

    // Invalid --max-cost fails closed with exit 2 before Node
    let (b_code, b_out, b_err) = run_pdd(&repo, &["test", "--max-cost", "0"], &[]);
    assert_eq!(b_code, 2, "stderr={b_err}");
    assert!(b_out.is_empty());
    assert!(b_err.contains("--max-cost"), "stderr={b_err}");

    let (b2_code, _, _) = run_pdd(&repo, &["test", "--max-tokens", "0"], &[]);
    assert_eq!(b2_code, 2);
}

#[test]
fn pdd_lint_validates_budget_and_telemetry_sections_in_pdd_json() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path();
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(repo)
        .status()
        .unwrap()
        .success());

    // Valid budget + telemetry passes pdd lint with 0 errors
    fs::write(
        repo.join("pdd.json"),
        json!({
            "budget": {
                "max_tokens": 500000,
                "max_cost_usd": 2.5,
                "max_consecutive_retries": 3
            },
            "telemetry": {
                "repo_metadata": false,
                "project_id": "acme-shop_01"
            }
        })
        .to_string(),
    )
    .unwrap();
    let (ok_code, ok_out, ok_err) = run_pdd(repo, &["lint", "--json"], &[]);
    assert_eq!(ok_code, 0, "stdout={ok_out}\nstderr={ok_err}");

    // Invalid budget + unsafe project_id reports pdd-config-invalid and exits 1
    fs::write(
        repo.join("pdd.json"),
        json!({
            "budget": {
                "max_tokens": 0,
                "max_cost_usd": -5,
                "unknown_key": true
            },
            "telemetry": {
                "repo_metadata": "nope",
                "project_id": "../secret/path"
            }
        })
        .to_string(),
    )
    .unwrap();
    let (bad_code, bad_out, _) = run_pdd(repo, &["lint", "--json"], &[]);
    assert_eq!(bad_code, 1, "expected lint failure, stdout={bad_out}");
    let doc: Value = serde_json::from_str(&bad_out).unwrap();
    let findings = doc["findings"].as_array().unwrap();
    assert!(
        findings.iter().any(|f| f["code"] == "pdd-config-invalid"),
        "expected pdd-config-invalid in {findings:?}"
    );
}
