//! End-to-end CLI tests for `pdd install herdr [--dry-run] [--json]` with zero network calls.

use pdd_cli::render_completion;
use pdd_setup::install::tool::{HERDR_UNIX_INSTALL_COMMAND, HERDR_WINDOWS_INSTALL_COMMAND};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

fn run_pdd_isolated(cwd: &Path, home: &Path, path_env: &str, args: &[&str]) -> Out {
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PATH", path_env)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .output()
        .unwrap();
    Out {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

#[cfg(unix)]
fn write_mock_herdr(dir: &Path, version_text: &str) -> PathBuf {
    fs::create_dir_all(dir).unwrap();
    let bin = dir.join("herdr");
    crate::test_executable::write_executable(
        &bin,
        format!("#!/bin/sh\necho '{version_text}'\n"),
        0o755,
    );
    bin
}

#[test]
fn install_help_and_completion_surface_herdr() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();

    for args in [
        &["install", "--help"][..],
        &["install", "-h"],
        &["install", "herdr", "--help"],
        &["help", "install"],
    ] {
        let out = run_pdd_isolated(tmp.path(), tmp.path(), &empty_bin.to_string_lossy(), args);
        assert_eq!(out.code, 0, "{args:?}: stderr={}", out.stderr);
        assert_eq!(out.stderr, "", "{args:?}");
        assert!(
            out.stdout
                .contains("pdd install <tool> [--yes] [--dry-run] [--json]"),
            "{args:?}: {}",
            out.stdout
        );
        assert!(out.stdout.contains("herdr"), "{args:?}: {}", out.stdout);
        for line in out.stdout.lines() {
            assert!(
                line.chars().count() <= 80,
                "{args:?}: line > 80 cols: {line:?}"
            );
        }
    }

    let bash = render_completion("bash").unwrap();
    let zsh = render_completion("zsh").unwrap();
    assert!(bash.contains("install) choices='"));
    assert!(bash.contains("herdr"));
    assert!(zsh.contains("install) choices=("));
    assert!(zsh.contains("herdr"));
}

#[test]
fn install_missing_or_unknown_tool_exits_2_plain_and_json() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let path_str = empty_bin.to_string_lossy().into_owned();

    // Missing tool (plain)
    let missing = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install"]);
    assert_eq!(missing.code, 2);
    assert_eq!(missing.stdout, "");
    assert!(
        missing.stderr.contains("herdr"),
        "stderr={}",
        missing.stderr
    );

    // Missing tool (--json)
    let missing_json = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install", "--json"]);
    assert_eq!(missing_json.code, 2);
    assert_eq!(missing_json.stderr, "");
    let parsed_missing: Value = serde_json::from_str(&missing_json.stdout).unwrap();
    assert_eq!(parsed_missing["ok"], false);
    assert_eq!(parsed_missing["tool"], Value::Null);
    assert_eq!(
        parsed_missing["supported_tools"],
        serde_json::json!(["herdr"])
    );

    // Unknown tool (plain)
    let unknown = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "not-a-tool"],
    );
    assert_eq!(unknown.code, 2);
    assert_eq!(unknown.stdout, "");
    assert!(
        unknown.stderr.contains("not-a-tool"),
        "stderr={}",
        unknown.stderr
    );
    assert!(
        unknown.stderr.contains("herdr"),
        "stderr={}",
        unknown.stderr
    );

    // Unknown tool (--json)
    let unknown_json = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "not-a-tool", "--json"],
    );
    assert_eq!(unknown_json.code, 2);
    assert_eq!(unknown_json.stderr, "");
    let parsed_unknown: Value = serde_json::from_str(&unknown_json.stdout).unwrap();
    assert_eq!(parsed_unknown["ok"], false);
    assert_eq!(parsed_unknown["installed"], false);
    assert_eq!(parsed_unknown["executed"], false);
    assert_eq!(parsed_unknown["tool"], "not-a-tool");
    assert_eq!(
        parsed_unknown["supported_tools"],
        serde_json::json!(["herdr"])
    );
    assert!(parsed_unknown["error"]
        .as_str()
        .unwrap()
        .contains("not-a-tool"));
}

#[test]
fn install_herdr_dry_run_plain_and_json_never_executes_installer() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let path_str = empty_bin.to_string_lossy().into_owned();

    let expected_cmd = if cfg!(target_os = "windows") {
        r#"powershell -NoProfile -ExecutionPolicy Bypass -c "$ErrorActionPreference = 'Stop'; $tmp = [System.IO.Path]::Combine([System.IO.Path]::GetTempPath(), \"herdr-install-$([guid]::NewGuid()).ps1\"); try { Invoke-WebRequest -UseBasicParsing -Uri 'https://herdr.dev/install.ps1' -OutFile $tmp; & $tmp; if ($LASTEXITCODE) { exit $LASTEXITCODE } } finally { Remove-Item -Force -ErrorAction SilentlyContinue $tmp }""#
    } else {
        r#"(set -eu; tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT; curl -fsSL https://herdr.dev/install.sh -o "$tmp"; sh "$tmp")"#
    };
    assert_eq!(
        expected_cmd,
        if cfg!(target_os = "windows") {
            HERDR_WINDOWS_INSTALL_COMMAND
        } else {
            HERDR_UNIX_INSTALL_COMMAND
        }
    );
    assert!(!expected_cmd.contains("| sh"), "{expected_cmd}");
    assert!(!expected_cmd.contains("| iex"), "{expected_cmd}");
    let expected_platform = if cfg!(target_os = "macos") {
        "macos"
    } else if cfg!(target_os = "windows") {
        "windows"
    } else {
        "linux"
    };

    let dry = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "herdr", "--dry-run"],
    );
    assert_eq!(dry.code, 0, "stderr={}", dry.stderr);
    assert_eq!(dry.stderr, "");
    assert!(dry.stdout.contains(expected_cmd), "stdout={}", dry.stdout);
    assert!(
        dry.stdout.contains("not installed"),
        "stdout={}",
        dry.stdout
    );

    // Case-insensitive tool normalization + --dry-run --json
    let dry_json = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "HeRdR", "--dry-run", "--json"],
    );
    assert_eq!(dry_json.code, 0, "stderr={}", dry_json.stderr);
    assert_eq!(dry_json.stderr, "");
    let parsed: Value = serde_json::from_str(&dry_json.stdout).unwrap();
    assert_eq!(parsed["ok"], true);
    assert_eq!(parsed["tool"], "herdr");
    assert_eq!(parsed["installed"], false);
    assert_eq!(parsed["version"], Value::Null);
    assert_eq!(parsed["path"], Value::Null);
    assert_eq!(parsed["platform"], expected_platform);
    assert_eq!(parsed["command"], expected_cmd);
    assert_eq!(parsed["executed"], false);
}

#[cfg(unix)]
#[test]
fn install_herdr_already_installed_on_isolated_path_and_local_bin() {
    let tmp = tempdir().unwrap();
    let mock_bin = tmp.path().join("mock-bin");
    let herdr_path = write_mock_herdr(&mock_bin, "herdr 0.9.5");
    let path_str = mock_bin.to_string_lossy().into_owned();

    // 1. Plain invocation when already installed on PATH -> exit 0, hints `herdr update`, never runs installer.
    let plain = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install", "herdr"]);
    assert_eq!(plain.code, 0, "stderr={}", plain.stderr);
    assert_eq!(plain.stderr, "");
    assert!(
        plain
            .stdout
            .contains(&herdr_path.to_string_lossy().into_owned()),
        "stdout={}",
        plain.stdout
    );
    assert!(
        plain.stdout.contains("herdr 0.9.5"),
        "stdout={}",
        plain.stdout
    );
    assert!(
        plain.stdout.contains("herdr update"),
        "stdout={}",
        plain.stdout
    );

    // 2. JSON invocation when already installed -> executed: false, installed: true.
    let json_out = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "herdr", "--json"],
    );
    assert_eq!(json_out.code, 0, "stderr={}", json_out.stderr);
    assert_eq!(json_out.stderr, "");
    let parsed: Value = serde_json::from_str(&json_out.stdout).unwrap();
    assert_eq!(parsed["ok"], true);
    assert_eq!(parsed["tool"], "herdr");
    assert_eq!(parsed["installed"], true);
    assert_eq!(parsed["version"], "herdr 0.9.5");
    assert_eq!(parsed["path"], herdr_path.to_string_lossy().as_ref());
    assert_eq!(parsed["executed"], false);
    assert_eq!(parsed["command"], HERDR_UNIX_INSTALL_COMMAND);

    // 3. --dry-run --json when already installed in ~/.local/bin/herdr (with empty PATH)
    //    MUST NOT spawn the binary (sentinel marker stays absent, version is null).
    let home2 = tempdir().unwrap();
    let empty_bin = home2.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let sentinel = home2.path().join("herdr-was-executed.marker");
    let local_bin_dir = home2.path().join(".local/bin");
    fs::create_dir_all(&local_bin_dir).unwrap();
    let local_herdr = local_bin_dir.join("herdr");
    crate::test_executable::write_executable(
        &local_herdr,
        format!(
            "#!/bin/sh\necho ran > '{}'\necho 'herdr 0.9.5'\n",
            sentinel.display()
        ),
        0o755,
    );
    let dry_installed = run_pdd_isolated(
        home2.path(),
        home2.path(),
        &empty_bin.to_string_lossy(),
        &["install", "herdr", "--dry-run", "--json"],
    );
    assert_eq!(dry_installed.code, 0, "stderr={}", dry_installed.stderr);
    assert_eq!(dry_installed.stderr, "");
    assert!(
        !sentinel.exists(),
        "--dry-run must NEVER spawn ~/.local/bin/herdr"
    );
    let parsed2: Value = serde_json::from_str(&dry_installed.stdout).unwrap();
    assert_eq!(parsed2["ok"], true);
    assert_eq!(parsed2["installed"], true);
    assert_eq!(parsed2["version"], Value::Null);
    assert_eq!(parsed2["path"], local_herdr.to_string_lossy().as_ref());
    assert_eq!(parsed2["executed"], false);
    assert_eq!(parsed2["command"], HERDR_UNIX_INSTALL_COMMAND);
}

mod autopilot_gates_tests {
    use serde_json::{json, Value};
    use std::fs;
    use std::path::Path;
    use std::process::Command;
    use tempfile::tempdir;

    fn git(cwd: &Path, args: &[&str]) -> String {
        let out = Command::new("git")
            .args(args)
            .current_dir(cwd)
            .env("GIT_AUTHOR_NAME", "Test User")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test User")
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

    fn run_pdd(cwd: &Path, home: &Path, args: &[&str]) -> (i32, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(args)
            .current_dir(cwd)
            .env("HOME", home)
            .env("PDD_STATE_DIR", home.join("state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env_remove("PDD_AUTOPILOT_PROFILE")
            .env_remove("PDD_AUTOPILOT_LOCAL_ONLY")
            .output()
            .expect("pdd");
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }

    fn setup_repo(
        mode: &str,
        triage_md: &str,
        protected: &str,
    ) -> (tempfile::TempDir, tempfile::TempDir) {
        let repo = tempdir().unwrap();
        let home = tempdir().unwrap();
        git(repo.path(), &["init", "-q", "-b", "main"]);
        fs::create_dir_all(repo.path().join(".pdd/autopilot")).unwrap();
        fs::create_dir_all(repo.path().join("product")).unwrap();
        fs::create_dir_all(repo.path().join("src")).unwrap();
        fs::write(
            repo.path().join("WORKFLOW.md"),
            format!(
                "---\nmode: {mode}\nproduct_plan_max_tokens: 100\nprotected_paths:\n{protected}---\n# Workflow\n"
            ),
        )
        .unwrap();
        fs::write(repo.path().join(".pdd/autopilot/triage.md"), triage_md).unwrap();
        fs::write(
            repo.path().join("product/plan.md"),
            "# Plan\n\n## Product Decisions\n1. Prove fixes on the real binary.\n",
        )
        .unwrap();
        fs::write(repo.path().join("src/app.rs"), "fn main() {}\n").unwrap();
        git(repo.path(), &["add", "."]);
        git(repo.path(), &["commit", "-q", "-m", "base"]);
        git(
            repo.path(),
            &["update-ref", "refs/remotes/origin/main", "HEAD"],
        );
        (repo, home)
    }

    fn write_receipt(path: &Path, sha: &str) {
        let payload = json!({
            "schema": "pdd.autopilot.receipt.v1",
            "head_sha": sha,
            "issue": "#4209",
            "pr": "#4210",
            "title": "Autopilot safety gates",
            "repro_before": {
                "status": "reproduced",
                "command": "pdd autopilot check-policy",
                "observed_failure": "retired_triage_label"
            },
            "live_after": {
                "mocked_only": false,
                "commands": [
                    {
                        "surface": "cli",
                        "command": "pdd autopilot check-policy --json",
                        "exit_code": 0,
                        "observed_output": "{\"ok\":true}"
                    }
                ]
            },
            "blind_review": {
                "verdict": "SHIP",
                "p0": 0,
                "p1": 0,
                "reviewed_sha": sha,
                "builder_family": "google",
                "reviewer_family": "anthropic",
                "builder_session": "worker-1",
                "reviewer_session": "reviewer-1"
            }
        });
        fs::write(path, serde_json::to_string_pretty(&payload).unwrap()).unwrap();
    }

    #[test]
    fn check_policy_passes_clean_and_blocks_triage_drift_and_protected_self_edit() {
        let (repo, home) = setup_repo(
            "auto",
            "# Triage\nClassify into ready, needs-person, duplicate, or out-of-scope.\n",
            "  - WORKFLOW.md\n  - .github/**\n",
        );

        git(repo.path(), &["checkout", "-q", "-b", "feat/clean"]);
        fs::write(
            repo.path().join("src/app.rs"),
            "fn main() { println!(\"ok\"); }\n",
        )
        .unwrap();
        git(repo.path(), &["add", "src/app.rs"]);
        git(repo.path(), &["commit", "-q", "-m", "clean change"]);

        let (code, stdout, stderr) = run_pdd(
            repo.path(),
            home.path(),
            &["autopilot", "check-policy", "--json"],
        );
        assert_eq!(code, 0, "stderr={stderr} stdout={stdout}");
        let v: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(v["schema_version"], "pdd.autopilot-policy.v1");
        assert_eq!(v["ok"], true);
        assert_eq!(v["mode"], "auto");
        assert_eq!(v["product_plan_max_tokens"], 100);
        assert!(v["product_plan_tokens"].as_u64().unwrap() <= 100);

        // PR bloating product/plan.md past base product_plan_max_tokens fails closed.
        git(
            repo.path(),
            &["checkout", "-q", "-b", "feat/bloat", "origin/main"],
        );
        fs::write(repo.path().join("product/plan.md"), "x".repeat(600)).unwrap();
        git(repo.path(), &["add", "product/plan.md"]);
        git(repo.path(), &["commit", "-q", "-m", "bloat product plan"]);
        let (bloat_code, bloat_out, _) = run_pdd(
            repo.path(),
            home.path(),
            &["autopilot", "check-policy", "--json"],
        );
        assert_eq!(
            bloat_code, 1,
            "over-budget product/plan.md must fail closed: {bloat_out}"
        );
        let bv: Value = serde_json::from_str(&bloat_out).unwrap();
        assert!(bv["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "product_plan_over_budget"));

        // PR deleting product/plan.md must fail closed with product_plan_deleted.
        git(
            repo.path(),
            &["checkout", "-q", "-b", "feat/delete-plan", "origin/main"],
        );
        fs::remove_file(repo.path().join("product/plan.md")).unwrap();
        git(repo.path(), &["rm", "-q", "product/plan.md"]);
        git(repo.path(), &["commit", "-q", "-m", "delete product plan"]);
        let (del_code, del_out, _) = run_pdd(
            repo.path(),
            home.path(),
            &["autopilot", "check-policy", "--json"],
        );
        assert_eq!(
            del_code, 1,
            "deleting product/plan.md must fail closed: {del_out}"
        );
        let dv: Value = serde_json::from_str(&del_out).unwrap();
        assert!(dv["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "product_plan_deleted"));

        git(
            repo.path(),
            &["checkout", "-q", "-b", "feat/tamper", "origin/main"],
        );
        fs::create_dir_all(repo.path().join(".github")).unwrap();
        fs::write(
            repo.path().join("WORKFLOW.md"),
            "---\nmode: auto\nprotected_paths: []\n---\n",
        )
        .unwrap();
        fs::write(repo.path().join(".github/ci.yml"), "name: tamper\n").unwrap();
        git(repo.path(), &["add", "WORKFLOW.md", ".github/ci.yml"]);
        git(repo.path(), &["commit", "-q", "-m", "tamper protected"]);

        let (code2, stdout2, _) = run_pdd(
            repo.path(),
            home.path(),
            &["autopilot", "check-policy", "--json"],
        );
        assert_eq!(code2, 1, "tampered PR must fail closed: {stdout2}");
        let v2: Value = serde_json::from_str(&stdout2).unwrap();
        assert_eq!(v2["ok"], false);
        let paths: Vec<&str> = v2["violations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|e| e["code"] == "protected_path_modified")
            .filter_map(|e| e["path"].as_str())
            .collect();
        assert!(paths.contains(&"WORKFLOW.md"), "violations={v2}");
        assert!(paths.contains(&".github/ci.yml"), "violations={v2}");

        for (mode, expected_exit, diagnostic_field) in
            [("observe", 0, "warnings"), ("auto", 1, "violations")]
        {
            let (drift_repo, drift_home) = setup_repo(
                mode,
                "# Triage\n## Belongs here (`ready` or `needs-beef`)\n",
                "  - WORKFLOW.md\n",
            );
            let (exit, stdout, _) = run_pdd(
                drift_repo.path(),
                drift_home.path(),
                &["autopilot", "check-policy", "--json"],
            );
            assert_eq!(exit, expected_exit, "{mode}: {stdout}");
            let result: Value = serde_json::from_str(&stdout).unwrap();
            assert_eq!(result[diagnostic_field][0]["code"], "retired_triage_label");
        }
    }

    #[test]
    fn verify_receipt_and_ship_check_enforce_sha_review_ci_and_observe_mode() {
        let (repo, home) = setup_repo(
            "observe",
            "# Triage\nClassify into ready or needs-person.\n",
            "  - WORKFLOW.md\n",
        );
        git(repo.path(), &["checkout", "-q", "-b", "feat/work"]);
        fs::write(
            repo.path().join("src/app.rs"),
            "fn main() { println!(\"v2\"); }\n",
        )
        .unwrap();
        git(repo.path(), &["add", "src/app.rs"]);
        git(repo.path(), &["commit", "-q", "-m", "feature"]);
        let head_sha = git(repo.path(), &["rev-parse", "HEAD"]);

        let receipt_path = home.path().join("receipt.json");
        write_receipt(&receipt_path, &head_sha);

        let (v_code, v_out, v_err) = run_pdd(
            repo.path(),
            home.path(),
            &[
                "autopilot",
                "verify-receipt",
                "--receipt",
                receipt_path.to_str().unwrap(),
                "--json",
            ],
        );
        assert_eq!(v_code, 0, "stderr={v_err} stdout={v_out}");
        let vj: Value = serde_json::from_str(&v_out).unwrap();
        assert_eq!(vj["ok"], true);
        assert_eq!(vj["head_sha"], head_sha);

        let stale_path = home.path().join("stale.json");
        write_receipt(&stale_path, "deadbeef00000000000000000000000000000000");
        let (s_code, s_out, _) = run_pdd(
            repo.path(),
            home.path(),
            &[
                "autopilot",
                "verify-receipt",
                "--receipt",
                stale_path.to_str().unwrap(),
                "--json",
            ],
        );
        assert_eq!(s_code, 1);
        let sj: Value = serde_json::from_str(&s_out).unwrap();
        assert!(sj["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "stale_head_sha"));

        // CLI --head-sha requires full 40-char commit SHA.
        let short_path = home.path().join("short.json");
        write_receipt(&short_path, "abc1234");
        let (sh_code, sh_out, _) = run_pdd(
            repo.path(),
            home.path(),
            &[
                "autopilot",
                "verify-receipt",
                "--receipt",
                short_path.to_str().unwrap(),
                "--head-sha",
                "abc1234",
                "--json",
            ],
        );
        assert_eq!(
            sh_code, 1,
            "short CLI --head-sha must fail closed: {sh_out}"
        );
        let shj: Value = serde_json::from_str(&sh_out).unwrap();
        assert!(shj["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "invalid_head_sha"));

        let (obs_code, obs_out, _) = run_pdd(
            repo.path(),
            home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                receipt_path.to_str().unwrap(),
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(obs_code, 1);
        let oj: Value = serde_json::from_str(&obs_out).unwrap();
        assert_eq!(oj["ok"], false);
        assert_eq!(oj["code"], "observe_mode_inbox_only");
        let card = oj["inbox_card"].as_str().unwrap();
        assert!(card.starts_with("[SHIP]"), "card={card}");
        assert!(card.lines().count() <= 10);
        assert!(card.contains(&head_sha));

        let (auto_repo, auto_home) = setup_repo(
            "auto",
            "# Triage\nClassify into ready or needs-person.\n",
            "  - WORKFLOW.md\n",
        );
        git(auto_repo.path(), &["checkout", "-q", "-b", "feat/auto"]);
        fs::write(
            auto_repo.path().join("src/app.rs"),
            "fn main() { println!(\"auto\"); }\n",
        )
        .unwrap();
        git(auto_repo.path(), &["add", "src/app.rs"]);
        git(auto_repo.path(), &["commit", "-q", "-m", "auto change"]);
        let auto_sha = git(auto_repo.path(), &["rev-parse", "HEAD"]);
        let auto_receipt = auto_home.path().join("auto-receipt.json");
        write_receipt(&auto_receipt, &auto_sha);
        let default_args = [
            "autopilot",
            "ship-check",
            "--receipt",
            auto_receipt.to_str().unwrap(),
            "--ci-green",
            "--json",
        ];
        let (default_code, default_out, _) =
            run_pdd(auto_repo.path(), auto_home.path(), &default_args);
        assert_eq!(default_code, 1);
        let default_result: Value = serde_json::from_str(&default_out).unwrap();
        assert_eq!(default_result["mode"], "observe");
        assert_eq!(default_result["code"], "observe_mode_inbox_only");

        let profile = auto_home.path().join(".config/pdd-autopilot/profile.md");
        fs::create_dir_all(profile.parent().unwrap()).unwrap();
        fs::write(&profile, "mode: auto\nmode: observe\n").unwrap();
        let (invalid_code, invalid_out, _) =
            run_pdd(auto_repo.path(), auto_home.path(), &default_args);
        assert_eq!(invalid_code, 1);
        let invalid_result: Value = serde_json::from_str(&invalid_out).unwrap();
        assert_eq!(invalid_result["code"], "gate_failed");
        assert_eq!(invalid_result["violations"][0]["code"], "invalid_profile");
        fs::write(&profile, "mode: auto\n").unwrap();

        let (no_ci_code, no_ci_out, _) = run_pdd(
            auto_repo.path(),
            auto_home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                auto_receipt.to_str().unwrap(),
                "--json",
            ],
        );
        assert_eq!(no_ci_code, 1);
        let ncj: Value = serde_json::from_str(&no_ci_out).unwrap();
        assert_eq!(ncj["code"], "gate_failed");
        assert!(ncj["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "ci_not_green"));

        let (ok_code, ok_out, ok_err) = run_pdd(
            auto_repo.path(),
            auto_home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                auto_receipt.to_str().unwrap(),
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(ok_code, 0, "stderr={ok_err} stdout={ok_out}");
        let okj: Value = serde_json::from_str(&ok_out).unwrap();
        assert_eq!(okj["ok"], true);
        assert_eq!(okj["decision"], "ship");
        assert_eq!(okj["code"], "ship_approved");

        let local = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .current_dir(auto_repo.path())
            .env("HOME", auto_home.path())
            .env("PDD_STATE_DIR", auto_home.path().join("state"))
            .env("PDD_NO_UPDATE_CHECK", "1")
            .env_remove("PDD_AUTOPILOT_PROFILE")
            .env("PDD_AUTOPILOT_LOCAL_ONLY", "1")
            .args(default_args)
            .output()
            .unwrap();
        assert_eq!(local.status.code(), Some(1));
        let local_result: Value = serde_json::from_slice(&local.stdout).unwrap();
        assert_eq!(local_result["decision"], "inbox_only");
        assert_eq!(local_result["mode"], "observe");

        // P0 regression: --head-sha override mismatching resolved --diff-ref commit must fail closed.
        let stale_auto = auto_home.path().join("stale-auto.json");
        write_receipt(&stale_auto, "deadbeef0000");
        let (mis_code, mis_out, _) = run_pdd(
            auto_repo.path(),
            auto_home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                stale_auto.to_str().unwrap(),
                "--head-sha",
                "deadbeef0000",
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(
            mis_code, 1,
            "mismatched --head-sha must fail closed: {mis_out}"
        );
        let misj: Value = serde_json::from_str(&mis_out).unwrap();
        assert!(misj["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "head_sha_diff_mismatch"));

        // P1 regression: --base HEAD and --base HEAD~1 (non-remote base) in ship-check must fail closed.
        let (same_code, same_out, _) = run_pdd(
            auto_repo.path(),
            auto_home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                auto_receipt.to_str().unwrap(),
                "--base",
                "HEAD",
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(same_code, 1, "--base HEAD must fail closed: {same_out}");
        let samej: Value = serde_json::from_str(&same_out).unwrap();
        assert!(samej["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "same_base_and_diff"));
        assert!(samej["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "untrusted_base_ref"));

        let (parent_code, parent_out, _) = run_pdd(
            auto_repo.path(),
            auto_home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                auto_receipt.to_str().unwrap(),
                "--base",
                "HEAD~1",
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(
            parent_code, 1,
            "--base HEAD~1 must fail closed: {parent_out}"
        );
        let parentj: Value = serde_json::from_str(&parent_out).unwrap();
        assert!(parentj["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "untrusted_base_ref"));

        // Non-default remote branch (e.g. origin/feat-x) must also fail closed with untrusted_base_ref.
        git(
            auto_repo.path(),
            &["update-ref", "refs/remotes/origin/feat-x", "HEAD~1"],
        );
        let (feat_code, feat_out, _) = run_pdd(
            auto_repo.path(),
            auto_home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                auto_receipt.to_str().unwrap(),
                "--base",
                "origin/feat-x",
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(
            feat_code, 1,
            "--base origin/feat-x must fail closed: {feat_out}"
        );
        let featj: Value = serde_json::from_str(&feat_out).unwrap();
        assert!(featj["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["code"] == "untrusted_base_ref"));
    }

    #[test]
    fn ship_check_blocks_protected_rename_with_green_ci_and_valid_receipt() {
        let (repo, home) = setup_repo("auto", "# Triage\n", "  - README.md\n");
        let root = repo.path();
        fs::create_dir_all(root.join("src/auth")).unwrap();
        fs::write(
            root.join("src/auth/session.js"),
            "export const session = 1;\n",
        )
        .unwrap();
        git(root, &["add", "src/auth/session.js"]);
        git(root, &["commit", "-qm", "protected base file"]);
        git(root, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
        git(root, &["mv", "src/auth/session.js", "src/session.js"]);
        let additional = [
            "src/stripe_client.js",
            "db/migrations/001.sql",
            "infra/network.tf",
            "infra/aws/prod/network.yml",
            ".github/workflows/release.yml",
        ];
        for path in additional {
            let file = root.join(path);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, "fixture\n").unwrap();
            git(root, &["add", path]);
        }
        git(root, &["commit", "-qm", "move protected file"]);
        let receipt = home.path().join("receipt.json");
        write_receipt(&receipt, &git(root, &["rev-parse", "HEAD"]));

        let (status, stdout, stderr) = run_pdd(
            root,
            home.path(),
            &[
                "autopilot",
                "ship-check",
                "--receipt",
                receipt.to_str().unwrap(),
                "--ci-green",
                "--json",
            ],
        );
        assert_eq!(status, 1, "{stdout} {stderr}");
        let result: Value = serde_json::from_str(&stdout).unwrap();
        assert_eq!(result["decision"], "blocked");
        let violations = result["violations"].as_array().unwrap();
        assert_eq!(violations.len(), 6);
        for path in additional.into_iter().chain(["src/auth/session.js"]) {
            assert!(
                violations.iter().any(|violation| {
                    violation["path"] == path && violation["code"] == "protected_path_modified"
                }),
                "{path}: {result}"
            );
        }
        assert_eq!(result["inbox_card"], Value::Null);
    }

    #[cfg(unix)]
    #[test]
    fn worker_preflight_reclaims_only_clean_pushed_worktrees_before_measuring_disk() {
        use std::path::PathBuf;

        let (repo, home) = setup_repo("observe", "# Triage\n", "  - README.md\n");
        let root = repo.path();
        let origin = home.path().join("origin.git");
        git(home.path(), &["init", "--bare", origin.to_str().unwrap()]);
        git(root, &["remote", "add", "origin", origin.to_str().unwrap()]);
        git(root, &["push", "origin", "main"]);
        fs::write(
            root.join(".git/info/exclude"),
            "target/\nnode_modules/\n.next/\n.venv/\nbuild/\n",
        )
        .unwrap();
        let checkout = |branch: &str, pushed: bool| -> PathBuf {
            let path = home.path().join(branch);
            git(
                root,
                &["worktree", "add", "-qb", branch, path.to_str().unwrap()],
            );
            if pushed {
                git(root, &["push", "origin", branch]);
            }
            path
        };
        let clean = checkout("clean", true);
        let dirty = checkout("dirty", true);
        let unpushed = checkout("unpushed", false);
        let ahead = checkout("ahead", true);
        let locked = checkout("locked", true);
        let other = checkout("other", true);
        fs::write(dirty.join("new.txt"), "keep me").unwrap();
        git(&ahead, &["commit", "--allow-empty", "-qm", "unpublished"]);
        git(root, &["worktree", "lock", locked.to_str().unwrap()]);

        for folder in ["target", "node_modules", ".next", ".venv", "build"] {
            fs::create_dir(clean.join(folder)).unwrap();
            fs::write(clean.join(folder).join("artifact"), "ignored output").unwrap();
        }
        assert!(git(&clean, &["status", "--porcelain"]).is_empty());

        let probe_bin = home.path().join("probe-bin");
        fs::create_dir(&probe_bin).unwrap();
        let df = probe_bin.join("df");
        crate::test_executable::write_executable(
            &df,
            r#"#!/bin/sh
if [ -n "$CHECK_REMOVED" ] && [ -e "$CHECK_REMOVED" ]; then
  exit 99
fi
printf 'Filesystem 1024-blocks Used Available Capacity Mounted on
local disk 976562500 1 %s 100%% /mount with spaces
' "$AVAILABLE_BLOCKS"
"#,
            0o755,
        );
        let search_path = std::env::join_paths(
            std::iter::once(probe_bin)
                .chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
        )
        .unwrap();

        let preflight = |blocks: &str, dry_run: bool, marker: Option<&Path>, retire: &[Value]| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_pdd"));
            command
                .current_dir(root)
                .env("HOME", home.path())
                .env("PDD_STATE_DIR", home.path().join("state"))
                .env("PATH", &search_path)
                .env("AVAILABLE_BLOCKS", blocks)
                .args(["autopilot", "preflight", "--worktree-dir"])
                .arg(home.path())
                .arg("--json");
            if dry_run {
                command.arg("--dry-run");
            }
            if let Some(path) = marker {
                command.env("CHECK_REMOVED", path);
            }
            for record in retire {
                command.arg("--reclaim").arg(record.to_string());
            }
            let output = command.output().unwrap();
            let payload: Value = serde_json::from_slice(&output.stdout)
                .unwrap_or_else(|err| panic!("{err}: {output:?}"));
            (output.status.code(), payload)
        };

        let retirement = |path: &Path, branch: &str| json!({"path": path, "branch": branch, "head_sha": git(path, &["rev-parse", "HEAD"])});
        let clean_record = retirement(&clean, "clean");
        let stale = json!({"path": other, "branch": "clean", "head_sha": clean_record["head_sha"]});
        let (status, dry_run) =
            preflight("4882813", true, None, std::slice::from_ref(&clean_record));
        assert_eq!(status, Some(0), "{dry_run}");
        assert_eq!(dry_run["reclaimed"], json!([]));
        assert!(clean.exists());
        let (status, result) = preflight(
            "4882813",
            false,
            Some(&clean),
            &[
                clean_record,
                retirement(&dirty, "dirty"),
                retirement(&unpushed, "unpushed"),
                retirement(&ahead, "ahead"),
                retirement(&locked, "locked"),
                retirement(root, "main"),
                stale,
            ],
        );
        assert_eq!(status, Some(0), "{result}");
        assert_eq!(result["free_bytes"], 5_000_000_512_u64);
        assert_eq!(result["reclaimed"], json!([clean]));
        assert!(!clean.exists());
        assert_eq!(
            git(root, &["rev-parse", "clean"]),
            git(root, &["rev-parse", "origin/clean"])
        );
        assert!(dirty.join("new.txt").exists());
        assert!(
            unpushed.exists()
                && ahead.exists()
                && locked.exists()
                && other.exists()
                && root.exists()
        );

        for blocks in ["1953125", "1953124"] {
            let (status, result) = preflight(blocks, false, None, &[]);
            assert_eq!(status, Some(1), "{result}");
            assert_eq!(result["code"], "emergency_disk_low");
            assert!(result["free_bytes"].as_u64().unwrap() <= 2_000_000_000);
        }
    }

    #[cfg(unix)]
    #[test]
    fn worker_command_inherits_literal_env_from_the_remote_base_only() {
        let (repo, home) = setup_repo("observe", "# Triage\n", "  - README.md\n");
        let root = repo.path();
        fs::write(
            root.join("WORKFLOW.md"),
            r#"---
env:
  SHARED_CACHE: " /test/cache # literal "
  EXAMPLE_MODE: '$(printf injected) it''s data'
---
"#,
        )
        .unwrap();
        git(root, &["add", "WORKFLOW.md"]);
        git(root, &["commit", "-qm", "trusted worker env"]);
        git(root, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
        fs::write(
            root.join("WORKFLOW.md"),
            "---\nenv:\n  SHARED_CACHE: untrusted\n---\n",
        )
        .unwrap();

        let (status, stdout, stderr) = run_pdd(
            root,
            home.path(),
            &[
                "autopilot",
                "preflight",
                "--worktree-dir",
                ".",
                "--",
                "sh",
                "-c",
                "printf '<%s>\\n<%s>\\n' \"$SHARED_CACHE\" \"$EXAMPLE_MODE\"",
            ],
        );
        assert_eq!(status, 0, "{stdout} {stderr}");
        assert_eq!(
            stdout,
            "< /test/cache # literal >\n<$(printf injected) it's data>\n"
        );
        let (status_without_separator, output, _) = run_pdd(
            root,
            home.path(),
            &[
                "autopilot",
                "preflight",
                "--worktree-dir",
                ".",
                "echo",
                "undesired",
            ],
        );
        assert_eq!(status_without_separator, 2);
        assert!(output.is_empty());
    }

    #[test]
    fn autopilot_gate_focused_help_fits_79_cols_and_30_lines() {
        let tmp = tempdir().unwrap();
        let home = tempdir().unwrap();
        for args in [
            &["autopilot", "--help"][..],
            &["autopilot", "check-policy", "--help"],
            &["autopilot", "verify-receipt", "--help"],
            &["autopilot", "ship-check", "--help"],
            &["autopilot", "preflight", "--help"],
        ] {
            let (code, stdout, stderr) = run_pdd(tmp.path(), home.path(), args);
            assert_eq!(code, 0, "{args:?}: stderr={stderr}");
            assert!(stderr.is_empty(), "{args:?}: stderr={stderr}");
            let lines: Vec<&str> = stdout.lines().collect();
            assert!(lines.len() <= 30, "{args:?} has {} lines", lines.len());
            for line in lines {
                assert!(
                    line.chars().count() <= 79,
                    "{args:?} exceeds 79 cols ({}): {line:?}",
                    line.chars().count()
                );
            }
        }
    }
}

#[test]
fn install_herdr_non_tty_and_json_without_yes_fail_closed_with_zero_execution() {
    let tmp = tempdir().unwrap();
    let empty_bin = tmp.path().join("empty-bin");
    fs::create_dir_all(&empty_bin).unwrap();
    let path_str = empty_bin.to_string_lossy().into_owned();

    // 1. Non-TTY plain without --yes -> exit 2, empty stdout, actionable stderr.
    let plain = run_pdd_isolated(tmp.path(), tmp.path(), &path_str, &["install", "herdr"]);
    assert_eq!(
        plain.code, 2,
        "stdout={} stderr={}",
        plain.stdout, plain.stderr
    );
    assert_eq!(plain.stdout, "");
    assert!(plain.stderr.contains("--yes"), "stderr={}", plain.stderr);
    assert!(
        plain.stderr.contains("--dry-run"),
        "stderr={}",
        plain.stderr
    );

    // 2. --json without --yes -> exit 2, empty stderr, structured JSON with executed=false.
    let as_json = run_pdd_isolated(
        tmp.path(),
        tmp.path(),
        &path_str,
        &["install", "herdr", "--json"],
    );
    assert_eq!(
        as_json.code, 2,
        "stdout={} stderr={}",
        as_json.stdout, as_json.stderr
    );
    assert_eq!(as_json.stderr, "");
    let parsed: Value = serde_json::from_str(&as_json.stdout).unwrap();
    assert_eq!(parsed["ok"], false);
    assert_eq!(parsed["tool"], "herdr");
    assert_eq!(parsed["installed"], false);
    assert_eq!(parsed["executed"], false);
    assert!(parsed["error"].as_str().unwrap().contains("--yes"));
    assert!(parsed["error"].as_str().unwrap().contains("--dry-run"));
}
