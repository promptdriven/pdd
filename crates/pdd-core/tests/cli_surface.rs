use std::io::Read;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use tempfile::TempDir;

use pdd_core::cli::parse_cli;

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd-core"))
}

fn run_bin(cwd: &std::path::Path, args: &[&str]) -> std::process::Output {
    Command::new(pdd_bin())
        .args(args)
        .current_dir(cwd)
        .output()
        .expect("failed to execute pdd-core binary")
}

#[test]
fn cli_ac1_version_exact_and_rejects_extra_args() {
    let tmp = TempDir::new().unwrap();

    for flag in ["--version", "-V"] {
        let out = run_bin(tmp.path(), &[flag]);
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "0.1.56\n");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    }

    let bad = run_bin(tmp.path(), &["--version", "--json"]);
    assert_eq!(bad.status.code(), Some(2));
    assert_eq!(String::from_utf8_lossy(&bad.stdout), "");
    assert!(!bad.stderr.is_empty());
}

#[test]
fn cli_ac2_root_and_subcommand_help() {
    let tmp = TempDir::new().unwrap();

    for args in [vec![], vec!["--help"], vec!["-h"], vec!["help"]] {
        let out = run_bin(tmp.path(), &args);
        assert_eq!(out.status.code(), Some(0));
        assert!(out.stderr.is_empty());
        let stdout = String::from_utf8_lossy(&out.stdout);
        for cmd in ["status", "owner", "files", "update", "lint", "prove"] {
            assert!(
                stdout.contains(cmd),
                "root help for {args:?} missing command {cmd}"
            );
        }
    }

    for sub in ["status", "owner", "files", "update", "lint", "prove"] {
        let out1 = run_bin(tmp.path(), &[sub, "--help"]);
        assert_eq!(out1.status.code(), Some(0));
        assert!(out1.stderr.is_empty());
        assert!(String::from_utf8_lossy(&out1.stdout).contains(sub));

        let out2 = run_bin(tmp.path(), &["help", sub]);
        assert_eq!(out2.status.code(), Some(0));
        assert!(out2.stderr.is_empty());
        assert!(String::from_utf8_lossy(&out2.stdout).contains(sub));
    }
}

#[test]
fn cli_ac3_dispatch_plans_and_double_dash_delimiter() {
    let st = parse_cli(&[
        "status".to_string(),
        "--changed".to_string(),
        "--json".to_string(),
    ]);
    assert_eq!(st.exit_code, None);
    assert_eq!(st.action, "dispatch");
    assert_eq!(st.command.as_deref(), Some("status"));

    let lt = parse_cli(&[
        "lint".to_string(),
        "--diff".to_string(),
        "main".to_string(),
        "--json".to_string(),
    ]);
    assert_eq!(lt.exit_code, None);
    assert_eq!(lt.action, "dispatch");
    assert_eq!(lt.command.as_deref(), Some("lint"));

    let dd = parse_cli(&[
        "owner".to_string(),
        "--".to_string(),
        "-weird-file.rs".to_string(),
    ]);
    assert_eq!(dd.exit_code, None);
    assert_eq!(dd.action, "dispatch");
}

#[test]
fn cli_ac4_unknown_command_help_and_unknown_flags_exit_2() {
    let tmp = TempDir::new().unwrap();

    for args in [
        vec!["nope"],
        vec!["nope", "--help"],
        vec!["help", "nope"],
        vec!["status", "--bogus"],
        vec!["files", "unexpected-operand"],
        vec!["--unknown-root-flag"],
    ] {
        let out = run_bin(tmp.path(), &args);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for {args:?}, got {:?}",
            out.status.code()
        );
        assert!(out.stdout.is_empty(), "expected empty stdout for {args:?}");
        assert!(
            !out.stderr.is_empty(),
            "expected stderr diagnostic for {args:?}"
        );
    }
}

#[test]
fn cli_ac5_missing_operands_and_invalid_options_exit_2_before_git() {
    let tmp = TempDir::new().unwrap();

    for args in [
        vec!["owner"],
        vec!["prove", "--timeout", "0"],
        vec!["prove", "--timeout", "121"],
        vec!["prove", "--timeout", "abc"],
        vec!["prove", "--test", "cargo test"],
        vec!["prove", "--expect", "boom"],
        vec!["prove", "--test", "cargo test", "--expect", "   "],
        vec!["update", "--check", "--write"],
        vec!["update", "--all", "--branch"],
    ] {
        let out = run_bin(tmp.path(), &args);
        assert_eq!(out.status.code(), Some(2), "expected exit 2 for {args:?}");
        assert!(out.stdout.is_empty());
        assert!(!out.stderr.is_empty());
    }
}

#[test]
fn cli_outside_git_all_commands_exit_2_with_stderr() {
    let tmp = TempDir::new().unwrap();
    for args in [
        vec!["status"],
        vec!["owner", "src/a.rs"],
        vec!["files"],
        vec!["update"],
        vec!["lint"],
        vec!["prove"],
    ] {
        let out = run_bin(tmp.path(), &args);
        assert_eq!(
            out.status.code(),
            Some(2),
            "outside git expected exit 2 for {args:?}, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("Git repository"),
            "stderr should mention Git repository for {args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn cli_epipe_truncation_exits_0_with_no_panic() {
    // Run `pdd-core files` in this repository, read only 10 bytes from stdout, close pipe immediately!
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut child = Command::new(pdd_bin())
        .args(["files"])
        .current_dir(&repo_root)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pdd-core files");

    let mut stdout = child.stdout.take().unwrap();
    let mut buf = [0u8; 10];
    let n = stdout.read(&mut buf).unwrap();
    assert!(n > 0);
    // Drop stdout pipe immediately to trigger EPIPE on the child
    drop(stdout);

    let out = child.wait_with_output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "EPIPE must exit 0 cleanly, stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        out.stderr.is_empty(),
        "EPIPE must not panic or write stderr, got: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn cli_zero_node_or_js_delegation_under_minimal_path() {
    // Invoke pdd-core status --json in workspace with PATH restricted to /usr/bin:/bin (no node/npm/pdd on PATH)
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let out = Command::new(pdd_bin())
        .args(["status", "--json"])
        .current_dir(&repo_root)
        .env("PATH", "/usr/bin:/bin")
        .output()
        .expect("spawn pdd-core under minimal PATH");
    assert_eq!(
        out.status.code(),
        Some(0),
        "pdd-core must run natively without node/pdd on PATH; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["schema_version"], "pdd.status.v1");
}
