//! Real-binary CLI integration tests for promptdriven/pdd #3958:
//! - Dirty working-tree warning on stderr (human & JSON) and human summary when exit 0
//! - `--require-clean` fail-closed guard (exit 3)
//! - Untiered `verify.paths[]` default to `"simulated"`
//! - `--focused` unrun modified test guard (exit 3)
//! - `pdd prove --help` documents `--require-clean` within 79 columns.
#![cfg(unix)]

use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};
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

fn write(root: &Path, rel: &str, body: &str) {
    let p = root.join(rel);
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, body).unwrap();
}

fn init_repo(files: &[(&str, &str)]) -> (tempfile::TempDir, PathBuf) {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    git(&root, &["init", "-q", "-b", "main"]);
    for (rel, body) in files {
        write(&root, rel, body);
    }
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "base"]);
    (tmp, root)
}

fn run_pdd(cwd: &Path, args: &[&str]) -> (i32, String, String) {
    let home = tempfile::tempdir().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(cwd)
        .env("HOME", home.path())
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_NO_SKILL_SYNC", "1")
        .env_remove("PDD_CAPABILITIES")
        .output()
        .expect("run pdd");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn prove_cli_3958_dirty_warning_require_clean_tier_and_focused_tests() {
    let (_tmp, root) = init_repo(&[
        (
            "pdd.json",
            r#"{"verify":{"test":"true","paths":[{"id":"cli-smoke","when":["src/**"],"run":"echo ok","needs":[]}]}}"#,
        ),
        ("src/outbound.py", "x = 1\n"),
        ("tests/test_outbound.py", "def test_ok(): pass\n"),
    ]);
    git(&root, &["checkout", "-q", "-b", "feat"]);
    // Leave src/outbound.py dirty (uncommitted).
    write(&root, "src/outbound.py", "x = 2\n");

    // 1. Dirty proof WITHOUT --require-clean in human mode exits 0 with prominent warning on stdout & stderr.
    let (code, out, err) = run_pdd(&root, &["prove", "--base", "main", "--focused"]);
    assert_eq!(code, 0, "out={out}\nerr={err}");
    assert!(out.lines().any(|l| l == "Proved."), "{out}");
    assert!(
        out.contains("Warning:") && out.contains("proofScope: \"working-tree\""),
        "expected prominent dirty warning in human summary:\n{out}"
    );
    assert!(
        err.contains("Warning:") && err.contains("proofScope: \"working-tree\""),
        "expected prominent dirty warning on stderr:\n{err}"
    );

    // 2. Dirty proof WITHOUT --require-clean in JSON mode keeps stdout valid JSON, warns on stderr,
    //    and reports untiered recipe as tier="simulated" with realHost="Not proved".
    let (code, out, err) = run_pdd(&root, &["prove", "--base", "main", "--focused", "--json"]);
    assert_eq!(code, 0, "out={out}\nerr={err}");
    let rec: Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}"));
    assert_eq!(rec["dirty"], json!(true));
    assert_eq!(rec["proofScope"], json!("working-tree"));
    assert_eq!(rec["paths"][0]["tier"], json!("simulated"));
    assert_eq!(rec["proofTiers"]["simulated"]["status"], json!("Proved"));
    assert_eq!(rec["proofTiers"]["realHost"]["status"], json!("Not proved"));
    assert!(
        err.contains("Warning:") && err.contains("proofScope: \"working-tree\""),
        "expected dirty warning on stderr in JSON mode:\n{err}"
    );

    // 3. Dirty proof WITH --require-clean fails closed (exit 3) listing the dirty file.
    let (code, out, err) = run_pdd(
        &root,
        &["prove", "--base", "main", "--focused", "--require-clean"],
    );
    assert_eq!(code, 3, "out={out}\nerr={err}");
    assert!(
        out.contains("[dirty-worktree]") && out.contains("src/outbound.py"),
        "expected dirty-worktree diagnostic:\n{out}"
    );

    // 4. Modify tests/test_outbound.py and commit: clean worktree passes --require-clean,
    //    but --focused fails closed (exit 3) because tests/test_outbound.py is unrun.
    write(
        &root,
        "tests/test_outbound.py",
        "def test_ok(): assert 1 == 1\n",
    );
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-q", "-m", "commit outbound and test"]);

    let (code, out, err) = run_pdd(
        &root,
        &[
            "prove",
            "--base",
            "main",
            "--focused",
            "--require-clean",
            "--json",
        ],
    );
    assert_eq!(code, 3, "out={out}\nerr={err}");
    let rec: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(rec["dirty"], json!(false));
    assert_eq!(rec["unrunModifiedTests"], json!(["tests/test_outbound.py"]));

    // 5. Full prove (no --focused) on clean committed tree with --require-clean exits 0 with NO dirty warning.
    let (code, out, err) = run_pdd(&root, &["prove", "--base", "main", "--require-clean"]);
    assert_eq!(code, 0, "out={out}\nerr={err}");
    assert!(out.lines().any(|l| l == "Proved."), "{out}");
    assert!(
        !out.contains("dirty working tree") && !err.contains("dirty working tree"),
        "clean proof must not warn:\nout={out}\nerr={err}"
    );

    // 6. `pdd prove --help` documents `--require-clean` and keeps lines <= 79 columns.
    let (code, help_out, help_err) = run_pdd(&root, &["prove", "--help"]);
    assert_eq!(code, 0, "{help_out}{help_err}");
    assert!(help_out.contains("--require-clean"), "{help_out}");
    for line in help_out.lines() {
        assert!(
            line.chars().count() <= 79,
            "pdd prove --help line exceeds 79 chars ({}): {line:?}",
            line.chars().count()
        );
    }
}
