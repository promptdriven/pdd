use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;
use tempfile::TempDir;

fn pdd_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_pdd-core"))
}

fn run_git(cwd: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(args)
        .current_dir(cwd)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .output()
        .expect("git failed");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn init_git_repo() -> TempDir {
    let dir = TempDir::new().unwrap();
    run_git(dir.path(), &["init", "-b", "main"]);
    run_git(dir.path(), &["config", "user.name", "Test"]);
    run_git(dir.path(), &["config", "user.email", "test@example.com"]);
    dir
}

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(p) = full.parent() {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(full, content).unwrap();
}

fn run_pdd_env(cwd: &Path, args: &[&str], envs: &[(&str, &str)]) -> std::process::Output {
    let mut cmd = Command::new(pdd_bin());
    cmd.args(args).current_dir(cwd);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("pdd-core failed")
}

#[test]
fn prove_mode_a_proved_unmapped_missing_cap_tampered_and_failed() {
    let repo = init_git_repo();
    let root = repo.path();

    write_file(
        root,
        "prompts/pay.prompt.md",
        "# Pay\n\n## Dependencies\n\nNone.\n",
    );
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub fn pay() -> i64 { 1 }\n",
    );
    write_file(
        root,
        "pdd.json",
        r#"{
  "verify": {
    "test": "sh -c 'exit 0'",
    "paths": [
      {
        "id": "payments",
        "name": "Payment flow",
        "when": ["src/pay.rs"],
        "run": "sh -c 'exit 0'",
        "needs": []
      },
      {
        "id": "docker-path",
        "name": "Docker flow",
        "when": ["src/docker_svc.rs"],
        "run": "sh -c 'exit 0'",
        "needs": ["docker"]
      },
      {
        "id": "failing-path",
        "name": "Failing flow",
        "when": ["src/fail_mod.rs"],
        "run": "sh -c 'echo assertion failed >&2; exit 1'",
        "needs": []
      }
    ]
  }
}"#,
    );
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "base trusted config"]);

    // AC1: branch modifying mapped src/pay.rs -> Proved (exit 0)
    run_git(root, &["checkout", "-b", "feat-proved"]);
    write_file(
        root,
        "src/pay.rs",
        "// Prompt: prompts/pay.prompt.md\n\npub fn pay() -> i64 { 2 }\n",
    );
    run_git(root, &["add", "src/pay.rs"]);
    run_git(root, &["commit", "-m", "change pay"]);

    let out_ok = run_pdd_env(root, &["prove", "--base", "main", "--json"], &[]);
    assert_eq!(
        out_ok.status.code(),
        Some(0),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&out_ok.stdout),
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let v_ok: Value = serde_json::from_slice(&out_ok.stdout).unwrap();
    assert_eq!(v_ok["schema_version"], "pdd.prove.v1");
    assert_eq!(v_ok["mode"], "verify");
    assert_eq!(v_ok["outcome"], "Proved");

    // Security check: tampering working-tree pdd.json verify.paths -> refused as Not proved (exit 3)
    write_file(
        root,
        "pdd.json",
        r#"{"verify":{"test":"true","paths":[{"id":"payments","when":["**"],"run":"true"}]}}"#,
    );
    let out_tamper = run_pdd_env(root, &["prove", "--base", "main", "--json"], &[]);
    assert_eq!(out_tamper.status.code(), Some(3));
    let v_tamper: Value = serde_json::from_slice(&out_tamper.stdout).unwrap();
    assert_eq!(v_tamper["outcome"], "Not proved");
    assert!(!v_tamper["notProvedReasons"].as_array().unwrap().is_empty());
    run_git(root, &["checkout", "--", "pdd.json"]);

    // AC2a: unmapped production surface -> Not proved (exit 3)
    run_git(root, &["checkout", "main"]);
    run_git(root, &["checkout", "-b", "feat-unmapped"]);
    write_file(root, "src/orphan.rs", "pub fn orphan() {}\n");
    run_git(root, &["add", "src/orphan.rs"]);
    run_git(root, &["commit", "-m", "add orphan"]);

    let out_unmapped = run_pdd_env(root, &["prove", "--base", "main", "--json"], &[]);
    assert_eq!(out_unmapped.status.code(), Some(3));
    let v_un: Value = serde_json::from_slice(&out_unmapped.stdout).unwrap();
    assert_eq!(v_un["outcome"], "Not proved");
    assert!(!v_un["notProvedReasons"].as_array().unwrap().is_empty());
    assert!(v_un.get("not_proved_reasons").is_none());

    // AC2b: missing host capability (`docker` disabled via PDD_CAPABILITIES=!docker) -> Not proved (exit 3)
    run_git(root, &["checkout", "main"]);
    run_git(root, &["checkout", "-b", "feat-docker"]);
    write_file(root, "src/docker_svc.rs", "pub fn svc() {}\n");
    run_git(root, &["add", "src/docker_svc.rs"]);
    run_git(root, &["commit", "-m", "add docker svc"]);

    let out_cap = run_pdd_env(
        root,
        &["prove", "--base", "main", "--json"],
        &[("PDD_CAPABILITIES", "!docker")],
    );
    assert_eq!(out_cap.status.code(), Some(3));
    let v_cap: Value = serde_json::from_slice(&out_cap.stdout).unwrap();
    assert_eq!(v_cap["outcome"], "Not proved");

    // AC3: failing verify recipe -> Failed (exit 1)
    run_git(root, &["checkout", "main"]);
    run_git(root, &["checkout", "-b", "feat-fail"]);
    write_file(root, "src/fail_mod.rs", "pub fn f() {}\n");
    run_git(root, &["add", "src/fail_mod.rs"]);
    run_git(root, &["commit", "-m", "add failing mod"]);

    let out_fail = run_pdd_env(root, &["prove", "--base", "main", "--json"], &[]);
    assert_eq!(out_fail.status.code(), Some(1));
    let v_fail: Value = serde_json::from_slice(&out_fail.stdout).unwrap();
    assert_eq!(v_fail["outcome"], "Failed");
}

#[test]
fn prove_mode_b_worktrees_overlay_env_scrubbing_cleanup_and_all_outcomes() {
    let repo = init_git_repo();
    let root = repo.path();

    // Base commit: buggy code (`VALUE=500`)
    write_file(root, "src/val.txt", "500\n");
    write_file(
        root,
        "tests/check.sh",
        "#!/bin/sh\ntest \"$(cat src/val.txt)\" = \"500\"\n",
    );
    run_git(root, &["add", "."]);
    run_git(root, &["commit", "-m", "base buggy"]);

    // Fix branch: fixed code (`VALUE=200`) + regression test in working tree (uncommitted overlay!)
    run_git(root, &["checkout", "-b", "fix-bug"]);
    write_file(root, "src/val.txt", "200\n");
    run_git(root, &["add", "src/val.txt"]);
    run_git(root, &["commit", "-m", "fix value to 200"]);

    // Uncommitted regression test asserting VIRTUAL_ENV is scrubbed AND val.txt == 200
    write_file(
        root,
        "tests/check.sh",
        "#!/bin/sh\n\
if [ -n \"$VIRTUAL_ENV\" ] || [ -n \"$AWS_SECRET_ACCESS_KEY\" ]; then\n\
  echo \"LEAKED_ENV\" >&2\n\
  exit 1\n\
fi\n\
v=$(cat src/val.txt)\n\
if [ \"$v\" != \"200\" ]; then\n\
  echo \"assertion failed: expected 200 got $v\" >&2\n\
  exit 1\n\
fi\n\
exit 0\n",
    );

    // AC4a: Bug-contrast Proved (exit 0) + VIRTUAL_ENV scrubbed + --setup works
    let out_proved = run_pdd_env(
        root,
        &[
            "prove",
            "--base",
            "main",
            "--setup",
            "test -f src/val.txt",
            "--test",
            "sh tests/check.sh",
            "--expect",
            "expected 200",
            "--json",
        ],
        &[
            ("VIRTUAL_ENV", "/fake/venv"),
            ("AWS_SECRET_ACCESS_KEY", "super-secret"),
        ],
    );
    assert_eq!(
        out_proved.status.code(),
        Some(0),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&out_proved.stdout),
        String::from_utf8_lossy(&out_proved.stderr)
    );
    let vp: Value = serde_json::from_slice(&out_proved.stdout).unwrap();
    assert_eq!(vp["schema_version"], "pdd.prove.v1");
    assert_eq!(vp["mode"], "bug-contrast");
    assert_eq!(vp["outcome"], "Proved");
    assert_eq!(vp["reason"], "proved");

    // Verify ZERO leftover temporary worktrees!
    let wt_list = run_git(root, &["worktree", "list", "--porcelain"]);
    assert_eq!(
        wt_list.matches("worktree ").count(),
        1,
        "leftover worktrees detected:\n{wt_list}"
    );

    // AC4b: wrong-reason (exit 3) when expect text is not in base output
    let out_wrong = run_pdd_env(
        root,
        &[
            "prove",
            "--base",
            "main",
            "--test",
            "sh tests/check.sh",
            "--expect",
            "DIFFERENT_TEXT",
            "--json",
        ],
        &[],
    );
    assert_eq!(out_wrong.status.code(), Some(3));
    let vw: Value = serde_json::from_slice(&out_wrong.stdout).unwrap();
    assert_eq!(vw["outcome"], "Not proved");
    assert_eq!(vw["reason"], "wrong-reason");

    // AC4c: setup-error (exit 3) even when --expect substring appears in stderr
    let out_setup = run_pdd_env(
        root,
        &[
            "prove",
            "--base",
            "main",
            "--test",
            "sh -c 'echo \"error[E0432]: expected 200 missing\" >&2; exit 1'",
            "--expect",
            "expected 200",
            "--json",
        ],
        &[],
    );
    assert_eq!(out_setup.status.code(), Some(3));
    let vs: Value = serde_json::from_slice(&out_setup.stdout).unwrap();
    assert_eq!(vs["outcome"], "Not proved");
    assert_eq!(vs["reason"], "setup-error");

    // AC4d: head-fails (exit 1)
    let out_hf = run_pdd_env(
        root,
        &[
            "prove",
            "--base",
            "main",
            "--test",
            "sh -c 'echo \"expected 200\" >&2; exit 1'",
            "--expect",
            "expected 200",
            "--json",
        ],
        &[],
    );
    assert_eq!(out_hf.status.code(), Some(1));
    let vhf: Value = serde_json::from_slice(&out_hf.stdout).unwrap();
    assert_eq!(vhf["outcome"], "Failed");
    assert_eq!(vhf["reason"], "head-fails");

    // AC4e: base-passes (exit 1)
    let out_bp = run_pdd_env(
        root,
        &[
            "prove",
            "--base",
            "main",
            "--test",
            "sh -c 'exit 0'",
            "--expect",
            "expected 200",
            "--json",
        ],
        &[],
    );
    assert_eq!(out_bp.status.code(), Some(1));
    let vbp: Value = serde_json::from_slice(&out_bp.stdout).unwrap();
    assert_eq!(vbp["outcome"], "Failed");
    assert_eq!(vbp["reason"], "base-passes");

    // AC4f: --overlay GLOB overlays non-test fixture file onto base worktree
    write_file(root, "fixtures/expected_val.txt", "200\n");
    let out_ov = run_pdd_env(
        root,
        &[
            "prove",
            "--base",
            "main",
            "--overlay",
            "fixtures/**",
            "--test",
            "sh -c 'want=$(cat fixtures/expected_val.txt); got=$(cat src/val.txt); if [ \"$got\" != \"$want\" ]; then echo \"expected 200\" >&2; exit 1; fi'",
            "--expect",
            "expected 200",
            "--json",
        ],
        &[],
    );
    assert_eq!(
        out_ov.status.code(),
        Some(0),
        "overlay stdout={} stderr={}",
        String::from_utf8_lossy(&out_ov.stdout),
        String::from_utf8_lossy(&out_ov.stderr)
    );
    let v_ov: Value = serde_json::from_slice(&out_ov.stdout).unwrap();
    assert_eq!(v_ov["outcome"], "Proved");
    assert!(v_ov["overlayPaths"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p == "fixtures/expected_val.txt"));

    // Verify ZERO leftover temporary worktrees after all failure modes!
    let wt_list_after = run_git(root, &["worktree", "list", "--porcelain"]);
    assert_eq!(
        wt_list_after.matches("worktree ").count(),
        1,
        "leftover worktrees after failure modes:\n{wt_list_after}"
    );

    // AC5: invalid timeout / blank expect -> exit 2
    let out_bad_t = run_pdd_env(root, &["prove", "--timeout", "0", "--json"], &[]);
    assert_eq!(out_bad_t.status.code(), Some(2));
}

#[test]
fn polyglot_runner_parsers_and_process_group_timeout_kill() {
    use pdd_core::core::prove::polyglot::{
        parse_cargo_test_output, parse_go_test_json, parse_junit_xml,
        parse_pytest_or_vitest_output, parse_tap_output,
    };
    use pdd_core::{exec_shell_command, PROVE_OUTPUT_CAP_BYTES};
    use std::time::Duration;

    // TAP v13
    let tap_ok = parse_tap_output("TAP version 13\nok 1 - a\nok 2 - b\n1..2\n", 0);
    assert!(tap_ok.ok && tap_ok.total == 2 && tap_ok.passed == 2);
    let tap_skip = parse_tap_output("ok 1 - a # SKIP\n", 0);
    assert!(!tap_skip.ok && tap_skip.skipped == 1);

    // JUnit XML (valid vs XXE DOCTYPE rejection)
    let junit_ok = parse_junit_xml(
        "<testsuite><testcase name=\"t1\"/><testcase name=\"t2\"/></testsuite>",
        0,
    );
    assert!(junit_ok.ok && junit_ok.passed == 2);
    let junit_xxe = parse_junit_xml(
        "<!DOCTYPE foo [<!ENTITY xxe SYSTEM \"file:///etc/passwd\">]><testsuite><testcase name=\"t1\"/></testsuite>",
        0,
    );
    assert!(!junit_xxe.ok && junit_xxe.total == 0);

    // Go test -json
    let go_ok = parse_go_test_json(
        "{\"Action\":\"pass\",\"Test\":\"TestA\"}\n{\"Action\":\"pass\",\"Test\":\"TestB\"}\n",
        0,
    );
    assert!(go_ok.ok && go_ok.passed == 2);

    // Cargo test summary
    let cargo_ok = parse_cargo_test_output(
        "test result: ok. 5 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n",
        0,
    );
    assert!(cargo_ok.ok && cargo_ok.passed == 5);
    let cargo_zero = parse_cargo_test_output("test result: ok. 0 passed; 0 failed; 0 ignored\n", 0);
    assert!(!cargo_zero.ok);

    // pytest / vitest summary
    let py_ok = parse_pytest_or_vitest_output("3 passed in 0.12s\n", "", 0);
    assert!(py_ok.ok && py_ok.passed == 3);

    // Real OS process-group timeout kills sleeping child cleanly
    let tmp = TempDir::new().unwrap();
    let res = exec_shell_command(
        tmp.path(),
        "sleep 30",
        Duration::from_millis(150),
        PROVE_OUTPUT_CAP_BYTES,
    )
    .expect("timeout command returned None");
    assert!(res.timed_out, "expected timed_out=true");
}
