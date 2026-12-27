//! End-to-end `pdd` CLI integration tests for Live-Local P0:
//! - `pdd doctor` plain & JSON checklist (read-only)
//! - Repo approval flow & `auto_approve = true` profile
//! - Invalid declarations (`mounts`, `real`, `test-api`, duplicate keys) -> exit 2
//! - `--unsafe-no-sandbox` host credential / auto_approve / prove / profile refusal -> exit 2
//! - Optional `--command-manifest` narrowing & fresh write confirmation
//! - Clause × Runtime-Part coverage matrix, `Failed` (1) vs `Not proved` (3) vs `Proved` (0)

use crate::cloud_stub::EphemeralCloudOkStub;
use serde_json::Value;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use tempfile::tempdir;

fn init_repo(root: &Path, pdd_json: &str) {
    fs::create_dir_all(root).unwrap();
    for args in [
        &["init", "-q"][..],
        &["config", "user.name", "Test User"],
        &["config", "user.email", "test@example.com"],
    ] {
        assert!(Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    fs::write(root.join("pdd.json"), pdd_json).unwrap();
    fs::write(root.join("app.txt"), "ok\n").unwrap();
    for args in [&["add", "."][..], &["commit", "-qm", "init"]] {
        assert!(Command::new("git")
            .current_dir(root)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
}

fn run_pdd_with_stdin(
    repo: &Path,
    home: &Path,
    state: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
    stdin_bytes: Option<&[u8]>,
) -> (i32, String, String) {
    let _cloud = (args.first().copied() == Some("doctor")).then(EphemeralCloudOkStub::start);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(repo)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state);
    if let Some(ref cloud) = _cloud {
        cmd.env("PDD_ACCOUNTS_URL", &cloud.origin);
    }
    cmd.env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("SSH_AUTH_SOCK")
        .env_remove("AWS_ACCESS_KEY_ID")
        .env_remove("AWS_SECRET_ACCESS_KEY")
        .env_remove("AWS_SESSION_TOKEN")
        .env_remove("OPENAI_API_KEY")
        .env_remove("ANTHROPIC_API_KEY")
        .env_remove("CI")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }
    let mut child = cmd.spawn().unwrap();
    if let Some(bytes) = stdin_bytes {
        if let Some(mut stdin) = child.stdin.take() {
            let _ = stdin.write_all(bytes);
        }
    }
    let out = child.wait_with_output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn doctor_renders_plain_and_json_checklist_without_running_repo_code() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    init_repo(
        &repo,
        r#"{
  "needs": {
    "sh": {"kind": "tool", "binary": "sh"},
    "missing_xyz": {"kind": "tool", "binary": "definitely_missing_bin_9999"},
    "badpg": {"kind": "spawn", "image": "postgres", "mounts": ["/tmp"]}
  },
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  }
}"#,
    );

    let (code, stdout, stderr) = run_pdd_with_stdin(&repo, &home, &state, &["doctor"], &[], None);
    assert_eq!(code, 1, "{stdout}{stderr}");
    assert!(stdout.contains("PDD handles automatically:"), "{stdout}");
    assert!(stdout.contains("Use installed sh."), "{stdout}");
    assert!(stdout.contains("You need to do once:"), "{stdout}");
    assert!(stdout.contains("Install missing_xyz."), "{stdout}");
    assert!(stdout.contains("Invalid local need: badpg."), "{stdout}");
    assert!(
        stdout.contains("Approve this repo for local proof. Run pdd test in a terminal."),
        "{stdout}"
    );
    assert!(stdout.contains("Optional:"), "{stdout}");
    assert!(
        stdout.contains("Use --command-manifest to narrow local commands."),
        "{stdout}"
    );
    assert!(!stdout.contains("Start and remove badpg."), "{stdout}");

    let (jcode, jout, jerr) =
        run_pdd_with_stdin(&repo, &home, &state, &["doctor", "--json"], &[], None);
    assert_eq!(jcode, 1, "{jout}{jerr}");
    let doc: Value = serde_json::from_str(jout.trim()).unwrap();
    let cl = &doc["checklist"];
    assert!(cl["automatic"]
        .as_array()
        .unwrap()
        .iter()
        .any(|v| v == "Use installed sh."));
    assert!(cl["once"]
        .as_array()
        .unwrap()
        .iter()
        .any(|v| v == "Invalid local need: badpg."));
    let optional_arr = cl["optional"].as_array().unwrap();
    assert!(optional_arr
        .iter()
        .any(|v| v == "Use --command-manifest to narrow local commands."));
    if pdd_core::live_local::linux_bwrap_blocked_by_apparmor() {
        assert!(
            optional_arr
                .iter()
                .any(|v| v == pdd_core::live_local::UBUNTU_BWRAP_APPARMOR_FIX),
            "Ubuntu AppArmor bwrap guidance must appear in doctor optional checklist: {optional_arr:?}"
        );
    }
    // Doctor stayed strictly read-only: no live-local state files written.
    assert!(!state.join("live-local").exists());
}

#[test]
fn test_live_local_enforces_approval_auto_approve_and_missing_tool_gates() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    init_repo(
        &repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "test -f app.txt"}]}
}"#,
    );

    // 1. Unapproved non-interactive run -> exit 3, exact stderr, zero sandbox calls.
    let (c1, out1, err1) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--json"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "0")],
        Some(b"yes\n"),
    );
    assert_eq!(c1, 3, "{out1}{err1}");
    assert_eq!(
        err1,
        "Local proof is not ready. Run pdd doctor, or pass --mock for simulated-only runs.\n"
    );
    let j1: Value = serde_json::from_str(out1.trim()).unwrap();
    assert_eq!(j1["live_local"]["outcome"], "Not proved");
    assert_eq!(
        j1["live_local"]["coverage"]["check"]["status"],
        "Not proved"
    );

    // 1b. `--json` suppresses interactive approval prompting even when terminal is interactive!
    let (c1b, out1b, err1b) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--json"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\n"),
    );
    assert_eq!(c1b, 3, "{out1b}{err1b}");
    assert!(!err1b.contains("Approve this repo"), "got: {err1b}");

    // 2. Interactive plain run answering "yes" -> prompts, saves approval outside repo, runs inside real sandbox, exits 0!
    let (c2, out2, err2) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\n"),
    );
    assert_eq!(c2, 0, "{out2}{err2}");
    assert_eq!(err2, "Approve this repo for sandboxed local proof? [y/N]\n");
    assert!(out2.contains("Proved"), "{out2}");
    assert!(
        out2.contains("check | app: Live-local | Live-local"),
        "{out2}"
    );

    // 3. Subsequent run reuses saved approval with ZERO prompt!
    let (c3, out3, err3) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--json"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        None,
    );
    assert_eq!(c3, 0, "{out3}{err3}");
    assert!(
        err3.is_empty(),
        "expected no prompt on approved repo: {err3}"
    );

    // 4a. Fresh state with unsigned profile.toml auto_approve = true fails closed and queues!
    let state2 = tmp.path().join("state2");
    fs::create_dir_all(state2.join("live-local")).unwrap();
    fs::write(
        state2.join("live-local/profile.toml"),
        "auto_approve = true\n",
    )
    .unwrap();
    let (c4a, out4a, err4a) = run_pdd_with_stdin(
        &repo,
        &home,
        &state2,
        &["test", "my-app", "--json"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "0"),
            ("PDD_LIVE_LOCAL_REPO_OWNER", "promptdriven"),
        ],
        None,
    );
    assert_eq!(c4a, 3, "{out4a}{err4a}");
    assert!(
        err4a.contains("Queued for approval. Run pdd approvals."),
        "expected queued diagnostic for unsigned auto_approve: {err4a}"
    );

    // 4b. Passkey-signed `pdd auto-approve on --owner promptdriven` runs cleanly with zero prompt!
    let (c_on, out_on, err_on) = run_pdd_with_stdin(
        &repo,
        &home,
        &state2,
        &["auto-approve", "on", "--owner", "promptdriven"],
        &[("PDD_TEST_PASSKEY_SIGNED", "1")],
        None,
    );
    assert_eq!(c_on, 0, "{out_on}{err_on}");
    let (c4b, out4b, err4b) = run_pdd_with_stdin(
        &repo,
        &home,
        &state2,
        &["test", "my-app", "--json"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "0"),
            ("PDD_LIVE_LOCAL_REPO_OWNER", "promptdriven"),
        ],
        None,
    );
    assert_eq!(c4b, 0, "{out4b}{err4b}");
    assert!(err4b.is_empty(), "{err4b}");
}

#[test]
fn invalid_declarations_and_forbidden_unsafe_no_sandbox_exit_2() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    // 1. Invalid needs (custom mount, kind=real, kind=test-api, duplicate keys) all exit 2.
    let invalid_configs = [
        r#"{"needs":{"pg":{"kind":"spawn","image":"postgres","mounts":["/tmp"]}}}"#,
        r#"{"needs":{"api":{"kind":"real","binary":"curl"}}}"#,
        r#"{"needs":{"api":{"kind":"test-api"}}}"#,
        r#"{"needs":{"sh":{"kind":"tool","binary":"sh"},"sh":{"kind":"tool","binary":"sh"}}}"#,
    ];
    for (idx, cfg) in invalid_configs.iter().enumerate() {
        let repo = tmp.path().join(format!("bad-{idx}"));
        init_repo(&repo, cfg);
        let (code, stdout, stderr) =
            run_pdd_with_stdin(&repo, &home, &state, &["test", "my-app"], &[], None);
        assert_eq!(code, 2, "case {idx}: stdout={stdout} stderr={stderr}");
        assert!(stdout.is_empty());
    }

    // 2. --unsafe-no-sandbox is rejected (exit 2) on credentialed host, auto_approve, prove, and profile setting.
    let valid_repo = tmp.path().join("valid");
    init_repo(
        &valid_repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}},
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "true"}]}
}"#,
    );

    // 2a. With GH_TOKEN -> exit 2
    let (c_gh, _, e_gh) = run_pdd_with_stdin(
        &valid_repo,
        &home,
        &state,
        &["test", "my-app", "--unsafe-no-sandbox"],
        &[("GH_TOKEN", "gho_fake_token")],
        None,
    );
    assert_eq!(c_gh, 2, "{e_gh}");
    assert!(e_gh.contains("--unsafe-no-sandbox is forbidden"), "{e_gh}");

    // 2b. With ~/.ssh/id_ed25519 -> exit 2
    let ssh_home = tmp.path().join("ssh-home");
    fs::create_dir_all(ssh_home.join(".ssh")).unwrap();
    fs::write(ssh_home.join(".ssh/id_ed25519"), "dummy").unwrap();
    let (c_ssh, _, e_ssh) = run_pdd_with_stdin(
        &valid_repo,
        &ssh_home,
        &state,
        &["test", "my-app", "--unsafe-no-sandbox"],
        &[],
        None,
    );
    assert_eq!(c_ssh, 2, "{e_ssh}");

    // 2c. With auto_approve = true -> exit 2
    let auto_state = tmp.path().join("auto-state");
    fs::create_dir_all(auto_state.join("live-local")).unwrap();
    fs::write(
        auto_state.join("live-local/profile.toml"),
        "auto_approve = true\n",
    )
    .unwrap();
    let (c_auto, _, e_auto) = run_pdd_with_stdin(
        &valid_repo,
        &home,
        &auto_state,
        &["test", "my-app", "--unsafe-no-sandbox"],
        &[],
        None,
    );
    assert_eq!(c_auto, 2, "{e_auto}");

    // 2d. Under `pdd prove --unsafe-no-sandbox` -> exit 2
    let (c_prove, _, e_prove) = run_pdd_with_stdin(
        &valid_repo,
        &home,
        &state,
        &["prove", "--unsafe-no-sandbox"],
        &[],
        None,
    );
    assert_eq!(c_prove, 2, "{e_prove}");

    // 2e. Profile setting `unsafe_no_sandbox = true` -> exit 2
    let prof_state = tmp.path().join("prof-state");
    fs::create_dir_all(prof_state.join("live-local")).unwrap();
    fs::write(
        prof_state.join("live-local/profile.toml"),
        "unsafe_no_sandbox = true\n",
    )
    .unwrap();
    let (c_prof, _, e_prof) = run_pdd_with_stdin(
        &valid_repo,
        &home,
        &prof_state,
        &["test", "my-app"],
        &[],
        None,
    );
    assert_eq!(c_prof, 2, "{e_prof}");
    assert!(e_prof.contains("unsafe_no_sandbox"), "{e_prof}");
}

#[test]
fn optional_command_manifest_narrows_needs_and_requires_fresh_write_confirmation() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    // 1. Manifest excluding declared tool `sh` -> exit 3 with exact blocked line.
    init_repo(
        &repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}},
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "true"}]}
}"#,
    );
    let mut state_env = std::collections::BTreeMap::new();
    state_env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(&repo),
        &state_env,
    )
    .unwrap();
    let excl_manifest = tmp.path().join("exclude.json");
    fs::write(&excl_manifest, r#"{"needs": []}"#).unwrap();
    let (c1, o1, e1) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--command-manifest",
            excl_manifest.to_str().unwrap(),
            "--json",
        ],
        &[],
        None,
    );
    assert_eq!(c1, 3, "{o1}{e1}");
    assert_eq!(e1, "PDD blocked tool sh: excluded by --command-manifest.\n");

    // 2. Legacy manifest-only write command requires --allow-live-writes AND fresh terminal yes!
    let legacy_repo = tmp.path().join("legacy");
    init_repo(&legacy_repo, "{}");
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(&legacy_repo),
        &state_env,
    )
    .unwrap();
    let write_manifest = tmp.path().join("write.json");
    fs::write(
        &write_manifest,
        r#"{"commands":[{"id":"sh","binary":"sh","args":["-c","echo ok"],"mode":"write","clause":"check","part":"app"}]}"#,
    )
    .unwrap();

    // Without --allow-live-writes -> blocked (exit 3)
    let (c2, _, e2) = run_pdd_with_stdin(
        &legacy_repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--command-manifest",
            write_manifest.to_str().unwrap(),
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\n"),
    );
    assert_eq!(c2, 3, "{e2}");
    assert_eq!(
        e2,
        "PDD blocked tool sh: sandboxed write requires fresh confirmation.\n"
    );

    // With --allow-live-writes + fresh "yes\n" (plain terminal mode) -> runs inside sandbox and exits 0!
    let (c3, o3, e3) = run_pdd_with_stdin(
        &legacy_repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--command-manifest",
            write_manifest.to_str().unwrap(),
            "--allow-live-writes",
        ],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\n"),
    );
    assert_eq!(c3, 0, "{o3}{e3}");
    assert_eq!(e3, "Allow this sandboxed write? [y/N]\n");

    // Second run with empty stdin MUST NOT reuse confirmation -> exit 3!
    let (c4, _, e4) = run_pdd_with_stdin(
        &legacy_repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--command-manifest",
            write_manifest.to_str().unwrap(),
            "--allow-live-writes",
        ],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b""),
    );
    assert_eq!(c4, 3, "{e4}");
    assert_eq!(
        e4,
        "Allow this sandboxed write? [y/N]\nPDD blocked tool sh: sandboxed write requires fresh confirmation.\n"
    );

    // With `--json`, interactive write prompt is suppressed (blocked without prompting) -> exit 3!
    let (c5, _, e5) = run_pdd_with_stdin(
        &legacy_repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--command-manifest",
            write_manifest.to_str().unwrap(),
            "--allow-live-writes",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\n"),
    );
    assert_eq!(c5, 3, "{e5}");
    assert_eq!(
        e5,
        "PDD blocked tool sh: sandboxed write requires fresh confirmation.\n"
    );
}

#[test]
fn multi_part_coverage_weakest_part_and_failure_precedence() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    let mut state_env = std::collections::BTreeMap::new();
    state_env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());

    // 1. Complete multi-part pass -> Proved, exit 0, exact plain coverage table.
    let ok_repo = tmp.path().join("ok-multi");
    init_repo(
        &ok_repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {
    "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {
    "checks": [
      {"id": "sync:app", "when": ["**"], "run": "test \"$PDD_PART\" = app"},
      {"id": "sync:worker", "when": ["**"], "run": "test \"$PDD_PART\" = worker"}
    ]
  }
}"#,
    );
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(&ok_repo),
        &state_env,
    )
    .unwrap();
    let (c1, o1, e1) = run_pdd_with_stdin(&ok_repo, &home, &state, &["test", "my-app"], &[], None);
    assert_eq!(c1, 0, "{o1}{e1}");
    assert!(o1.contains("Proved"), "{o1}");
    assert!(
        o1.contains("sync | app: Live-local | worker: Live-local | Live-local"),
        "{o1}"
    );

    // 2. Partial proof (worker check missing) -> Not proved, exit 3.
    let partial_repo = tmp.path().join("partial-multi");
    init_repo(
        &partial_repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {
    "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {
    "checks": [
      {"id": "sync:app", "when": ["**"], "run": "true"}
    ]
  }
}"#,
    );
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(&partial_repo),
        &state_env,
    )
    .unwrap();
    let (c2, o2, e2) = run_pdd_with_stdin(
        &partial_repo,
        &home,
        &state,
        &["test", "my-app", "--json"],
        &[],
        None,
    );
    assert_eq!(c2, 3, "{o2}{e2}");
    let j2: Value = serde_json::from_str(o2.trim()).unwrap();
    assert_eq!(j2["live_local"]["outcome"], "Not proved");
    assert_eq!(
        j2["live_local"]["coverage"]["sync"]["parts"]["app"],
        "Live-local"
    );
    assert_eq!(
        j2["live_local"]["coverage"]["sync"]["parts"]["worker"],
        "Not proved"
    );
    assert_eq!(j2["live_local"]["coverage"]["sync"]["status"], "Not proved");

    // 3. Real assertion failure on app while worker is unproved -> Failed, exit 1 (sync still Not proved).
    let fail_repo = tmp.path().join("fail-multi");
    init_repo(
        &fail_repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {
    "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {
    "checks": [
      {"id": "sync:app", "when": ["**"], "run": "exit 1"}
    ]
  }
}"#,
    );
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(&fail_repo),
        &state_env,
    )
    .unwrap();
    let (c3, o3, e3) = run_pdd_with_stdin(
        &fail_repo,
        &home,
        &state,
        &["test", "my-app", "--json"],
        &[],
        None,
    );
    assert_eq!(c3, 1, "{o3}{e3}");
    let j3: Value = serde_json::from_str(o3.trim()).unwrap();
    assert_eq!(j3["live_local"]["outcome"], "Failed");
    assert_eq!(j3["live_local"]["coverage"]["sync"]["status"], "Not proved");
}

#[test]
fn default_live_mock_opt_in_conflicts_and_retired_live_local_flag() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    init_repo(
        &repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "test -f app.txt"}]}
}"#,
    );
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    fs::write(
        repo.join("prompts/app.prompt.md"),
        "# App\n\nReturns ok.\n\n## Rules\n\n### `ping`\n\nReturn `{\"ok\": true}`.\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/my-app.md"),
        "# My app\n\nAs a user, I want ping to return ok, so that health checks work.\n\n## Acceptance criteria\n\n1. **ping-ok** `ping` returns ok true.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/my-app.json"),
        r#"{"entry_path":"prompts/app.prompt.md","steps":[{"id":"s1","op":"ping","input":{},"checks":{"ping-ok":[["result","/ok","=",true]]}}]}"#,
    )
    .unwrap();
    for args in [&["add", "."][..], &["commit", "-qm", "add story"]] {
        assert!(Command::new("git")
            .current_dir(&repo)
            .args(args)
            .status()
            .unwrap()
            .success());
    }

    // 1. Plain `pdd test my-app --json` defaults to real local execution (unapproved -> exit 3).
    let (c_def, o_def, e_def) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--json"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "0")],
        None,
    );
    assert_eq!(c_def, 3, "{o_def}{e_def}");
    assert_eq!(
        e_def,
        "Local proof is not ready. Run pdd doctor, or pass --mock for simulated-only runs.\n"
    );

    // 2. `pdd test my-app --mock --files --json` skips local sandbox/approval gate cleanly!
    let (c_mock_files, o_mock_files, e_mock_files) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--mock", "--files", "--json"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "0"),
            ("PDD_NO_UPDATE_CHECK", "1"),
        ],
        None,
    );
    assert_eq!(c_mock_files, 0, "{o_mock_files}{e_mock_files}");
    assert!(
        !e_mock_files.contains("Local proof is not ready"),
        "mock mode must skip local sandbox gate: {e_mock_files}"
    );

    // 3. Contradictory `--mock` + local proof options exit 2 across test, try, and prove.
    let conflicts: &[&[&str]] = &[
        &["test", "my-app", "--mock", "--sandbox", "vm"],
        &["test", "my-app", "--mock", "--real", "sh"],
        &["test", "my-app", "--mock", "--command-manifest", "m.json"],
        &["test", "my-app", "--mock", "--allow-live-writes"],
        &["test", "my-app", "--mock", "--dangerously-skip-permissions"],
        &["test", "my-app", "--mock", "--agent-sandbox"],
        &["test", "my-app", "--mock", "--unsafe-no-sandbox"],
        &[".", "--mock", "--sandbox", "vm"],
        &[".", "--mock", "--real", "sh"],
        &["prove", "--mock", "--sandbox", "vm"],
        &["prove", "--mock", "--check-mutations"],
        &["prove", "--mock", "--dangerously-skip-permissions"],
    ];
    for argv in conflicts {
        let (code, stdout, stderr) = run_pdd_with_stdin(&repo, &home, &state, argv, &[], None);
        assert_eq!(code, 2, "{argv:?}: stdout={stdout} stderr={stderr}");
        assert!(stdout.is_empty(), "{argv:?}: stdout={stdout}");
        assert!(!stderr.trim().is_empty(), "{argv:?}: expected stderr");
    }

    // 4. Retired `--live-local` exits 2 with clear guidance across test, prove, and direct run.
    let retired: &[&[&str]] = &[
        &["test", "my-app", "--live-local"],
        &["test", "--mock", "--live-local"],
        &["prove", "--live-local"],
        &[".", "--live-local"],
        &["--live-local", "."],
        &["prompts/app.prompt.md", "--live-local"],
    ];
    for argv in retired {
        let (code, stdout, stderr) = run_pdd_with_stdin(&repo, &home, &state, argv, &[], None);
        assert_eq!(code, 2, "{argv:?}: stdout={stdout} stderr={stderr}");
        assert!(stdout.is_empty(), "{argv:?}: stdout={stdout}");
        assert!(
            stderr.contains("--live-local was removed"),
            "{argv:?}: stderr={stderr}"
        );
    }

    // 5. `pdd prove --mock --json` skips sandbox execution and honestly reports Not proved (exit 3).
    let (c_pm, o_pm, e_pm) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["prove", "--mock", "--json"],
        &[("PDD_NO_UPDATE_CHECK", "1")],
        None,
    );
    assert_eq!(c_pm, 3, "{o_pm}{e_pm}");
    let rec: Value = serde_json::from_str(o_pm.trim()).unwrap();
    assert_eq!(rec["outcome"], "Not proved");
    assert_eq!(rec["live_local"]["outcome"], "Not proved");
    assert_eq!(
        rec["live_local"]["reasons"]["check"],
        "Skipped local proof (--mock)."
    );

    // 6. Help text surfaces `--mock` and omits retired `--live-local`.
    for argv in [
        &["test", "--help"][..],
        &["test", "--help", "--all"],
        &["prove", "--help"],
        &[".", "--help"],
        &[".", "--help", "--all"],
    ] {
        let (code, stdout, stderr) = run_pdd_with_stdin(&repo, &home, &state, argv, &[], None);
        assert_eq!(code, 0, "{argv:?}: {stderr}");
        assert!(
            stdout.contains("--mock"),
            "{argv:?} should surface --mock:\n{stdout}"
        );
        assert!(
            !stdout.contains("--live-local"),
            "{argv:?} must not advertise retired --live-local:\n{stdout}"
        );
    }
}
