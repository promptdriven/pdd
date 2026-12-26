//! End-to-end `pdd` CLI integration tests for Live-Local P0:
//! - `pdd doctor` plain & JSON checklist (read-only)
//! - Repo approval flow & `auto_approve = true` profile
//! - Invalid declarations (`mounts`, `real`, `test-api`, duplicate keys) -> exit 2
//! - `--unsafe-no-sandbox` host credential / auto_approve / prove / profile refusal -> exit 2
//! - Optional `--command-manifest` narrowing & fresh write confirmation
//! - Clause × Runtime-Part coverage matrix, `Failed` (1) vs `Not proved` (3) vs `Proved` (0)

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
    let _cloud = EphemeralCloudOkStub::start();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(repo)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state)
        .env("PDD_ACCOUNTS_URL", &_cloud.origin)
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("SSH_AUTH_SOCK")
        .env_remove("AWS_ACCESS_KEY_ID")
        .env_remove("AWS_SECRET_ACCESS_KEY")
        .env_remove("AWS_SESSION_TOKEN")
        .env_remove("OPENAI_API_KEY")
        .env_remove("ANTHROPIC_API_KEY")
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
        stdout
            .contains("Approve this repo for live-local. Run pdd test --live-local in a terminal."),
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
        &["test", "my-app", "--live-local", "--json"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "0")],
        Some(b"yes\n"),
    );
    assert_eq!(c1, 3, "{out1}{err1}");
    assert_eq!(err1, "Live-local is not ready. Run pdd doctor.\n");
    let j1: Value = serde_json::from_str(out1.trim()).unwrap();
    assert_eq!(j1["live_local"]["outcome"], "Not proved");
    assert_eq!(
        j1["live_local"]["coverage"]["check"]["status"],
        "Not proved"
    );

    // 2. Interactive run answering "yes" -> prompts, saves approval outside repo, runs inside real sandbox, exits 0!
    let (c2, out2, err2) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--live-local", "--json"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\n"),
    );
    assert_eq!(c2, 0, "{out2}{err2}");
    assert_eq!(err2, "Approve this repo for sandboxed local proof? [y/N]\n");
    let j2: Value = serde_json::from_str(out2.trim()).unwrap();
    assert_eq!(j2["live_local"]["outcome"], "Proved");
    assert_eq!(
        j2["live_local"]["coverage"]["check"]["parts"]["app"],
        "Live-local"
    );

    // 3. Subsequent run reuses saved approval with ZERO prompt!
    let (c3, out3, err3) = run_pdd_with_stdin(
        &repo,
        &home,
        &state,
        &["test", "my-app", "--live-local", "--json"],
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
        &["test", "my-app", "--live-local", "--json"],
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
        &["test", "my-app", "--live-local", "--json"],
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
        let (code, stdout, stderr) = run_pdd_with_stdin(
            &repo,
            &home,
            &state,
            &["test", "my-app", "--live-local"],
            &[],
            None,
        );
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
        &["test", "my-app", "--live-local", "--unsafe-no-sandbox"],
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
        &["test", "my-app", "--live-local", "--unsafe-no-sandbox"],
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
        &["test", "my-app", "--live-local", "--unsafe-no-sandbox"],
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
        &["test", "my-app", "--live-local"],
        &[],
        None,
    );
    assert_eq!(c_prof, 2, "{e_prof}");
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
            "--live-local",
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
            "--live-local",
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

    // With --allow-live-writes + fresh "yes\n" -> runs inside sandbox and exits 0!
    let (c3, o3, e3) = run_pdd_with_stdin(
        &legacy_repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--live-local",
            "--command-manifest",
            write_manifest.to_str().unwrap(),
            "--allow-live-writes",
            "--json",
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
            "--live-local",
            "--command-manifest",
            write_manifest.to_str().unwrap(),
            "--allow-live-writes",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b""),
    );
    assert_eq!(c4, 3, "{e4}");
    assert_eq!(
        e4,
        "Allow this sandboxed write? [y/N]\nPDD blocked tool sh: sandboxed write requires fresh confirmation.\n"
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
    let (c1, o1, e1) = run_pdd_with_stdin(
        &ok_repo,
        &home,
        &state,
        &["test", "my-app", "--live-local"],
        &[],
        None,
    );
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
        &["test", "my-app", "--live-local", "--json"],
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
        &["test", "my-app", "--live-local", "--json"],
        &[],
        None,
    );
    assert_eq!(c3, 1, "{o3}{e3}");
    let j3: Value = serde_json::from_str(o3.trim()).unwrap();
    assert_eq!(j3["live_local"]["outcome"], "Failed");
    assert_eq!(j3["live_local"]["coverage"]["sync"]["status"], "Not proved");
}

struct EphemeralCloudOkStub {
    origin: String,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    handle: Option<std::thread::JoinHandle<()>>,
}

impl EphemeralCloudOkStub {
    fn start() -> Self {
        use std::io::{Read as _, Write as _};
        use std::sync::atomic::Ordering;
        let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("bind cloud stub");
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stop_c = std::sync::Arc::clone(&stop);
        let handle = std::thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut s, _)) => {
                        let _ = s.set_nonblocking(false);
                        let _ = s.set_read_timeout(Some(std::time::Duration::from_millis(200)));
                        let mut buf = [0u8; 512];
                        let _ = s.read(&mut buf);
                        let _ = s.write_all(
                            b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                        );
                        let _ = s.flush();
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        std::thread::sleep(std::time::Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            origin: format!("http://{addr}"),
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for EphemeralCloudOkStub {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}
