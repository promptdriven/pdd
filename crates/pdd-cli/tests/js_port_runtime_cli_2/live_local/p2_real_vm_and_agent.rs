//! End-to-end Live-Local P2 (`#4305`) integration tests:
//! - `real` needs & `--real <need>`: target/limits display, rejects stdin `y`/`yes` (exit 3),
//!   admits verified passkey/biometric auth, enforces rolling 24h grant cap even when `pdd.json`
//!   omits `max_calls_per_24h`, unknown kinds fail closed, `pdd doctor` checklist
//! - VM isolation (`--sandbox vm` & `untrusted` repos): forbids `--sandbox os` on untrusted (exit 2),
//!   strictly fails closed (exit 3, ZERO OS downgrade) when VM runtime is unavailable
//! - Native Windows AppContainer + Job Object sandbox plan & 5 required canaries
//! - Whole-agent `--agent-sandbox` routing & live OS containment on `pdd codex --agent-sandbox`

use pdd_cli::live_local::sandbox::{WindowsSandboxPlan, WINDOWS_REQUIRED_CANARIES};
use pdd_cli::parser::parse_argv;
use pdd_core::live_local::{
    canonical_repo_identity, now_secs, save_real_grant, save_repo_approval, RealApprovalGrant,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use tempfile::tempdir;

fn init_git_repo(dir: &Path, pdd_json: &str) {
    fs::create_dir_all(dir).unwrap();
    fs::write(dir.join("pdd.json"), pdd_json).unwrap();
    fs::write(dir.join("app.txt"), "hello\n").unwrap();
    let run = |args: &[&str]| {
        let s = Command::new("git")
            .args(args)
            .current_dir(dir)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .status()
            .unwrap();
        assert!(s.success(), "git {args:?} failed");
    };
    run(&["init", "-q"]);
    run(&["add", "."]);
    run(&["commit", "-q", "-m", "init"]);
}

fn run_pdd_stdin(
    cwd: &Path,
    home: &Path,
    state: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
    stdin_bytes: Option<&[u8]>,
) -> (i32, String, String) {
    let _cloud = EphemeralCloudOkStub::start();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state)
        .env("PDD_ACCOUNTS_URL", &_cloud.origin)
        .env("NO_COLOR", "1")
        .stdin(if stdin_bytes.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().unwrap();
    if let Some(bytes) = stdin_bytes {
        let _ = child.stdin.take().unwrap().write_all(bytes);
    }
    let out = child.wait_with_output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn p2_real_needs_fail_closed_reject_stdin_yes_enforce_24h_grant_cap_and_show_in_doctor() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    // Repo declares `real` need WITHOUT max_calls_per_24h + unrecognized `hardware-lab` need!
    let repo = tmp.path().join("real-repo");
    init_git_repo(
        &repo,
        r#"{
  "needs": {
    "sh": {"kind": "tool", "binary": "sh"},
    "android-xr": {
      "kind": "real",
      "target": "android-xr:adb-01",
      "limits": {"max_calls_per_run": 2},
      "human": "Connect Android XR headset over USB."
    },
    "custom-rig": {
      "kind": "hardware-lab"
    }
  },
  "runtime_parts": ["app"],
  "proof_clauses": {
    "device": {"parts": ["app"], "level": "Live-local", "needs": ["sh", "android-xr"]},
    "rig": {"parts": ["app"], "level": "Live-local", "needs": ["custom-rig"]}
  },
  "verify": {"checks": [
    {"id": "device", "when": ["**"], "run": "test -f app.txt"},
    {"id": "rig", "when": ["**"], "run": "test -f app.txt"}
  ]}
}"#,
    );

    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    let repo_id = canonical_repo_identity(&repo);
    save_repo_approval(&repo_id, &env_map).unwrap();

    // 1. `pdd doctor --json` lists `real` under optional & unrecognized kind under once!
    let (c_doc, o_doc, e_doc) =
        run_pdd_stdin(&repo, &home, &state, &["doctor", "--json"], &[], None);
    assert!(c_doc == 0 || c_doc == 1, "{o_doc}{e_doc}");
    let jdoc: Value = serde_json::from_str(o_doc.trim()).unwrap();
    let opt = jdoc["checklist"]["optional"].as_array().unwrap();
    let once = jdoc["checklist"]["once"].as_array().unwrap();
    assert!(
        opt.iter().any(
            |v| v.as_str() == Some("Run real need android-xr manually with --real android-xr.")
        ),
        "doctor optional missing real need: {opt:?}"
    );
    assert!(
        once.iter().any(|v| v
            .as_str()
            .unwrap_or("")
            .contains("Review unknown need custom-rig")),
        "doctor once missing unknown need: {once:?}"
    );

    // 2. `--real sh` (a tool, not a real need) or undeclared -> exit 2!
    let (c_bad, _, e_bad) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["test", "xr", "--live-local", "--real", "sh"],
        &[],
        None,
    );
    assert_eq!(c_bad, 2, "{e_bad}");

    // 3. Without `--real android-xr` -> skipped cleanly (exit 3), exact reasons!
    let (c_skip, o_skip, e_skip) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["test", "xr", "--live-local", "--json"],
        &[],
        None,
    );
    assert_eq!(c_skip, 3, "{o_skip}{e_skip}");
    assert!(
        e_skip.contains(
            "Real need android-xr skipped: pass --real android-xr to run with human approval."
        ),
        "{e_skip}"
    );
    let jskip: Value = serde_json::from_str(o_skip.trim()).unwrap();
    assert_eq!(jskip["live_local"]["outcome"], "Not proved");
    assert!(jskip["live_local"]["reasons"]["device"].as_str().is_some());

    // 4. With `--real android-xr` and PIPED STDIN "yes\n" (NO biometric/passkey) -> MUST FAIL CLOSED (exit 3)!
    let (c_stdin, o_stdin, e_stdin) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &[
            "test",
            "xr",
            "--live-local",
            "--real",
            "android-xr",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
        Some(b"yes\ny\n"),
    );
    assert_eq!(
        c_stdin, 3,
        "piped stdin 'yes' MUST NEVER approve --real: {o_stdin}{e_stdin}"
    );
    assert!(e_stdin.contains("target: android-xr:adb-01"), "{e_stdin}");
    assert!(
        e_stdin.contains("was not approved by human verification."),
        "{e_stdin}"
    );

    // 5. Save an approved grant with max_calls_per_24h: 1 while pdd.json OMITS max_calls_per_24h!
    save_real_grant(
        &RealApprovalGrant {
            need: "android-xr".to_string(),
            repo: repo_id,
            target: "android-xr:adb-01".to_string(),
            max_calls_per_run: 2,
            max_calls_per_24h: Some(1),
            expires_at_secs: now_secs() + 3600,
        },
        &env_map,
    )
    .unwrap();

    // First verified run with both `--real android-xr --real custom-rig` -> Proved (exit 0)!
    let (c_run1, o_run1, e_run1) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &[
            "test",
            "xr",
            "--live-local",
            "--real",
            "android-xr",
            "--real",
            "custom-rig",
            "--json",
        ],
        &[("PDD_TEST_HUMAN_AUTH_VERIFIED", "1")],
        None,
    );
    assert_eq!(c_run1, 0, "{o_run1}{e_run1}");
    let jrun1: Value = serde_json::from_str(o_run1.trim()).unwrap();
    assert_eq!(jrun1["live_local"]["outcome"], "Proved");

    // Second run MUST be blocked by grant's rolling 24h cap (1/24h) even though pdd.json omitted max_calls_per_24h!
    let (c_run2, o_run2, e_run2) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &[
            "test",
            "xr",
            "--live-local",
            "--real",
            "android-xr",
            "--real",
            "custom-rig",
            "--json",
        ],
        &[("PDD_TEST_HUMAN_AUTH_VERIFIED", "1")],
        None,
    );
    assert_eq!(c_run2, 3, "{o_run2}{e_run2}");
    assert!(
        e_run2.contains("PDD blocked real android-xr: 24h cap reached."),
        "expected grant 24h cap enforcement: {e_run2}"
    );
}

#[test]
fn p2_vm_isolation_forbids_os_on_untrusted_and_never_silently_downgrades() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let marker = tmp.path().join("must-not-run-via-os-fallback.txt");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("untrusted-repo");
    init_git_repo(
        &repo,
        &format!(
            r#"{{
  "needs": {{"sh": {{"kind": "tool", "binary": "sh"}}}},
  "runtime_parts": ["app"],
  "proof_clauses": {{"check": {{"parts": ["app"], "level": "Live-local", "needs": ["sh"]}}}},
  "verify": {{"checks": [{{"id": "check", "when": ["**"], "run": "touch {}"}}]}}
}}"#,
            marker.display()
        ),
    );
    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    save_repo_approval(&canonical_repo_identity(&repo), &env_map).unwrap();

    // 1. Untrusted repo with explicit `--sandbox os` -> exit 2, 0 sandbox calls!
    let (c_os, _, e_os) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["test", "app", "--live-local", "--sandbox", "os"],
        &[("PDD_LIVE_LOCAL_REPO_TRUST", "untrusted")],
        None,
    );
    assert_eq!(c_os, 2, "{e_os}");
    assert_eq!(
        e_os,
        "Untrusted repos require VM isolation; --sandbox os is forbidden.\n"
    );
    assert!(!marker.exists());

    // 2. Explicit `--sandbox vm` when VM runtime is unavailable -> FAIL CLOSED (exit 3), ZERO OS downgrade!
    let (c_vm, o_vm, e_vm) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["test", "app", "--live-local", "--sandbox", "vm", "--json"],
        &[("PDD_TEST_VM_SANDBOX_UNAVAILABLE", "1")],
        None,
    );
    assert_eq!(c_vm, 3, "{o_vm}{e_vm}");
    assert_eq!(e_vm, "Blocked by VM sandbox. Run pdd doctor.\n");
    let jvm: Value = serde_json::from_str(o_vm.trim()).unwrap();
    assert_eq!(jvm["live_local"]["outcome"], "Not proved");
    assert_eq!(jvm["live_local"]["sandbox_mode"], "vm");
    assert!(!marker.exists(), "must NEVER downgrade VM to OS sandbox!");

    // 3. Untrusted repo default (no --sandbox flag) automatically requires VM and fails closed!
    let (c_untr, o_untr, e_untr) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["test", "app", "--live-local", "--json"],
        &[
            ("PDD_LIVE_LOCAL_REPO_TRUST", "untrusted"),
            ("PDD_TEST_VM_SANDBOX_UNAVAILABLE", "1"),
        ],
        None,
    );
    assert_eq!(c_untr, 3, "{o_untr}{e_untr}");
    assert_eq!(e_untr, "Blocked by VM sandbox. Run pdd doctor.\n");
    let juntr: Value = serde_json::from_str(o_untr.trim()).unwrap();
    assert_eq!(juntr["live_local"]["sandbox_mode"], "vm");
    assert!(!marker.exists());

    // 4. `pdd doctor --json` on untrusted repo reports VM sandbox requirement!
    let (c_doc, o_doc, _) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["doctor", "--json"],
        &[
            ("PDD_LIVE_LOCAL_REPO_TRUST", "untrusted"),
            ("PDD_TEST_VM_SANDBOX_UNAVAILABLE", "1"),
        ],
        None,
    );
    assert_eq!(c_doc, 1);
    let jdoc: Value = serde_json::from_str(o_doc.trim()).unwrap();
    let once = jdoc["checklist"]["once"].as_array().unwrap();
    assert!(
        once.iter()
            .any(|v| v.as_str() == Some("Enable a supported VM sandbox for untrusted repos.")),
        "doctor once missing untrusted VM check: {once:?}"
    );
}

#[test]
fn p2_windows_appcontainer_plan_and_agent_sandbox_routing() {
    let _docker_slot = super::acquire_docker_test_slot();
    // 1. Native Windows AppContainer + Job Object plan enforces all required isolation invariants.
    let plan = WindowsSandboxPlan::build(
        "win-run-1",
        Path::new(r"C:\Temp\pdd-1\repo"),
        Path::new(r"C:\Temp\pdd-1\home"),
        Path::new(r"C:\Temp\pdd-1\report"),
        Path::new(r"C:\Users\alice"),
        Path::new(r"C:\src\real-repo"),
        Some("http://127.0.0.1:44123"),
    );
    assert!(plan.appcontainer_name().contains("win-run-1"));
    assert!(plan.job_object_name().contains("win-run-1"));
    assert!(plan.kill_on_job_close());
    assert!(plan
        .denied_paths()
        .iter()
        .any(|p| p.to_string_lossy().contains(".ssh")));
    assert!(plan
        .denied_paths()
        .iter()
        .any(|p| p.to_string_lossy().contains(".aws")));
    assert_eq!(WINDOWS_REQUIRED_CANARIES.len(), 5);

    // 2. Parser intercepts leading `--agent-sandbox` on `codex`, `claude`, `agy` cleanly!
    for tool in ["codex", "claude", "agy"] {
        let p = parse_argv(
            &[
                tool.to_string(),
                "--agent-sandbox".to_string(),
                "exec".to_string(),
                "--model".to_string(),
                "gpt-5".to_string(),
            ],
            |_| None,
        )
        .unwrap();
        assert_eq!(p.local, "tool");
        assert!(p.options.contains_key("--agent-sandbox"));
        assert_eq!(p.operands, vec!["exec", "--model", "gpt-5"]);

        // Without leading `--agent-sandbox`, stock tool args (even `--sandbox`) pass through verbatim!
        let p_plain = parse_argv(
            &[
                tool.to_string(),
                "--sandbox".to_string(),
                "workspace-write".to_string(),
            ],
            |_| None,
        )
        .unwrap();
        assert!(!p_plain.options.contains_key("--agent-sandbox"));
        assert_eq!(p_plain.operands, vec!["--sandbox", "workspace-write"]);
    }

    // Interleaved `--account team --agent-sandbox` intercepts BOTH without leaking `--account` to raw codex.
    let p_inter = parse_argv(
        &[
            "codex".to_string(),
            "--account".to_string(),
            "team".to_string(),
            "--agent-sandbox".to_string(),
            "exec".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert!(p_inter.options.contains_key("--agent-sandbox"));
    assert_eq!(
        p_inter.options.get("--account").and_then(|v| v.as_str()),
        Some("team")
    );
    assert_eq!(p_inter.operands, vec!["exec"]);

    // 3. Live `--agent-sandbox` containment test on `pdd codex --agent-sandbox`!
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("agent-repo");
    fs::create_dir_all(home.join(".ssh")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(home.join(".ssh/id_ed25519"), "HOST_SSH_SECRET_DO_NOT_READ").unwrap();
    init_git_repo(&repo, "{}");
    fs::write(repo.join(".env"), "REAL_REPO_SECRET=999").unwrap();

    let probe_script = format!(
        "set -eu; echo ARGS=$0; echo MODE=$PDD_AGENT_SANDBOX_MODE; if [ -r '{}' ]; then echo LEAK_SSH; exit 9; fi; if [ -f .env ]; then echo LEAK_DOTENV; exit 10; fi; echo CONTAINED_OK",
        home.join(".ssh/id_ed25519").display()
    );

    // `--agent-sandbox --unsafe-no-sandbox` -> exit 2!
    let (c_unsafe, _, e_unsafe) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &[
            "codex",
            "--agent-sandbox",
            "--unsafe-no-sandbox",
            "-c",
            "true",
        ],
        &[("PDD_TEST_AGENT_SANDBOX_BIN", "/bin/sh")],
        None,
    );
    assert_eq!(c_unsafe, 2, "{e_unsafe}");

    // `--agent-sandbox --sandbox vm` fails closed with zero OS downgrade!
    let (c_vm, _, e_vm) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &["codex", "--agent-sandbox", "--sandbox", "vm", "-c", "true"],
        &[
            ("PDD_TEST_AGENT_SANDBOX_BIN", "/bin/sh"),
            ("PDD_TEST_VM_SANDBOX_UNAVAILABLE", "1"),
        ],
        None,
    );
    assert_eq!(c_vm, 3, "{e_vm}");
    assert_eq!(e_vm, "Blocked by VM sandbox. Run pdd doctor.\n");

    // Live sandboxed agent run succeeds across Seatbelt/bwrap/LockedDocker, forwards args cleanly, and stays contained!
    let (c_ok, o_ok, e_ok) = run_pdd_stdin(
        &repo,
        &home,
        &state,
        &[
            "codex",
            "--agent-sandbox",
            "-c",
            &probe_script,
            "hello-agent",
        ],
        &[("PDD_TEST_AGENT_SANDBOX_BIN", "/bin/sh")],
        None,
    );
    assert_eq!(c_ok, 0, "{o_ok}{e_ok}");
    assert!(o_ok.contains("ARGS=hello-agent"), "{o_ok}");
    assert!(o_ok.contains("MODE=os"), "{o_ok}");
    assert!(
        !o_ok.contains("--agent-sandbox"),
        "flag leaked to agent: {o_ok}"
    );
    assert!(o_ok.contains("CONTAINED_OK"), "{o_ok}");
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
