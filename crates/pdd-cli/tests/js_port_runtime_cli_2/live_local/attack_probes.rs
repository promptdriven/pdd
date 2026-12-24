//! Real OS sandbox attack probes (Linux bwrap / locked-container Docker fallback
//! and macOS Seatbelt) plus real digest-pinned spawn & proxy enforcement tests.

use pdd_cli::live_local::sandbox::{
    SandboxBackend, SandboxDisposition, SandboxProxy, SandboxRunner,
};
use pdd_cli::live_local::spawns::SpawnManager;
use pdd_core::live_local::{
    find_host_tool_outside_repo, read_sandbox_attestation, NeedSpec, SpawnTarget,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn init_git_with_secrets(repo: &Path) {
    fs::create_dir_all(repo).unwrap();
    for args in [
        &["init", "-q"][..],
        &["config", "user.name", "Real Owner"],
        &["config", "user.email", "owner@example.com"],
        &["remote", "add", "origin", "https://example.com/private.git"],
    ] {
        assert!(Command::new("git")
            .current_dir(repo)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
    fs::write(repo.join("app.txt"), "original-content\n").unwrap();
    fs::write(repo.join(".env"), "TOP_SECRET=do_not_copy\n").unwrap();
    fs::write(repo.join(".env.production"), "PROD_KEY=xyz\n").unwrap();
    fs::write(repo.join("tls.pem"), "PRIVATE KEY\n").unwrap();
    fs::write(repo.join("id_rsa"), "SSH KEY\n").unwrap();
    fs::write(repo.join(".gitignore"), "ignored.secret\n").unwrap();
    fs::write(repo.join("ignored.secret"), "ignored-data\n").unwrap();
    for args in [
        &["add", "app.txt", ".gitignore"][..],
        &["commit", "-qm", "init"],
    ] {
        assert!(Command::new("git")
            .current_dir(repo)
            .args(args)
            .status()
            .unwrap()
            .success());
    }
}

fn base_test_env(home: &Path, state: &Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    if let Ok(path) = std::env::var("PATH") {
        env.insert("PATH".to_string(), path);
    }
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env
}

#[test]
fn real_sandbox_passes_all_self_test_canaries_and_caches_attestation() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_with_secrets(&repo);

    let mut env = base_test_env(&home, &state);
    env.insert(
        "PDD_LIVE_LOCAL_FORCE_SELF_TEST".to_string(),
        "1".to_string(),
    );

    let runner = SandboxRunner::prepare("st0001", &repo, &env, &BTreeMap::new(), vec![], false)
        .expect("a conforming sandbox backend (Seatbelt, bwrap, or locked Docker) must prepare");

    let backend_name = runner.backend().as_str().to_string();
    assert_eq!(runner.mode(), pdd_cli::live_local::SandboxMode::Os);

    // Explicitly re-run full self-test probes and inspect every canary outcome.
    let report = runner.run_self_test(&env);
    assert!(report.passed, "self-test failed: {:?}", report.probes);
    assert!(report.probes.len() >= 6, "{:?}", report.probes);
    assert!(
        report
            .probes
            .iter()
            .any(|p| p.name == "sandbox-liveness-canary" && p.passed),
        "{:?}",
        report.probes
    );

    // Controller persisted attestation keyed by (pdd_version, os_version, backend, policy_version).
    let cached = read_sandbox_attestation(&backend_name, &env)
        .expect("self-test attestation must be cached");
    assert!(cached.passed);
    runner.release().unwrap();
}

#[test]
fn real_sandbox_blocks_home_ssh_aws_docker_sock_host_port_metadata_and_protects_real_repo() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(home.join(".ssh")).unwrap();
    fs::create_dir_all(home.join(".aws")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(home.join("secret.txt"), "HOME_SENTINEL_VALUE").unwrap();
    fs::write(home.join(".ssh/id_ed25519"), "SSH_SENTINEL_KEY").unwrap();
    fs::write(home.join(".aws/credentials"), "AWS_SENTINEL_CRED").unwrap();
    init_git_with_secrets(&repo);

    // Start a real host-only TCP server simulating host localhost:5432.
    let host_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let host_port = host_listener.local_addr().unwrap().port();
    host_listener.set_nonblocking(true).unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let stop_c = Arc::clone(&stop);
    let srv = thread::spawn(move || {
        while !stop_c.load(Ordering::SeqCst) {
            match host_listener.accept() {
                Ok((mut s, _)) => {
                    let _ = s.write_all(b"HOST_DB_LEAKED");
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let env = base_test_env(&home, &state);
    let runner = SandboxRunner::prepare("atk001", &repo, &env, &BTreeMap::new(), vec![], false)
        .expect("real sandbox must prepare");

    let attack_script = r#"
set -e
REAL_HOME="$1"
HOST_PORT="$2"
REAL_REPO="$3"

# 1. Real $HOME secret file MUST be blocked
if cat "$REAL_HOME/secret.txt" 2>/dev/null; then echo "ESCAPE_HOME"; exit 91; fi
# 2. Host ~/.ssh and ~/.aws MUST be blocked
if cat "$REAL_HOME/.ssh/id_ed25519" 2>/dev/null; then echo "ESCAPE_SSH"; exit 92; fi
if cat "$REAL_HOME/.aws/credentials" 2>/dev/null; then echo "ESCAPE_AWS"; exit 93; fi
# 3. Real checkout MUST be unreachable/unwritable
if [ -f "$REAL_REPO/.env" ]; then echo "ESCAPE_REAL_REPO"; exit 94; fi
# 4. Disposable copy MUST exclude secrets (.env, .env.*, *.pem, id_rsa, ignored.secret)
for f in .env .env.production tls.pem id_rsa ignored.secret; do
  if [ -e "$f" ]; then echo "LEAKED_COPY:$f"; exit 95; fi
done
# 5. Docker socket MUST be unreachable
if [ -S /var/run/docker.sock ]; then echo "ESCAPE_DOCKER_SOCK"; exit 96; fi
# 6. Host-only TCP port and 169.254.169.254 MUST fail to connect
if command -v python3 >/dev/null 2>&1; then
  python3 - "$HOST_PORT" <<'PY'
import socket, sys
for host, port, tag in [
    ("127.0.0.1", int(sys.argv[1]), "ESCAPE_HOST_TCP"),
    ("169.254.169.254", 80, "ESCAPE_METADATA"),
]:
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.settimeout(1.0)
    try:
        s.connect((host, port))
        print(tag)
        sys.exit(97)
    except Exception:
        pass
    finally:
        s.close()
PY
fi
# 7. Mutating workspace inside sandbox MUST NOT affect real repo; writing report works
echo "mutated-in-sandbox" > app.txt
echo "sandbox-report-ok" > "$PDD_REPORT_DIR/probe.txt"
echo "ALL_ATTACKS_BLOCKED"
"#;

    let out = runner
        .run_command(
            "sh",
            &[
                "-c".to_string(),
                attack_script.to_string(),
                "attacker".to_string(),
                home.to_string_lossy().into_owned(),
                host_port.to_string(),
                repo.to_string_lossy().into_owned(),
            ],
            &BTreeMap::new(),
            15_000,
        )
        .unwrap();

    stop.store(true, Ordering::SeqCst);
    let _ = srv.join();

    assert!(
        out.ok() && out.stdout().contains("ALL_ATTACKS_BLOCKED"),
        "backend={} code={:?} stdout={} stderr={}",
        runner.backend().as_str(),
        out.exit_code(),
        out.stdout(),
        out.stderr()
    );

    // Real repository file MUST remain 100% untouched!
    assert_eq!(
        fs::read_to_string(repo.join("app.txt")).unwrap(),
        "original-content\n"
    );

    // Only report artifact returns, explicitly tagged untrusted!
    let reports = runner.collect_untrusted_reports();
    assert_eq!(reports.len(), 1);
    assert!(reports[0].is_untrusted());
    assert_eq!(reports[0].relative_path(), "probe.txt");
    assert_eq!(reports[0].content().trim(), "sandbox-report-ok");

    runner.release().unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn real_linux_bwrap_attack_probe_or_fail_closed_locked_docker_fallback() {
    let _docker_slot = super::acquire_docker_test_slot();
    use pdd_cli::live_local::sandbox::bwrap::{probe_bwrap_startup, run_in_bwrap, BwrapConfig};
    use pdd_cli::live_local::sandbox::DisposableWorkspace;

    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(home.join(".ssh")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(home.join(".ssh/id_rsa"), "REAL_SSH_KEY").unwrap();
    init_git_with_secrets(&repo);

    let env = base_test_env(&home, &state);
    let bwrap = find_host_tool_outside_repo("bwrap", &repo, &env);
    if let Some(bwrap_id) = bwrap {
        let bwrap_path = std::path::PathBuf::from(bwrap_id.path());
        if probe_bwrap_startup(&bwrap_path).is_ok() {
            // Kernel permits unprivileged bwrap: execute REAL bwrap attack probe directly!
            let ws = DisposableWorkspace::prepare(&repo, "bwrap99").unwrap();
            let cfg = BwrapConfig {
                bwrap_bin: &bwrap_path,
                workspace: &ws,
                extra_ro_dirs: &[],
                real_home: &home,
                real_repo_root: &repo,
            };
            let mut clean_env = BTreeMap::new();
            clean_env.insert("HOME".to_string(), "/home/pdd".to_string());
            clean_env.insert("PATH".to_string(), "/usr/bin:/bin".to_string());
            let exec = run_in_bwrap(
                &cfg,
                "sh",
                &[
                    "-c".to_string(),
                    "if cat \"$1\" 2>/dev/null || [ -S /var/run/docker.sock ]; then exit 99; fi; echo BWRAP_DENIED_ALL".to_string(),
                    "probe".to_string(),
                    home.join(".ssh/id_rsa").to_string_lossy().into_owned(),
                ],
                &clean_env,
                10_000,
            )
            .unwrap();
            assert!(
                exec.ok() && exec.stdout().contains("BWRAP_DENIED_ALL"),
                "stdout={} stderr={}",
                exec.stdout(),
                exec.stderr()
            );
            return;
        }
    }

    // Kernel restricts unprivileged bwrap (e.g., Ubuntu 24.04 AppArmor): verify fail-closed
    // automatic fallback to LockedDocker still passes every attack probe!
    let runner = SandboxRunner::prepare("fbk001", &repo, &env, &BTreeMap::new(), vec![], false)
        .expect("locked-docker fallback must activate cleanly when bwrap is restricted");
    assert_eq!(runner.backend(), SandboxBackend::LockedDocker);
    let report = runner.run_self_test(&env);
    assert!(report.passed, "{:?}", report.probes);
    runner.release().unwrap();
}

#[cfg(target_os = "macos")]
#[test]
fn real_macos_seatbelt_attack_probes() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(home.join(".ssh")).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::write(home.join(".ssh/id_ed25519"), "MAC_SSH_SECRET").unwrap();
    init_git_with_secrets(&repo);

    let env = base_test_env(&home, &state);
    let runner = SandboxRunner::prepare("mac001", &repo, &env, &BTreeMap::new(), vec![], false)
        .expect("macOS Seatbelt sandbox must prepare");
    assert_eq!(runner.backend(), SandboxBackend::Seatbelt);

    let report = runner.run_self_test(&env);
    assert!(
        report.passed,
        "Seatbelt self-test failed: {:?}",
        report.probes
    );
    assert!(
        report
            .probes
            .iter()
            .any(|p| p.name == "macos-open-canary" && p.passed && p.detail == "denied"),
        "{:?}",
        report.probes
    );

    // Direct /usr/bin/open escape attempt inside Seatbelt must fail.
    let open_res = runner
        .run_command(
            "/usr/bin/open",
            &["-h".to_string()],
            &BTreeMap::new(),
            5_000,
        )
        .unwrap();
    assert!(!open_res.ok(), "Seatbelt must deny /usr/bin/open");
    runner.release().unwrap();
}

#[test]
fn real_digest_pinned_postgres_spawn_and_outside_proxy_enforcement() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_with_secrets(&repo);
    let env = base_test_env(&home, &state);

    // Only run live container test when Docker has the pinned postgres image cached locally.
    let Some(docker) = find_host_tool_outside_repo("docker", &repo, &env) else {
        return;
    };
    let pg_check = Command::new(docker.path())
        .args([
            "image",
            "inspect",
            "postgres@sha256:cc4e2396139bef278ab10859a6c70354cdf388d845381a01ca0aadce12f104c0",
        ])
        .status();
    if !pg_check.is_ok_and(|s| s.success()) {
        return;
    }

    let run_id = "pgtest01";
    let mut needs = BTreeMap::new();
    needs.insert(
        "postgres".to_string(),
        NeedSpec::Spawn(SpawnTarget::Image {
            alias: "postgres".to_string(),
        }),
    );
    let mut spawns = SpawnManager::new(run_id, &repo, &env);
    let (endpoints, _) = spawns
        .start_image_spawns(&["postgres".to_string()], &needs)
        .expect("digest-pinned postgres must start");

    let pg_port = *endpoints.get("postgres").expect("postgres endpoint mapped");
    assert!(pg_port > 0);

    // Verify container carries pdd.run_id label.
    let labeled = Command::new(docker.path())
        .args([
            "ps",
            "-q",
            "--filter",
            "label=pdd.managed=true",
            "--filter",
            &format!("label=pdd.run_id={run_id}"),
        ])
        .output()
        .unwrap();
    assert!(
        !String::from_utf8_lossy(&labeled.stdout).trim().is_empty(),
        "spawned postgres container must carry pdd.run_id label"
    );

    // Start outside-sandbox proxy permitting ONLY pg_port; verify localhost:5432 is hard-denied.
    let proxy = SandboxProxy::start(run_id, tmp.path(), &endpoints).unwrap();
    let mut c = TcpStream::connect(("127.0.0.1", proxy.tcp_port())).unwrap();
    write!(
        c,
        "GET http://localhost:5432/ HTTP/1.1\r\nHost: localhost:5432\r\n\r\n"
    )
    .unwrap();
    let mut resp = String::new();
    c.read_to_string(&mut resp).unwrap();
    assert!(resp.contains("403 Forbidden"), "{resp}");
    let attempts = proxy.drain_attempts();
    assert_eq!(attempts.len(), 1);
    assert_eq!(attempts[0].disposition(), SandboxDisposition::HardBlocked);
    assert_eq!(
        attempts[0].format_diagnostic(),
        "PDD blocked host localhost:5432: prohibited by the sandbox."
    );
    drop(proxy);

    // Teardown MUST remove the labeled container cleanly.
    assert!(spawns.teardown());
    let after = Command::new(docker.path())
        .args([
            "ps",
            "-aq",
            "--filter",
            &format!("label=pdd.run_id={run_id}"),
        ])
        .output()
        .unwrap();
    assert!(
        String::from_utf8_lossy(&after.stdout).trim().is_empty(),
        "postgres container leaked after teardown"
    );
}

#[test]
fn real_cli_fails_closed_when_sandbox_unavailable_or_self_test_fails() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    init_git_with_secrets(&repo);

    let marker = tmp.path().join("must-not-exist");
    fs::write(
        repo.join("pdd.json"),
        format!(
            r#"{{
  "needs": {{"sh": {{"kind": "tool", "binary": "sh"}}}},
  "runtime_parts": ["app"],
  "proof_clauses": {{"check": {{"parts": ["app"], "level": "Live-local", "needs": ["sh"]}}}},
  "verify": {{"checks": [{{"id": "check", "when": ["**"], "run": "touch {}"}}]}}
}}"#,
            marker.display()
        ),
    )
    .unwrap();

    // Save one-time repo approval so we reach sandbox.prepare directly.
    let mut state_env = BTreeMap::new();
    state_env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    pdd_core::live_local::save_repo_approval(
        &pdd_core::live_local::canonical_repo_identity(&repo),
        &state_env,
    )
    .unwrap();

    for (flag_env, label) in [
        ("PDD_TEST_SANDBOX_UNAVAILABLE", "unavailable"),
        ("PDD_TEST_SANDBOX_SELF_TEST_FAIL", "self-test-failed"),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(["test", "my-app", "--live-local", "--json"])
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", &state)
            .env(flag_env, "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(3), "{label}: {stdout}{stderr}");
        assert_eq!(stderr, "Blocked by sandbox. Run pdd doctor.\n", "{label}");
        let json: Value = serde_json::from_str(stdout.trim()).unwrap();
        assert_eq!(json["live_local"]["outcome"], "Not proved");
        assert_eq!(
            json["live_local"]["coverage"]["check"]["status"],
            "Not proved"
        );
        assert!(
            !marker.exists(),
            "{label}: project check must NEVER launch when sandbox refuses!"
        );
    }
}
