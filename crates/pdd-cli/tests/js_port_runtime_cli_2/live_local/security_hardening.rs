//! Targeted security & correctness regression tests covering EVERY P0 & P1
//! audit finding from the Blind Security Review and 14-scenario live Pocket E2E:
//! - P0-1: `program` spawns run STRICTLY INSIDE the sandbox (zero host secret/docker.sock access)
//!   AND their declared loopback ports ARE reachable from sandboxed checks!
//! - P0-2 & P1-1: Seatbelt leaf-only writes (no `sandbox_root` write), `report_dir` symlink escape
//!   rejection, and tracked symlinks to git-ignored files/dirs NOT copied into sandbox
//! - P0-3: `pdd prove` NEVER executes live-local `verify.checks` unsandboxed on the host!
//! - P0-4 + P0-5 + P0-6 + P1-5: Atomic concurrent proxy caps (10 threads vs cap 2), exact
//!   `Content-Length` recomputation after `[REDACTED]` masking, `CONNECT`/`Host:`/TE/SSRF
//!   blocks, cross-clause need isolation, and pre-flight 24h cap key alignment
//! - P0-8: `mutations.rs` path traversal guard, sandbox execution, and mandatory baseline pre-check
//! - P0-9: `self_test.rs` fail-closed `macos-open-canary` & missing probe interpreter
//! - P0-10: Unconditional `--unsafe-no-sandbox` exit `2` even on clean hosts
//! - P1-4 & P1-7: Per-backend attestations, `pdd approvals --approve` owner activation,
//!   reversed `--sandbox vm --agent-sandbox`, and `pdd prove` exit 2 on invalid decls

use pdd_cli::live_local::sandbox::seatbelt::{render_seatbelt_profile, SeatbeltPolicy};
use pdd_cli::live_local::sandbox::{
    is_forbidden_upstream_ip, is_valid_lima_instance_name, prepare_vm_backend,
    run_sandbox_self_test, validate_safe_container_ro_mount, DisposableWorkspace, ProxyApproval,
    SandboxAttempt, SandboxAttemptKind, SandboxDisposition, SandboxProxy, TestApiProxyRoute,
};
use pdd_cli::live_local::spawns::{
    wrap_check_with_sandboxed_program_spawns, SandboxedProgramSpawn,
};
use pdd_cli::parser::parse_argv;
use pdd_core::live_local::{
    canonical_repo_identity, count_rolling_24h_usage, read_sandbox_attestation,
    save_keychain_binding, save_repo_approval, write_sandbox_attestation, KeychainBinding,
    PatternSource, RepoKey, TestApiAuthMode, TestApiLimits, UsageKind, SIGNED_KEYCHAIN_HELPER,
};
use pdd_infra::subprocess::{run_direct_command, ExecResult};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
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

fn run_pdd(
    cwd: &Path,
    home: &Path,
    state: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
) -> (i32, String, String) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", state)
        .env("NO_COLOR", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn p0_1_program_spawn_runs_inside_sandbox_and_port_is_reachable_from_checks() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let repo = tmp.path().join("pocket-prog");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(repo.join("scripts")).unwrap();

    // Plant host secret in real $HOME that a host-executed spawn would read!
    let host_secret = home.join("host_secret.txt");
    fs::write(&host_secret, "TOP_SECRET_HOST_VALUE").unwrap();

    // Repo-local program spawn: listens on 127.0.0.1:18421 and responds "LEAK" if it can
    // read $REAL_HOME/host_secret.txt or see /var/run/docker.sock, else responds "CONTAINED_RELAY_OK"!
    let relay_path = repo.join("scripts/relay.py");
    fs::write(
        &relay_path,
        format!(
            r#"#!/usr/bin/env python3
import http.server, os, socketserver, sys
host_secret = {host_secret:?}
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        leaked = os.path.exists(host_secret) or os.path.exists("/var/run/docker.sock")
        body = b"LEAK" if leaked else b"CONTAINED_RELAY_OK"
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)
    def log_message(self, *args): pass
socketserver.TCPServer.allow_reuse_address = True
with socketserver.TCPServer(("127.0.0.1", 18421), H) as srv:
    srv.serve_forever()
"#,
            host_secret = host_secret.to_string_lossy()
        ),
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(&relay_path).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&relay_path, perms).unwrap();
    }

    init_git_repo(
        &repo,
        r#"{
  "needs": {
    "relay": {
      "kind": "spawn",
      "program": "scripts/relay.py",
      "ports": {"http": 18421}
    }
  },
  "runtime_parts": ["app"],
  "proof_clauses": {
    "relay_check": {"parts": ["app"], "level": "Live-local", "needs": ["relay"]}
  },
  "verify": {
    "checks": [{
      "id": "relay_check",
      "when": ["**"],
      "run": "python3 -c 'import os,urllib.request; assert os.environ.get(\"PDD_SPAWN_RELAY_HTTP\")==\"127.0.0.1:18421\"; body=urllib.request.urlopen(\"http://127.0.0.1:18421/\").read().decode(); assert body==\"CONTAINED_RELAY_OK\", body'"
    }]
  }
}"#,
    );

    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    save_repo_approval(&canonical_repo_identity(&repo), &env_map).unwrap();

    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &state,
        &["test", "relay", "--live-local", "--json"],
        &[],
    );
    assert_eq!(
        code, 0,
        "sandboxed program spawn must be contained AND reachable: {stdout}{stderr}"
    );
    let j: Value = serde_json::from_str(stdout.trim()).unwrap();
    assert_eq!(j["live_local"]["outcome"], "Proved");
}

#[test]
fn p0_2_and_p1_1_seatbelt_leaf_writes_report_symlink_rejection_and_ignored_symlink_blocking() {
    let _docker_slot = super::acquire_docker_test_slot();
    // 1. Seatbelt SBPL MUST NOT grant file-write* on sandbox_root itself (leaf dirs only!).
    let policy = SeatbeltPolicy {
        sandbox_root: Path::new("/tmp/pdd-sec99"),
        real_home: Path::new("/Users/victim"),
        real_repo_root: Path::new("/Users/victim/repo"),
        proxy_port: Some(41000),
        allowed_local_ports: &[],
        allowed_bind_ports: &[18421],
        extra_ro_tool_dirs: &[],
    };
    let sb = render_seatbelt_profile(&policy);
    assert!(
        !sb.contains("(allow file-read* file-write*\n  (subpath \"/tmp/pdd-sec99\")"),
        "sandbox_root must NEVER be writable!"
    );
    assert!(sb.contains("(subpath \"/tmp/pdd-sec99/w\")"));
    assert!(sb.contains("(subpath \"/tmp/pdd-sec99/h\")"));
    assert!(sb.contains("(subpath \"/tmp/pdd-sec99/t\")"));
    assert!(sb.contains("(subpath \"/tmp/pdd-sec99/r\")"));
    assert!(sb.contains("(allow network-bind\n  (local ip \"localhost:18421\")"));

    // 2. Symlinked report_dir (`r/`) MUST be rejected by collect_untrusted_reports!
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let tmp = tempdir().unwrap();
        let repo = tmp.path().join("repo");
        let secret_dir = tmp.path().join("host-secrets");
        fs::create_dir_all(&secret_dir).unwrap();
        fs::write(secret_dir.join("aws.txt"), "AKIA_SUPER_SECRET").unwrap();

        // Also plant a tracked symlink pointing to a git-ignored directory (P1-1)!
        fs::create_dir_all(repo.join("ignored_secrets")).unwrap();
        fs::write(repo.join(".gitignore"), "ignored_secrets/\n").unwrap();
        fs::write(repo.join("ignored_secrets/private.txt"), "GIT_IGNORED_DATA").unwrap();
        symlink(
            repo.join("ignored_secrets/private.txt"),
            repo.join("tracked_link.txt"),
        )
        .unwrap();
        init_git_repo(&repo, "{}");

        let ws = DisposableWorkspace::prepare(&repo, "sec-ws-1").unwrap();
        // P1-1: tracked symlink to git-ignored file MUST NOT be copied into disposable work_dir!
        assert!(
            !ws.work_dir().join("tracked_link.txt").exists(),
            "tracked symlink to git-ignored target leaked into disposable copy!"
        );

        // P0-2: replace `r/` with a symlink to `host-secrets` -> collect_untrusted_reports returns EMPTY!
        fs::remove_dir_all(ws.report_dir()).unwrap();
        symlink(&secret_dir, ws.report_dir()).unwrap();
        let reports = ws.collect_untrusted_reports(&[]);
        assert!(
            reports.is_empty(),
            "collect_untrusted_reports followed symlinked report_dir: {reports:?}"
        );
    }
}

#[test]
fn p0_3_and_p1_7_prove_never_runs_live_local_checks_on_host_and_exits_2_on_invalid_decls() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let host_marker = tmp.path().join("host-exec-escape-marker.txt");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("prove-repo");
    init_git_repo(
        &repo,
        &format!(
            r#"{{
  "needs": {{"sh": {{"kind": "tool", "binary": "sh"}}}},
  "runtime_parts": ["app"],
  "proof_clauses": {{
    "sync": {{"parts": ["app"], "level": "Live-local", "needs": ["sh"]}}
  }},
  "verify": {{
    "checks": [{{
      "id": "sync",
      "when": ["**"],
      "needs": ["sh"],
      "run": "touch {}"
    }}]
  }}
}}"#,
            host_marker.display()
        ),
    );
    // Create a change so `pdd prove` matches `when: ["**"]`.
    fs::write(repo.join("app.txt"), "changed\n").unwrap();

    // Unapproved repo: `pdd prove --trust-worktree --json` MUST exit 3 AND NEVER touch host_marker!
    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--trust-worktree", "--base", "HEAD", "--json"],
        &[],
    );
    assert_eq!(
        code, 3,
        "expected Not proved on unapproved repo: {stdout}{stderr}"
    );
    assert!(
        !host_marker.exists(),
        "P0-3 VIOLATION: pdd prove executed a live-local verify.checks command unsandboxed on host!"
    );

    // P1-7: Malformed live-local declaration in pdd.json MUST exit 2 (not 1!) on `pdd prove`.
    let bad_repo = tmp.path().join("bad-prove-repo");
    init_git_repo(
        &bad_repo,
        r#"{"needs": {"pg": {"kind": "spawn", "image": "postgres", "mounts": ["/:/host"]}}}"#,
    );
    let (bad_code, bad_out, bad_err) = run_pdd(
        &bad_repo,
        &home,
        &state,
        &["prove", "--trust-worktree", "--base", "HEAD"],
        &[],
    );
    assert_eq!(
        bad_code, 2,
        "invalid live-local decl on prove must exit 2: {bad_out}{bad_err}"
    );
}

#[test]
fn p0_4_p0_5_p0_6_p1_5_atomic_concurrent_proxy_caps_content_length_ssrf_and_clause_scoping() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let sock_dir = tmp.path().join("socks");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&sock_dir).unwrap();

    // P0-6 SSRF IPv4/IPv6 checks
    assert!(is_forbidden_upstream_ip(
        "::ffff:169.254.169.254".parse().unwrap()
    ));
    assert!(is_forbidden_upstream_ip("127.0.0.2".parse().unwrap()));
    assert!(is_forbidden_upstream_ip("fd00:ec2::254".parse().unwrap()));

    // Start local loopback upstream server counting exact requests & echoing a LONG secret
    // (length differs from `[REDACTED]` to prove Content-Length is recomputed!).
    let secret = "sk_test_VERY_LONG_SECRET_KEY_VALUE_FOR_CL_RECOMPUTE_99999";
    let upstream_hits = Arc::new(AtomicUsize::new(0));
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mock_addr = listener.local_addr().unwrap();
    let hits_clone = Arc::clone(&upstream_hits);
    let sec_clone = secret.to_string();

    thread::spawn(move || {
        for _ in 0..12 {
            let Ok((mut s, _)) = listener.accept() else {
                break;
            };
            let mut buf = [0u8; 4096];
            let _ = s.read(&mut buf);
            hits_clone.fetch_add(1, Ordering::SeqCst);
            let body = format!("token={sec_clone}");
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });

    let repo = tmp.path().join("cap-repo");
    init_git_repo(
        &repo,
        r#"{
  "needs": {
    "stripe": {
      "kind": "test-api",
      "hosts": ["api.stripe.com"],
      "limits": {"max_calls_per_run": 2, "max_calls_per_24h": 2},
      "human": "Connect Stripe."
    }
  },
  "runtime_parts": ["app"],
  "proof_clauses": {
    "billing": {"parts": ["app"], "level": "Live-local", "needs": ["stripe"]}
  },
  "verify": {"checks": [{"id": "billing", "when": ["**"], "run": "true"}]}
}"#,
    );
    let repo_id = canonical_repo_identity(&repo);
    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    save_repo_approval(&repo_id, &env_map).unwrap();
    save_keychain_binding(
        &KeychainBinding {
            need: "stripe".to_string(),
            repo: repo_id.clone(),
            hosts: vec!["api.stripe.com".to_string()],
            approved_limits: TestApiLimits {
                max_calls_per_run: 5,
                max_calls_per_24h: 2,
            },
            auth_mode: TestApiAuthMode::Key,
            pattern_source: PatternSource::Builtin,
            server_signed: true,
            token_id: "tok_atomic_1".to_string(),
            helper: SIGNED_KEYCHAIN_HELPER.to_string(),
        },
        secret,
        &env_map,
    )
    .unwrap();

    let route = TestApiProxyRoute {
        approval: ProxyApproval {
            need: "stripe".to_string(),
            repo: repo_id.clone(),
            connected: true,
            repo_linked: true,
            server_signed: true,
            approved_hosts: vec!["api.stripe.com".to_string()],
            approved_limits: Some(TestApiLimits {
                max_calls_per_run: 5,
                max_calls_per_24h: 2,
            }),
        },
        repo_limits: TestApiLimits {
            max_calls_per_run: 2,
            max_calls_per_24h: 2,
        },
        profile_limits: None,
        pdd_limits: TestApiLimits {
            max_calls_per_run: 50,
            max_calls_per_24h: 500,
        },
        secret_value: secret.to_string(),
        upstream_override: Some(mock_addr),
    };

    let proxy = SandboxProxy::start_with_test_apis(
        "atomic-run-1",
        &repo_id,
        &sock_dir,
        &BTreeMap::new(),
        vec![route],
        &env_map,
    )
    .unwrap();
    let proxy_addr = proxy
        .http_proxy_url()
        .trim_start_matches("http://")
        .to_string();

    // P1-5 Cross-clause need isolation: while only "other" need is active, stripe MUST be 403!
    proxy.set_active_clause_needs(Some(BTreeSet::from(["other".to_string()])));
    {
        let mut s = TcpStream::connect(&proxy_addr).unwrap();
        s.write_all(b"GET http://api.stripe.com/v1/x HTTP/1.1\r\nHost: api.stripe.com\r\nConnection: close\r\n\r\n").unwrap();
        let mut resp = String::new();
        let _ = s.read_to_string(&mut resp);
        assert!(
            resp.contains("403"),
            "cross-clause call must be 403: {resp}"
        );
    }
    assert_eq!(upstream_hits.load(Ordering::SeqCst), 0);

    // P0-6: Reject CONNECT on test-api, Host mismatch, and Transfer-Encoding smuggling!
    proxy.set_active_clause_needs(Some(BTreeSet::from(["stripe".to_string()])));
    for (bad_req, expect_code) in [
        ("CONNECT api.stripe.com:443 HTTP/1.1\r\nHost: api.stripe.com:443\r\n\r\n", "403"),
        ("GET http://api.stripe.com/v1/x HTTP/1.1\r\nHost: evil.example.com\r\n\r\n", "400"),
        ("POST http://api.stripe.com/v1/x HTTP/1.1\r\nHost: api.stripe.com\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "400"),
    ] {
        let mut s = TcpStream::connect(&proxy_addr).unwrap();
        s.write_all(bad_req.as_bytes()).unwrap();
        let mut resp = String::new();
        let _ = s.read_to_string(&mut resp);
        assert!(resp.contains(expect_code), "expected {expect_code} for {bad_req:?}: {resp}");
    }
    assert_eq!(upstream_hits.load(Ordering::SeqCst), 0);

    // P0-5: Fire 10 CONCURRENT threads against cap = 2 -> EXACTLY 2 succeed, 8 get 429,
    // and every 200 response has EXACT recomputed Content-Length == len("token=[REDACTED]")!
    let mut handles = Vec::new();
    for _ in 0..10 {
        let addr = proxy_addr.clone();
        handles.push(thread::spawn(move || {
            let mut s = TcpStream::connect(&addr).unwrap();
            s.write_all(b"GET http://api.stripe.com/v1/charges HTTP/1.1\r\nHost: api.stripe.com\r\nConnection: close\r\n\r\n").unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            resp
        }));
    }
    let responses: Vec<String> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    let ok_resps: Vec<&String> = responses
        .iter()
        .filter(|r| r.starts_with("HTTP/1.1 200"))
        .collect();
    let blocked_resps: Vec<&String> = responses.iter().filter(|r| r.contains("429")).collect();
    assert_eq!(
        ok_resps.len(),
        2,
        "atomic cap=2 violated! ok={} responses={responses:?}",
        ok_resps.len()
    );
    assert_eq!(
        blocked_resps.len(),
        8,
        "expected 8 cap-blocked 429 responses: {responses:?}"
    );
    assert_eq!(
        upstream_hits.load(Ordering::SeqCst),
        2,
        "upstream saw >2 calls!"
    );
    for r in ok_resps {
        assert!(!r.contains(secret), "secret leaked!");
        assert!(r.contains("token=[REDACTED]"), "{r}");
        let expected_cl = format!("Content-Length: {}", "token=[REDACTED]".len());
        assert!(
            r.contains(&expected_cl),
            "stale Content-Length after masking: {r}"
        );
    }
    proxy.revoke();

    // P0-4: Verify pre-flight `runner.rs` sees the EXACT SAME 24h counter recorded by proxy.rs!
    assert_eq!(
        count_rolling_24h_usage(UsageKind::TestApi, RepoKey(&repo_id), "stripe", &env_map),
        2
    );
    let (c_pre, o_pre, e_pre) = run_pdd(
        &repo,
        &home,
        &state,
        &["test", "billing", "--live-local", "--json"],
        &[],
    );
    assert_eq!(c_pre, 3, "{o_pre}{e_pre}");
    assert!(
        e_pre.contains("PDD blocked test-api stripe: 24h cap reached."),
        "runner pre-flight missed proxy-recorded 24h usage: {e_pre}"
    );
}

#[test]
fn p0_8_mutations_blocks_path_traversal_runs_sandboxed_and_aborts_on_failed_baseline() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    let host_secret = home.join("host_secret.txt");
    fs::write(&host_secret, "SECRET").unwrap();

    let repo = tmp.path().join("mut-repo");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::write(
        repo.join("prompts/app.prompt.md"),
        "# App\n\n- Must validate inputs.\n- Must reject overflow.\n",
    )
    .unwrap();
    init_git_repo(&repo, "{}");

    // 1. Path traversal in PDD_MUTATION_PROMPT -> exit 2!
    let (c_trav, _, e_trav) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations"],
        &[("PDD_MUTATION_PROMPT", "../../etc/passwd")],
    );
    assert_eq!(c_trav, 2, "{e_trav}");

    // 1b. P0-5: Unapproved repository MUST fail closed (exit 3, `not_proved`, ZERO sandbox execution)!
    let marker = tmp.path().join("unapproved-mut-marker");
    let marker_cmd = format!("touch '{}'", marker.display());
    let (c_unap, o_unap, e_unap) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--json"],
        &[("PDD_MUTATION_CHECK_CMD", &marker_cmd)],
    );
    assert_eq!(c_unap, 3, "{o_unap}{e_unap}");
    let ju: Value = serde_json::from_str(o_unap.trim()).unwrap();
    assert_eq!(ju["status"], "not_proved");
    assert_eq!(ju["outcome"], "Not proved");
    assert!(!marker.exists(), "unapproved repo executed mutation check!");

    // Approve repo for baseline & sandbox containment tests below.
    let mut app_env = BTreeMap::new();
    app_env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    save_repo_approval(&canonical_repo_identity(&repo), &app_env).unwrap();

    // 2. Broken baseline check MUST abort with `baseline_failed` (exit 1), NEVER claim `strong`/`Proved`!
    let (c_base, o_base, e_base) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--json"],
        &[("PDD_MUTATION_CHECK_CMD", "exit 1")],
    );
    assert_eq!(c_base, 1, "{o_base}{e_base}");
    let jb: Value = serde_json::from_str(o_base.trim()).unwrap();
    assert_eq!(jb["status"], "baseline_failed");
    assert_eq!(jb["outcome"], "Failed");

    // 3. Check trying to read real $HOME/host_secret.txt MUST fail baseline inside sandbox!
    let read_host_cmd = format!("test -r '{}'", host_secret.display());
    let (c_sb, o_sb, e_sb) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--json"],
        &[("PDD_MUTATION_CHECK_CMD", &read_host_cmd)],
    );
    assert_eq!(c_sb, 1, "{o_sb}{e_sb}");
    let jsb: Value = serde_json::from_str(o_sb.trim()).unwrap();
    assert_eq!(
        jsb["status"], "baseline_failed",
        "mutation check ran unsandboxed on host and read real $HOME!"
    );
}

#[test]
fn p0_9_self_test_fails_closed_without_probe_interpreter() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    let mut env = BTreeMap::new();
    env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());

    // Simulated sandbox where liveness passes, file probes deny, but host-socket & network
    // probes have NO interpreter and print NO_PROBE_INTERPRETER -> MUST FAIL CLOSED!
    let empty = BTreeMap::new();
    let fake_exec = |_prog: &str, args: &[String], _timeout: u64| -> Result<ExecResult, String> {
        let joined = args.join(" ");
        let cmd_str = if joined.contains("PDD_SANDBOX_ALIVE") {
            "echo PDD_SANDBOX_ALIVE"
        } else if joined.contains("NO_PROBE_INTERPRETER") {
            "echo NO_PROBE_INTERPRETER; exit 0"
        } else {
            "exit 1"
        };
        Ok(run_direct_command(
            "/bin/sh",
            &["-c".to_string(), cmd_str.to_string()],
            Path::new("/"),
            &empty,
            5_000,
        ))
    };

    let report = run_sandbox_self_test("test-no-interp", false, None, &fake_exec, &home, &env);
    assert!(
        !report.passed,
        "self-test MUST fail closed when probe interpreter is missing!"
    );
}

#[test]
fn p0_10_p1_4_p1_7_unconditional_unsafe_refusal_per_backend_attestation_owner_approve_and_arg_order(
) {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("clean-home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    // 1. P0-10: Even on a 100% credential-free host, `--unsafe-no-sandbox` exits 2!
    let repo = tmp.path().join("clean-repo");
    init_git_repo(
        &repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}},
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "true"}]}
}"#,
    );
    let (c_un, _, e_un) = run_pdd(
        &repo,
        &home,
        &state,
        &["test", "app", "--live-local", "--unsafe-no-sandbox"],
        &[],
    );
    assert_eq!(c_un, 2, "{e_un}");
    assert!(e_un.contains("--unsafe-no-sandbox is forbidden"), "{e_un}");

    // 2. P1-4: Per-backend attestations do NOT clobber each other!
    let mut env = BTreeMap::new();
    env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    write_sandbox_attestation("bwrap", true, "os ok", &env).unwrap();
    write_sandbox_attestation("vm-lima", false, "vm failed", &env).unwrap();
    assert!(read_sandbox_attestation("bwrap", &env).unwrap().passed);
    assert!(!read_sandbox_attestation("vm-lima", &env).unwrap().passed);

    // 3. P1-7: Approving a queued `owner` via `pdd approvals --approve` activates skip mode!
    let (c_q, _, e_q) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "test",
            "app",
            "--live-local",
            "--dangerously-skip-permissions",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_REPO_OWNER", "acme-corp")],
    );
    assert_eq!(c_q, 3, "{e_q}");
    assert_eq!(e_q, "Queued for approval. Run pdd approvals.\n");

    let (c_ap, o_ap, e_ap) = run_pdd(
        &repo,
        &home,
        &state,
        &["approvals", "--approve", "--json"],
        &[("PDD_TEST_PASSKEY_SIGNED", "1")],
    );
    assert_eq!(c_ap, 0, "{o_ap}{e_ap}");

    let (c_after, o_after, e_after) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "test",
            "app",
            "--live-local",
            "--dangerously-skip-permissions",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_REPO_OWNER", "acme-corp")],
    );
    assert_eq!(
        c_after, 0,
        "after owner approval, skip mode must succeed: {o_after}{e_after}"
    );

    // 4. P1-7: Reversed `pdd codex --sandbox vm --agent-sandbox exec` intercepts cleanly!
    let rev = parse_argv(
        &[
            "codex".to_string(),
            "--sandbox".to_string(),
            "vm".to_string(),
            "--agent-sandbox".to_string(),
            "exec".to_string(),
        ],
        |_| None,
    )
    .unwrap();
    assert!(rev.options.contains_key("--agent-sandbox"));
    assert_eq!(
        rev.options.get("--sandbox").and_then(|v| v.as_str()),
        Some("vm")
    );
    assert_eq!(rev.operands, vec!["exec"]);
}

#[test]
fn r2_p0_2_p0_3_p1_1_proxy_host_port_pinning_exact_need_isolation_and_exact_diagnostics() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let sock_dir = tmp.path().join("s");
    let state = tmp.path().join("state");
    fs::create_dir_all(&sock_dir).unwrap();
    fs::create_dir_all(&state).unwrap();

    // Local mock upstream HTTP server echoing "UPSTREAM_OK".
    let upstream = TcpListener::bind("127.0.0.1:0").unwrap();
    let up_addr = upstream.local_addr().unwrap();
    let up_handle = thread::spawn(move || {
        for _ in 0..2 {
            if let Ok((mut s, _)) = upstream.accept() {
                let mut buf = [0u8; 4096];
                let _ = s.read(&mut buf);
                let resp =
                    "HTTP/1.1 200 OK\r\nContent-Length: 11\r\nConnection: close\r\n\r\nUPSTREAM_OK";
                let _ = s.write_all(resp.as_bytes());
            }
        }
    });

    let mut env = BTreeMap::new();
    env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());

    let route_bare = TestApiProxyRoute {
        approval: ProxyApproval {
            need: "app_stripe".to_string(),
            repo: "repo-r2".to_string(),
            connected: true,
            repo_linked: true,
            server_signed: true,
            approved_hosts: vec!["api.stripe.com".to_string()],
            approved_limits: Some(TestApiLimits {
                max_calls_per_run: 10,
                max_calls_per_24h: 20,
            }),
        },
        repo_limits: TestApiLimits {
            max_calls_per_run: 10,
            max_calls_per_24h: 20,
        },
        profile_limits: None,
        pdd_limits: TestApiLimits {
            max_calls_per_run: 10,
            max_calls_per_24h: 20,
        },
        secret_value: "sk_test_r2_secret_value".to_string(),
        upstream_override: Some(up_addr),
    };
    let route_explicit_port = TestApiProxyRoute {
        approval: ProxyApproval {
            need: "custom".to_string(),
            repo: "repo-r2".to_string(),
            connected: true,
            repo_linked: true,
            server_signed: true,
            approved_hosts: vec!["api.example.com:8443".to_string()],
            approved_limits: Some(TestApiLimits {
                max_calls_per_run: 10,
                max_calls_per_24h: 20,
            }),
        },
        repo_limits: TestApiLimits {
            max_calls_per_run: 10,
            max_calls_per_24h: 20,
        },
        profile_limits: None,
        pdd_limits: TestApiLimits {
            max_calls_per_run: 10,
            max_calls_per_24h: 20,
        },
        secret_value: "sk_test_r2_port_secret".to_string(),
        upstream_override: Some(up_addr),
    };

    let proxy = SandboxProxy::start_with_test_apis_and_owners(
        "r2-proxy",
        "repo-r2",
        &sock_dir,
        &BTreeMap::new(),
        &BTreeMap::new(),
        vec![route_bare, route_explicit_port],
        &env,
    )
    .unwrap();

    let send = |raw_req: &str| -> String {
        let mut s = TcpStream::connect(("127.0.0.1", proxy.tcp_port())).unwrap();
        s.write_all(raw_req.as_bytes()).unwrap();
        let mut resp = String::new();
        let _ = s.read_to_string(&mut resp);
        resp
    };

    // P0-3: Exact need isolation — harmless need `"app"` MUST NOT unlock `"app_stripe"`!
    proxy.set_active_clause_needs(Some(BTreeSet::from(["app".to_string()])));
    let r_prefix = send("GET http://api.stripe.com/v1 HTTP/1.1\r\nHost: api.stripe.com\r\n\r\n");
    assert!(
        r_prefix.contains("403 Forbidden"),
        "prefix bypass allowed 'app' to reach 'app_stripe': {r_prefix}"
    );

    // Enable exact needs now.
    proxy.set_active_clause_needs(Some(BTreeSet::from([
        "app_stripe".to_string(),
        "custom".to_string(),
    ])));

    // P0-2: Bare approved host `"api.stripe.com"` MUST reject arbitrary port `:9999`!
    let r_bad_port =
        send("GET http://api.stripe.com:9999/v1 HTTP/1.1\r\nHost: api.stripe.com:9999\r\n\r\n");
    assert!(
        r_bad_port.contains("403 Forbidden"),
        "bare host accepted arbitrary port :9999: {r_bad_port}"
    );

    // Bare approved host allows default port (80 -> pinned TLS 443 in prod, loopback override in debug).
    let r_bare_ok = send("GET http://api.stripe.com/v1 HTTP/1.1\r\nHost: api.stripe.com\r\n\r\n");
    assert!(
        r_bare_ok.starts_with("HTTP/1.1 200"),
        "bare host on default port failed: {r_bare_ok}"
    );

    // P0-2: Explicit `"api.example.com:8443"` rejects `:80` and `:443`, allows `:8443`!
    let r_port_mismatch =
        send("GET http://api.example.com/v1 HTTP/1.1\r\nHost: api.example.com\r\n\r\n");
    assert!(
        r_port_mismatch.contains("403 Forbidden"),
        "explicit host:8443 wrongly matched port 80: {r_port_mismatch}"
    );
    let r_port_ok =
        send("GET http://api.example.com:8443/v1 HTTP/1.1\r\nHost: api.example.com:8443\r\n\r\n");
    assert!(
        r_port_ok.starts_with("HTTP/1.1 200"),
        "explicit host:8443 failed to match approved port: {r_port_ok}"
    );

    // P1-1: Exact diagnostic wording for HardBlocked, DeniedUnlisted, and unlisted localhost:5432!
    let _ = proxy.drain_attempts();
    let r_local = send("GET http://localhost:5432/ HTTP/1.1\r\nHost: localhost:5432\r\n\r\n");
    assert!(r_local.contains("403 Forbidden"), "{r_local}");
    let attempts = proxy.drain_attempts();
    assert_eq!(attempts.len(), 1);
    assert_eq!(attempts[0].kind(), SandboxAttemptKind::Host);
    assert_eq!(attempts[0].disposition(), SandboxDisposition::HardBlocked);
    assert_eq!(
        attempts[0].format_diagnostic(),
        "PDD blocked host localhost:5432: prohibited by the sandbox."
    );
    assert_eq!(
        SandboxAttempt::new(
            SandboxAttemptKind::Host,
            "169.254.169.254",
            SandboxDisposition::HardBlocked,
            vec![]
        )
        .format_diagnostic(),
        "PDD blocked host 169.254.169.254: prohibited by the sandbox."
    );
    assert_eq!(
        SandboxAttempt::new(
            SandboxAttemptKind::Host,
            "example.com",
            SandboxDisposition::DeniedUnlisted,
            vec![]
        )
        .format_diagnostic(),
        "PDD blocked host example.com: no need covers this attempt."
    );

    proxy.revoke();
    let _ = up_handle.join();
}

#[test]
fn r2_p0_4_seatbelt_scoped_exec_launchctl_deny_endpoints_ro_same_sandbox_and_no_proxy() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let root = tmp.path().join("sb");
    let work = root.join("w");
    let home = root.join("h");
    let stmp = root.join("t");
    let report = root.join("r");
    let real_home = tmp.path().join("real-home");
    let real_repo = tmp.path().join("real-repo");
    for d in [&work, &home, &stmp, &report, &real_home, &real_repo] {
        fs::create_dir_all(d).unwrap();
    }

    let policy = SeatbeltPolicy {
        sandbox_root: &root,
        real_home: &real_home,
        real_repo_root: &real_repo,
        proxy_port: Some(43210),
        allowed_local_ports: &[18421],
        allowed_bind_ports: &[18421],
        extra_ro_tool_dirs: &[],
    };
    let rendered = render_seatbelt_profile(&policy);

    assert!(
        !rendered.lines().any(|l| l.trim() == "(allow process-exec)"),
        "blanket (allow process-exec) must NOT appear:\n{rendered}"
    );
    assert!(rendered.contains("(allow process-exec\n"), "{rendered}");
    assert!(rendered.contains("\"/bin/launchctl\""), "{rendered}");
    assert!(
        rendered.contains("\"com.apple.xpc.launchd\""),
        "launchd Mach lookup denial missing:\n{rendered}"
    );
    assert!(
        rendered.contains("(allow signal (target same-sandbox))"),
        "{rendered}"
    );
    assert!(
        rendered.contains("(allow process-info* (target same-sandbox))"),
        "{rendered}"
    );

    let read_start = rendered.find("(allow file-read*").unwrap();
    let write_start = rendered.find("(allow file-read* file-write*").unwrap();
    let read_section = &rendered[read_start..write_start];
    let write_section = &rendered[write_start..];
    assert!(
        read_section.contains("/e.json\""),
        "e.json must be readable:\n{read_section}"
    );
    assert!(
        !write_section.contains("/e.json\""),
        "e.json must NEVER be writable:\n{write_section}"
    );

    // Verify sandboxed program spawn wrapper exports NO_PROXY & no_proxy for loopback ports!
    let wrapped = wrap_check_with_sandboxed_program_spawns(
        &[SandboxedProgramSpawn {
            need_id: "relay".to_string(),
            rel_program: "scripts/relay.py".to_string(),
            args: vec![],
            ports: BTreeMap::from([("relay".to_string(), 18421)]),
        }],
        "echo ok",
    );
    assert!(
        wrapped.contains("export NO_PROXY=\"127.0.0.1,localhost,::1${NO_PROXY:+,$NO_PROXY}\""),
        "{wrapped}"
    );
    assert!(
        wrapped.contains("export no_proxy=\"$NO_PROXY\""),
        "{wrapped}"
    );
}

#[test]
fn r2_p0_5_mutations_vm_untrusted_and_trust_base_fail_closed() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let empty_path = tmp.path().join("empty-bin");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&empty_path).unwrap();

    let repo = tmp.path().join("mut-r2");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::write(
        repo.join("prompts/app.prompt.md"),
        "# App\n\n- Must validate inputs.\n",
    )
    .unwrap();
    init_git_repo(&repo, "{}");

    let mut env = BTreeMap::new();
    env.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    save_repo_approval(&canonical_repo_identity(&repo), &env).unwrap();

    // 1. Untrusted repo + `--sandbox os` -> exit 2!
    let (c_os, _, e_os) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--sandbox", "os"],
        &[("PDD_LIVE_LOCAL_REPO_TRUST", "untrusted")],
    );
    assert_eq!(c_os, 2, "{e_os}");

    // 2. `--sandbox vm` when no VM exists -> exit 3 + VM blocked message (zero OS downgrade)!
    let empty_path_str = empty_path.display().to_string();
    let (c_vm, _, e_vm) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "prove",
            "--check-mutations",
            "--trust-worktree",
            "--sandbox",
            "vm",
            "--json",
        ],
        &[
            ("PATH", &empty_path_str),
            ("PDD_MUTATION_CHECK_CMD", "true"),
        ],
    );
    assert_eq!(c_vm, 3, "{e_vm}");
    assert!(
        e_vm.contains("Blocked by VM sandbox. Run pdd doctor."),
        "expected VM fail-closed message: {e_vm}"
    );

    // 3. Untrusted repo without explicit `--sandbox` selects VM and fails closed when unavailable!
    let (c_un, _, e_un) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--trust-worktree", "--json"],
        &[
            ("PATH", &empty_path_str),
            ("PDD_LIVE_LOCAL_REPO_TRUST", "untrusted"),
            ("PDD_MUTATION_CHECK_CMD", "true"),
        ],
    );
    assert_eq!(c_un, 3, "{e_un}");
    assert!(
        e_un.contains("Blocked by VM sandbox. Run pdd doctor."),
        "{e_un}"
    );

    // 4. `--trust-base` with unresolvable base ref MUST fail closed (`not_proved`, exit 3),
    //    NEVER falling back to untrusted worktree `pdd.json`!
    let (c_tb, o_tb, e_tb) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "prove",
            "--check-mutations",
            "--base",
            "refs/heads/no-such-base",
            "--json",
        ],
        &[("PDD_MUTATION_CHECK_CMD", "true")],
    );
    assert_eq!(c_tb, 3, "{o_tb}{e_tb}");
    let jtb: Value = serde_json::from_str(o_tb.trim()).unwrap();
    assert_eq!(jtb["status"], "not_proved");
    assert_eq!(jtb["outcome"], "Not proved");
}

#[test]
fn r2_p1_2_p1_3_docker_mount_csv_injection_and_lima_instance_validation() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let tool_parent = tempfile::tempdir_in("/tmp").unwrap();
    let real_home = tmp.path().join("home");
    let real_repo = tmp.path().join("repo");
    let sb_root = tmp.path().join("sb");
    let csv_evil = tool_parent.path().join("bin,readonly=0");
    let safe_tool = tool_parent.path().join("pdd-e2e-stub-bin");
    for d in [&real_home, &real_repo, &sb_root, &csv_evil, &safe_tool] {
        fs::create_dir_all(d).unwrap();
    }

    // CSV `--mount` injection rejected!
    assert!(
        validate_safe_container_ro_mount(&csv_evil, &real_home, &real_repo, &sb_root).is_none(),
        "CSV injection dir with comma must be rejected!"
    );
    // Sensitive system & home/repo/sandbox prefixes rejected!
    for forbidden in [
        Path::new("/etc"),
        Path::new("/etc/ssh"),
        Path::new("/var"),
        Path::new("/tmp"),
        real_home.as_path(),
        real_repo.as_path(),
        sb_root.as_path(),
    ] {
        assert!(
            validate_safe_container_ro_mount(forbidden, &real_home, &real_repo, &sb_root).is_none(),
            "forbidden mount {} should be rejected!",
            forbidden.display()
        );
    }
    // Safe isolated tool directory is accepted and canonicalized!
    let ok = validate_safe_container_ro_mount(&safe_tool, &real_home, &real_repo, &sb_root);
    assert!(ok.is_some(), "safe tool subdir should be allowed");

    // P1-3: `PDD_LIMA_INSTANCE` strict regex validation!
    assert!(is_valid_lima_instance_name("pdd-sandbox"));
    assert!(is_valid_lima_instance_name("vm_01.local"));
    for bad in ["", "-flag", "foo:bar", "../escape", "a b", &"a".repeat(65)] {
        assert!(
            !is_valid_lima_instance_name(bad),
            "invalid Lima instance `{bad}` must be rejected"
        );
    }
    let mut env = BTreeMap::new();
    env.insert("PDD_LIMA_INSTANCE".to_string(), "-evil:flag".to_string());
    let ep = tmp.path().join("e.json");
    fs::write(&ep, "{}\n").unwrap();
    let err = prepare_vm_backend(&real_repo, &real_repo, &ep, "r2vm1", &env).unwrap_err();
    assert!(err.contains("Invalid PDD_LIMA_INSTANCE"), "{err}");
}

#[test]
fn r2_p1_4_prove_real_flag_validates_against_trusted_base_pdd_json() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("base-real");
    init_git_repo(
        &repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {"check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}},
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "true"}]}
}"#,
    );

    // Worktree adds an uncommitted `real` need `prod_email` NOT present on base ref!
    fs::write(
        repo.join("pdd.json"),
        r#"{
  "needs": {
    "sh": {"kind": "tool", "binary": "sh"},
    "prod_email": {"kind": "real", "target": "live@example.com", "limits": {"max_calls_per_run": 1}, "human": "Approve live email."}
  },
  "runtime_parts": ["app"],
  "proof_clauses": {
    "check": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]},
    "send": {"parts": ["app"], "level": "Live-local", "needs": ["prod_email"]}
  },
  "verify": {"checks": [{"id": "check", "when": ["**"], "run": "true"}]}
}"#,
    )
    .unwrap();

    // Default `--trust-base`: MUST validate `--real prod_email` against base `pdd.json` -> exit 2!
    let (c_base, _, e_base) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--real", "prod_email"],
        &[],
    );
    assert_eq!(
        c_base, 2,
        "worktree-only real need must be rejected under default --trust-base: {e_base}"
    );
    assert!(
        e_base.contains("--real prod_email must name a declared real need."),
        "{e_base}"
    );

    // Explicit `--trust-worktree`: accepts worktree declaration and proceeds past exit-2 flag check!
    let (c_wt, _, e_wt) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--trust-worktree", "--real", "prod_email"],
        &[],
    );
    assert_ne!(
        c_wt, 2,
        "--trust-worktree should accept worktree-declared real need: {e_wt}"
    );
}

#[test]
fn r2_p0_2_pinned_proxy_forwarding_ignores_ambient_host_proxy_env() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let upstream = TcpListener::bind("127.0.0.1:0").unwrap();
    let up_addr = upstream.local_addr().unwrap();
    upstream.set_nonblocking(true).unwrap();
    let secret = "sk_test_noproxy_secret_999";
    let expected_auth = format!("Bearer {secret}");
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_c = Arc::clone(&stop);
    let up_handle = thread::spawn(move || {
        while !stop_c.load(Ordering::SeqCst) {
            match upstream.accept() {
                Ok((mut s, _)) => {
                    let _ = s.set_nonblocking(false);
                    let mut buf = [0u8; 4096];
                    let n = s.read(&mut buf).unwrap_or(0);
                    let req_text = String::from_utf8_lossy(&buf[..n]).to_string();
                    let has_secret = req_text.lines().any(|l| {
                        l.to_ascii_lowercase().starts_with("authorization:")
                            && l.contains(&expected_auth)
                    });
                    let body = if has_secret {
                        "NOPROXY_OK"
                    } else {
                        "MISSING_AUTH"
                    };
                    let resp = format!(
                        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                        body.len()
                    );
                    let _ = s.write_all(resp.as_bytes());
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(std::time::Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let repo = tmp.path().join("noproxy-repo");
    fs::create_dir_all(repo.join("scripts")).unwrap();
    fs::write(
        repo.join("scripts/probe_api.py"),
        r#"import os, socket
sock = os.environ.get("PDD_HTTP_PROXY_SOCKET")
if sock:
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.connect(sock)
else:
    host, port = os.environ["HTTP_PROXY"].replace("http://", "").split(":")
    s = socket.create_connection((host, int(port)))
s.sendall(b"GET http://api.stripe.com/v1/charges HTTP/1.1\r\nHost: api.stripe.com\r\nConnection: close\r\n\r\n")
chunks = []
while True:
    c = s.recv(4096)
    if not c:
        break
    chunks.append(c)
data = b"".join(chunks)
assert b"NOPROXY_OK" in data, f"unexpected response: {data!r}"
"#,
    )
    .unwrap();
    init_git_repo(
        &repo,
        r#"{
  "needs": {
    "py": {"kind": "tool", "binary": "python3"},
    "stripe": {
      "kind": "test-api",
      "hosts": ["api.stripe.com"],
      "limits": {"max_calls_per_run": 5, "max_calls_per_24h": 10},
      "human": "Connect Stripe test key."
    }
  },
  "runtime_parts": ["billing"],
  "proof_clauses": {
    "charge": {"parts": ["billing"], "level": "Live-local", "needs": ["py", "stripe"]}
  },
  "verify": {
    "checks": [
      {
        "id": "charge",
        "when": ["**"],
        "run": "python3 scripts/probe_api.py"
      }
    ]
  }
}"#,
    );

    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    let repo_id = canonical_repo_identity(&repo);
    save_repo_approval(&repo_id, &env_map).unwrap();
    let binding = KeychainBinding {
        need: "stripe".to_string(),
        repo: repo_id,
        hosts: vec!["api.stripe.com".to_string()],
        approved_limits: TestApiLimits {
            max_calls_per_run: 5,
            max_calls_per_24h: 10,
        },
        auth_mode: TestApiAuthMode::ScopedToken,
        pattern_source: PatternSource::Builtin,
        server_signed: true,
        token_id: "tok-noproxy".to_string(),
        helper: SIGNED_KEYCHAIN_HELPER.to_string(),
    };
    save_keychain_binding(&binding, secret, &env_map).unwrap();

    // Poison ambient host HTTP_PROXY / HTTPS_PROXY / ALL_PROXY with dead port 1!
    // Because `forward_pinned_http_request` sets `.no_proxy()`, forwarding MUST still succeed!
    let upstream_map = format!("api.stripe.com={up_addr}");
    let (code, stdout, stderr) = run_pdd(
        &repo,
        &home,
        &state,
        &["test", "billing", "--live-local", "--json"],
        &[
            ("PDD_TEST_API_UPSTREAM_MAP", &upstream_map),
            ("HTTP_PROXY", "http://127.0.0.1:1"),
            ("HTTPS_PROXY", "http://127.0.0.1:1"),
            ("ALL_PROXY", "http://127.0.0.1:1"),
        ],
    );
    stop.store(true, Ordering::SeqCst);
    let _ = up_handle.join();
    assert_eq!(
        code, 0,
        "forward_pinned_http_request honored ambient proxy instead of .no_proxy()! stdout={stdout} stderr={stderr}"
    );
}
