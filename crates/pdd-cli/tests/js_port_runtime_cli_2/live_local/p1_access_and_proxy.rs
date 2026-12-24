//! End-to-end Live-Local P1 (`#4304`) integration tests:
//! - `pdd connect <need>` strict validation, built-in & owner `--must-match`, secret rejection,
//!   passkey fail-closed, keychain failure fail-closed, single-repo link isolation
//! - Outside-sandbox proxy: auth header stripping, real test key swap, `[REDACTED]` secret masking,
//!   unbypassable `min(repo, approved, profile, pdd)` per-run & persistent rolling 24h caps
//! - Passkey-signed skip mode (`pdd auto-approve on/off`, `--dangerously-skip-permissions`,
//!   `pdd approvals [--approve] [--json]`)
//! - Offline `ProofHashManifest` staleness detection & real `pdd prove --check-mutations`

use pdd_cli::live_local::runner::evaluate_prior_live_state_with_hashes;
use pdd_cli::live_local::sandbox::{
    authorize_proxy_call, ProxyApproval, ProxyRequestInfo, SandboxProxy, TestApiProxyRoute,
};
use pdd_core::live_local::{
    canonical_repo_identity, find_keychain_binding, load_repo_live_local_declarations,
    save_repo_approval, PriorLiveState, TestApiLimits,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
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
fn pdd_connect_validates_strictly_stores_via_signed_keychain_and_never_echoes_secret() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    // 1. Repo with forbidden `must_match` in pdd.json -> exit 2, 0 writes.
    let bad_repo = tmp.path().join("bad-must-match");
    init_git_repo(
        &bad_repo,
        r#"{
  "needs": {
    "stripe": {
      "kind": "test-api",
      "hosts": ["api.stripe.com"],
      "limits": {"max_calls_per_run": 10, "max_calls_per_24h": 50},
      "human": "Create a Stripe test key.",
      "must_match": ".*"
    }
  }
}"#,
    );
    let (c_bad, _, e_bad) = run_pdd(&bad_repo, &home, &state, &["connect", "stripe"], &[]);
    assert_eq!(c_bad, 2, "{e_bad}");
    assert!(
        e_bad.contains("repo config cannot supply must_match or credentials"),
        "{e_bad}"
    );

    // 2. Valid Stripe + GitHub + custom-host repo.
    let repo_a = tmp.path().join("repo-a");
    init_git_repo(
        &repo_a,
        r#"{
  "needs": {
    "stripe": {
      "kind": "test-api",
      "hosts": ["api.stripe.com"],
      "limits": {"max_calls_per_run": 10, "max_calls_per_24h": 50},
      "human": "Create a Stripe test key (rk_test_...)."
    },
    "github": {
      "kind": "test-api",
      "hosts": ["api.github.com"],
      "limits": {"max_calls_per_run": 5, "max_calls_per_24h": 20},
      "human": "Create a fine-grained single-test-repo token."
    },
    "custom": {
      "kind": "test-api",
      "hosts": ["sandbox.acme.test"],
      "limits": {"max_calls_per_run": 3, "max_calls_per_24h": 12},
      "human": "Paste an Acme sandbox token."
    }
  }
}"#,
    );

    // --copy-host-auth -> exit 2
    let (c_copy, _, e_copy) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "stripe", "--copy-host-auth"],
        &[],
    );
    assert_eq!(c_copy, 2);
    assert!(
        e_copy.contains("Refusing to copy host auth folders"),
        "{e_copy}"
    );

    // Non-interactive terminal -> exit 3 after printing human instructions
    let (c_nonint, o_nonint, e_nonint) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "stripe"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "0")],
    );
    assert_eq!(c_nonint, 3, "{o_nonint}{e_nonint}");
    assert!(o_nonint.contains("Create a Stripe test key"), "{o_nonint}");
    assert!(
        e_nonint.contains("Connect requires an interactive terminal."),
        "{e_nonint}"
    );

    // Unknown custom host without --must-match -> exit 2
    let (c_nomatch, _, e_nomatch) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "custom"],
        &[("PDD_LIVE_LOCAL_INTERACTIVE", "1")],
    );
    assert_eq!(c_nomatch, 2);
    assert!(
        e_nomatch.contains("No trusted must_match pattern for custom"),
        "{e_nomatch}"
    );

    // Live key `sk_live_99999` rejected by built-in Stripe pattern -> exit 1, NEVER echoed!
    let live_secret = "sk_live_NEVER_ECHO_99999";
    let (c_live, o_live, e_live) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "stripe"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "1"),
            ("PDD_TEST_HIDDEN_SECRET", live_secret),
            ("PDD_TEST_PASSKEY_SIGNED", "1"),
        ],
    );
    assert_eq!(c_live, 1, "{o_live}{e_live}");
    assert!(e_live.contains("Secret rejected for stripe"), "{e_live}");
    assert!(!o_live.contains(live_secret), "secret leaked to stdout!");
    assert!(!e_live.contains(live_secret), "secret leaked to stderr!");

    // Unsigned passkey -> exit 3, zero keychain storage
    let test_secret = "sk_test_STRIPE_VALID_12345";
    let (c_unsig, o_unsig, e_unsig) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "stripe"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "1"),
            ("PDD_TEST_HIDDEN_SECRET", test_secret),
            ("PDD_TEST_PASSKEY_SIGNED", "unsigned"),
        ],
    );
    assert_eq!(c_unsig, 3, "{o_unsig}{e_unsig}");
    assert!(
        e_unsig.contains("server-signed passkey verification"),
        "{e_unsig}"
    );
    assert!(!o_unsig.contains("Connected"), "{o_unsig}");

    // Keychain storage failure -> exit 3, NO `Connected` line!
    let (c_kfail, o_kfail, e_kfail) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "stripe"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "1"),
            ("PDD_TEST_HIDDEN_SECRET", test_secret),
            ("PDD_TEST_PASSKEY_SIGNED", "1"),
            ("PDD_TEST_KEYCHAIN_FAIL", "1"),
        ],
    );
    assert_eq!(c_kfail, 3, "{o_kfail}{e_kfail}");
    assert!(
        e_kfail.contains("Failed to store secret in signed OS keychain helper"),
        "{e_kfail}"
    );
    assert!(
        !o_kfail.contains("Connected"),
        "must not claim Connected on error: {o_kfail}"
    );

    // Successful Stripe connect -> exit 0, helper="signed-pdd-keychain", repo-bound, no secret echo!
    let (c_ok, o_ok, e_ok) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "stripe"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "1"),
            ("PDD_TEST_HIDDEN_SECRET", test_secret),
            ("PDD_TEST_PASSKEY_SIGNED", "1"),
        ],
    );
    assert_eq!(c_ok, 0, "{o_ok}{e_ok}");
    assert!(o_ok.contains("Connected stripe for repo"), "{o_ok}");
    assert!(o_ok.contains("(key)"), "{o_ok}");
    assert!(!o_ok.contains(test_secret), "secret leaked to stdout!");
    assert!(!e_ok.contains(test_secret), "secret leaked to stderr!");

    // Successful GitHub connect defaults to `scoped_token` mode.
    let (c_gh, o_gh, e_gh) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "github"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "1"),
            ("PDD_TEST_HIDDEN_SECRET", "github_pat_TEST_REPO_ONLY"),
            ("PDD_TEST_PASSKEY_SIGNED", "1"),
        ],
    );
    assert_eq!(c_gh, 0, "{o_gh}{e_gh}");
    assert!(o_gh.contains("(scoped_token)"), "{o_gh}");

    // Successful custom host connect with explicit owner `--must-match`.
    let (c_cust, o_cust, e_cust) = run_pdd(
        &repo_a,
        &home,
        &state,
        &["connect", "custom", "--must-match", "^acme_sbx_"],
        &[
            ("PDD_LIVE_LOCAL_INTERACTIVE", "1"),
            ("PDD_TEST_HIDDEN_SECRET", "acme_sbx_999"),
            ("PDD_TEST_PASSKEY_SIGNED", "1"),
        ],
    );
    assert_eq!(c_cust, 0, "{o_cust}{e_cust}");
    assert!(o_cust.contains("Connected custom"), "{o_cust}");

    // Single-repo binding isolation: repo_b cannot see repo_a's stripe binding!
    let repo_b = tmp.path().join("repo-b");
    fs::create_dir_all(&repo_b).unwrap();
    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    let bind_a = find_keychain_binding(&canonical_repo_identity(&repo_a), "stripe", &env_map);
    let bind_b = find_keychain_binding(&canonical_repo_identity(&repo_b), "stripe", &env_map);
    assert!(bind_a.is_some());
    assert_eq!(bind_a.unwrap().helper, "signed-pdd-keychain");
    assert!(bind_b.is_none(), "secret must NEVER link across repos!");
}

#[test]
fn outside_sandbox_proxy_strips_auth_swaps_key_masks_secrets_and_enforces_run_and_24h_caps() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let state = tmp.path().join("state");
    let sock_dir = tmp.path().join("socks");
    fs::create_dir_all(&state).unwrap();
    fs::create_dir_all(&sock_dir).unwrap();

    // 1. Unit-verify all 8 fail-closed authorize_proxy_call rules & effective_caps math.
    let bad_headers = vec![
        ("Authorization".to_string(), "Bearer spoofed".to_string()),
        ("X-Api-Key".to_string(), "spoofed_key".to_string()),
        ("Content-Type".to_string(), "application/json".to_string()),
    ];
    let req = ProxyRequestInfo {
        repo: "/repo/a".to_string(),
        host: "api.stripe.com".to_string(),
        headers: bad_headers,
    };
    let valid_approval = ProxyApproval {
        need: "stripe".to_string(),
        repo: "/repo/a".to_string(),
        connected: true,
        repo_linked: true,
        server_signed: true,
        approved_hosts: vec!["api.stripe.com".to_string()],
        approved_limits: Some(TestApiLimits {
            max_calls_per_run: 15,
            max_calls_per_24h: 80,
        }),
    };
    let repo_lim = TestApiLimits {
        max_calls_per_run: 10,
        max_calls_per_24h: 60,
    };
    let prof_lim = TestApiLimits {
        max_calls_per_run: 5,
        max_calls_per_24h: 100,
    };
    let pdd_lim = TestApiLimits {
        max_calls_per_run: 10,
        max_calls_per_24h: 40,
    };
    let secret = "sk_test_REAL_KEY_98765";
    let raw_log = format!("Authorization: Bearer {secret} -> ok");

    // Allowed + min(10, 15, 5, 10) = 5/run, min(60, 80, 100, 40) = 40/24h + stripped + masked!
    let dec = authorize_proxy_call(
        Some(&valid_approval),
        &req,
        Some(repo_lim),
        Some(prof_lim),
        Some(pdd_lim),
        0,
        3,
        Some(secret),
        Some(&raw_log),
    );
    assert!(dec.allowed, "{dec:?}");
    assert_eq!(dec.injected_need.as_deref(), Some("stripe"));
    assert_eq!(dec.effective_caps.per_run, 5);
    assert_eq!(dec.effective_caps.per_24h, 40);
    assert_eq!(dec.effective_caps.remaining_24h, 36);
    assert_eq!(dec.stripped_headers, vec!["authorization", "x-api-key"]);
    assert_eq!(
        dec.masked_log.as_deref(),
        Some("Authorization: Bearer [REDACTED] -> ok")
    );

    // Invalid (missing) pdd_limits -> invalid_caps
    let d_inv = authorize_proxy_call(
        Some(&valid_approval),
        &req,
        Some(repo_lim),
        None,
        None,
        0,
        0,
        Some(secret),
        Some(&raw_log),
    );
    assert!(!d_inv.allowed);
    assert_eq!(d_inv.reason.as_deref(), Some("invalid_caps"));
    assert_eq!(
        d_inv.masked_log.as_deref(),
        Some("Authorization: Bearer [REDACTED] -> ok")
    );

    // Repo cap exceeds approved_limits -> cap_unapproved
    let d_cap = authorize_proxy_call(
        Some(&valid_approval),
        &req,
        Some(TestApiLimits {
            max_calls_per_run: 25,
            max_calls_per_24h: 60,
        }),
        None,
        Some(pdd_lim),
        0,
        0,
        None,
        None,
    );
    assert!(!d_cap.allowed);
    assert_eq!(d_cap.reason.as_deref(), Some("cap_unapproved"));

    // 2. Real loopback mock upstream HTTP server + live SandboxProxy!
    let mock_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mock_addr = mock_listener.local_addr().unwrap();
    let received_headers: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let hdr_clone = Arc::clone(&received_headers);
    let mock_secret_echo = secret.to_string();

    thread::spawn(move || {
        for _ in 0..4 {
            let Ok((mut stream, _)) = mock_listener.accept() else {
                break;
            };
            let mut buf = [0u8; 4096];
            let n = stream.read(&mut buf).unwrap_or(0);
            let req_text = String::from_utf8_lossy(&buf[..n]).into_owned();
            hdr_clone.lock().unwrap().push(req_text);
            let body = format!("echoed={mock_secret_echo}");
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });

    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());

    // Cap: 2/run, 3/24h -> first 2 calls succeed, 3rd call blocked by per-run cap,
    // then a SECOND fresh proxy allows 1 more call (total 3/24h) and blocks the 4th by 24h cap!
    let make_route = || TestApiProxyRoute {
        approval: ProxyApproval {
            need: "stripe".to_string(),
            repo: "/repo/live-proxy".to_string(),
            connected: true,
            repo_linked: true,
            server_signed: true,
            approved_hosts: vec!["api.stripe.com".to_string()],
            approved_limits: Some(TestApiLimits {
                max_calls_per_run: 5,
                max_calls_per_24h: 3,
            }),
        },
        repo_limits: TestApiLimits {
            max_calls_per_run: 2,
            max_calls_per_24h: 3,
        },
        profile_limits: None,
        pdd_limits: TestApiLimits {
            max_calls_per_run: 50,
            max_calls_per_24h: 500,
        },
        secret_value: secret.to_string(),
        upstream_override: Some(mock_addr),
    };

    let send_proxy_http = |proxy_url: &str, target_url: &str| -> String {
        let addr = proxy_url.trim_start_matches("http://");
        let host = target_url
            .trim_start_matches("http://")
            .trim_start_matches("https://")
            .split('/')
            .next()
            .unwrap_or("api.stripe.com");
        let mut s = std::net::TcpStream::connect(addr).unwrap();
        let req = format!(
            "GET {target_url} HTTP/1.1\r\nHost: {host}\r\nAuthorization: Bearer SPOOFED_FROM_SANDBOX\r\nX-Api-Key: EVIL_HEADER\r\nConnection: close\r\n\r\n"
        );
        s.write_all(req.as_bytes()).unwrap();
        let mut out = String::new();
        let _ = s.read_to_string(&mut out);
        out
    };

    let proxy1 = SandboxProxy::start_with_test_apis(
        "run-p1-1",
        "/repo/live-proxy",
        &sock_dir,
        &BTreeMap::new(),
        vec![make_route()],
        &env_map,
    )
    .unwrap();
    let url1 = proxy1.http_proxy_url();

    // Call 1: allowed, real key injected, spoofed headers stripped, echoed secret masked!
    let r1 = send_proxy_http(&url1, "http://api.stripe.com/v1/charges");
    assert!(r1.starts_with("HTTP/1.1 200 OK"), "{r1}");
    assert!(
        r1.contains("echoed=[REDACTED]"),
        "secret not masked in response: {r1}"
    );
    assert!(
        !r1.contains(secret),
        "raw secret leaked through proxy: {r1}"
    );

    // Call 2: allowed (2/2 per run)
    let r2 = send_proxy_http(&url1, "http://api.stripe.com/v1/charges");
    assert!(r2.starts_with("HTTP/1.1 200 OK"), "{r2}");

    // Call 3: blocked by per-run cap!
    let r3 = send_proxy_http(&url1, "http://api.stripe.com/v1/charges");
    assert!(
        r3.contains("403") || r3.contains("429"),
        "expected per-run cap block: {r3}"
    );
    let att1 = proxy1.drain_attempts();
    assert!(
        att1.iter()
            .any(|a| a.format_diagnostic().contains("per-run cap reached")),
        "missing per-run cap attempt: {att1:?}"
    );

    // Unapproved host -> blocked (403)!
    let r_evil = send_proxy_http(&url1, "http://evil.example.com/steal");
    assert!(
        r_evil.contains("403"),
        "expected 403 unapproved host: {r_evil}"
    );
    proxy1.revoke();

    // Verify what upstream actually received on Call 1: real secret injected, spoofed stripped!
    let seen = received_headers.lock().unwrap();
    assert_eq!(
        seen.len(),
        2,
        "upstream should have received exactly 2 calls"
    );
    assert!(
        seen[0].to_ascii_lowercase().contains(&format!(
            "authorization: bearer {}",
            secret.to_ascii_lowercase()
        )),
        "{}",
        seen[0]
    );
    assert!(!seen[0].contains("SPOOFED_FROM_SANDBOX"), "{}", seen[0]);
    assert!(!seen[0].contains("EVIL_HEADER"), "{}", seen[0]);
    drop(seen);

    // Second fresh proxy run shares the persistent rolling 24h counter (2/3 already used):
    let sock_dir2 = tmp.path().join("socks2");
    fs::create_dir_all(&sock_dir2).unwrap();
    let proxy2 = SandboxProxy::start_with_test_apis(
        "run-p1-2",
        "/repo/live-proxy",
        &sock_dir2,
        &BTreeMap::new(),
        vec![make_route()],
        &env_map,
    )
    .unwrap();
    let url2 = proxy2.http_proxy_url();

    // Call 3 of 24h succeeds!
    let r2_1 = send_proxy_http(&url2, "http://api.stripe.com/v1/charges");
    assert!(r2_1.starts_with("HTTP/1.1 200 OK"), "{r2_1}");

    // Call 4 of 24h blocked by rolling 24h cap!
    let r2_2 = send_proxy_http(&url2, "http://api.stripe.com/v1/charges");
    assert!(
        r2_2.contains("403") || r2_2.contains("429"),
        "expected rolling 24h cap block: {r2_2}"
    );
    let att2 = proxy2.drain_attempts();
    assert!(
        att2.iter()
            .any(|a| a.format_diagnostic().contains("24h cap reached")),
        "missing 24h cap attempt: {att2:?}"
    );
    proxy2.revoke();
}

#[test]
fn passkey_signed_skip_mode_queues_unapproved_and_approvals_workflow_works_end_to_end() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("skip-repo");
    init_git_repo(
        &repo,
        r#"{
  "needs": {
    "sh": {"kind": "tool", "binary": "sh"},
    "stripe": {
      "kind": "test-api",
      "hosts": ["api.stripe.com"],
      "limits": {"max_calls_per_run": 5, "max_calls_per_24h": 25},
      "human": "Connect Stripe test key."
    }
  },
  "runtime_parts": ["app"],
  "proof_clauses": {
    "billing": {"parts": ["app"], "level": "Live-local", "needs": ["sh", "stripe"]}
  },
  "verify": {"checks": [{"id": "billing", "when": ["**"], "run": "true"}]}
}"#,
    );

    // 1. auto-approve forbids --unsafe-no-sandbox (exit 2)
    let (c_unsafe, _, e_unsafe) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "auto-approve",
            "on",
            "--owner",
            "promptdriven",
            "--unsafe-no-sandbox",
        ],
        &[("PDD_TEST_PASSKEY_SIGNED", "1")],
    );
    assert_eq!(c_unsafe, 2, "{e_unsafe}");
    assert!(
        e_unsafe.contains("Auto-approve forbids --unsafe-no-sandbox."),
        "{e_unsafe}"
    );

    // 2. auto-approve on with unsigned passkey fails closed (exit 3)
    let (c_unsig, _, e_unsig) = run_pdd(
        &repo,
        &home,
        &state,
        &["auto-approve", "on", "--owner", "promptdriven"],
        &[("PDD_TEST_PASSKEY_SIGNED", "unsigned")],
    );
    assert_eq!(c_unsig, 3, "{e_unsig}");
    assert!(
        e_unsig.contains("server-signed passkey verification"),
        "{e_unsig}"
    );

    // 3. auto-approve on with server-signed passkey succeeds (exit 0)
    let (c_on, o_on, e_on) = run_pdd(
        &repo,
        &home,
        &state,
        &["auto-approve", "on", "--owner", "promptdriven"],
        &[("PDD_TEST_PASSKEY_SIGNED", "1")],
    );
    assert_eq!(c_on, 0, "{o_on}{e_on}");
    assert!(
        o_on.contains("Auto-approve enabled for owner promptdriven"),
        "{o_on}"
    );

    // 4. Skip mode on UNAPPROVED owner queues `owner` item and exits 3 with 0 sandbox runs!
    let (c_q1, o_q1, e_q1) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--live-local",
            "--dangerously-skip-permissions",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_REPO_OWNER", "untrusted-org")],
    );
    assert_eq!(c_q1, 3, "{o_q1}{e_q1}");
    assert_eq!(e_q1, "Queued for approval. Run pdd approvals.\n");
    let j1: Value = serde_json::from_str(o_q1.trim()).unwrap();
    assert_eq!(j1["live_local"]["queued_approvals"][0]["kind"], "owner");

    // 5. Skip mode on APPROVED owner with unconnected stripe queues `key` item!
    let (c_q2, o_q2, e_q2) = run_pdd(
        &repo,
        &home,
        &state,
        &[
            "test",
            "my-app",
            "--live-local",
            "--dangerously-skip-permissions",
            "--json",
        ],
        &[("PDD_LIVE_LOCAL_REPO_OWNER", "promptdriven")],
    );
    assert_eq!(c_q2, 3, "{o_q2}{e_q2}");
    assert_eq!(e_q2, "Queued for approval. Run pdd approvals.\n");
    let j2: Value = serde_json::from_str(o_q2.trim()).unwrap();
    assert_eq!(j2["live_local"]["queued_approvals"][0]["kind"], "key");

    // 6. `pdd approvals --json` lists queued items with 0 passkey calls!
    let (c_list, o_list, e_list) = run_pdd(&repo, &home, &state, &["approvals", "--json"], &[]);
    assert_eq!(c_list, 0, "{o_list}{e_list}");
    let jl: Value = serde_json::from_str(o_list.trim()).unwrap();
    assert_eq!(jl["count"], 2, "{jl}");

    // 7. `pdd approvals --approve` fails closed on unsigned passkey (queue stays intact!)
    let (c_bad_app, _, e_bad_app) = run_pdd(
        &repo,
        &home,
        &state,
        &["approvals", "--approve"],
        &[("PDD_TEST_PASSKEY_SIGNED", "unsigned")],
    );
    assert_eq!(c_bad_app, 3, "{e_bad_app}");

    // 8. `pdd approvals --approve` with ONE server-signed passkey touch approves all queued items!
    let (c_app, o_app, e_app) = run_pdd(
        &repo,
        &home,
        &state,
        &["approvals", "--approve", "--json"],
        &[("PDD_TEST_PASSKEY_SIGNED", "1")],
    );
    assert_eq!(c_app, 0, "{o_app}{e_app}");
    let ja: Value = serde_json::from_str(o_app.trim()).unwrap();
    assert_eq!(ja["approved"], 2, "{ja}");

    // Queue is now empty!
    let (c_empty, o_empty, _) = run_pdd(&repo, &home, &state, &["approvals"], &[]);
    assert_eq!(c_empty, 0);
    assert_eq!(o_empty, "No pending approvals.\n");

    // 9. `pdd auto-approve off` disables with ZERO passkey/touch required!
    let (c_off, o_off, e_off) = run_pdd(&repo, &home, &state, &["auto-approve", "off"], &[]);
    assert_eq!(c_off, 0, "{o_off}{e_off}");
    assert_eq!(o_off, "Auto-approve disabled.\n");
}

#[test]
fn offline_proof_hashes_detect_staleness_and_mutation_check_flags_weak_stories() {
    let _docker_slot = super::acquire_docker_test_slot();
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();

    let repo = tmp.path().join("integrity-repo");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    let prompt_content = "# Billing\n\n- Must check rate cap before calling Stripe.\n- Must redact secret tokens in all output.\n";
    fs::write(repo.join("prompts/billing.prompt.md"), prompt_content).unwrap();
    fs::write(
        repo.join("user_stories/billing.md"),
        "# Billing Story\n\nChecks billing rules.\n",
    )
    .unwrap();
    init_git_repo(
        &repo,
        r#"{
  "needs": {"sh": {"kind": "tool", "binary": "sh"}},
  "runtime_parts": ["app"],
  "proof_clauses": {
    "billing": {"parts": ["app"], "level": "Live-local", "needs": ["sh"]}
  },
  "verify": {"checks": [{"id": "billing", "when": ["**"], "run": "test -f app.txt"}]}
}"#,
    );

    let mut env_map = BTreeMap::new();
    env_map.insert("PDD_STATE_DIR".to_string(), state.display().to_string());
    save_repo_approval(&canonical_repo_identity(&repo), &env_map).unwrap();

    // 1. Live proof succeeds and records offline ProofHashManifest in receipt.
    let (c1, o1, e1) = run_pdd(
        &repo,
        &home,
        &state,
        &["test", "billing", "--live-local", "--json"],
        &[],
    );
    assert_eq!(c1, 0, "{o1}{e1}");

    let decl = load_repo_live_local_declarations(&repo);
    let (st_cur, stale_cur) = evaluate_prior_live_state_with_hashes(&repo, &decl, &env_map);
    assert_eq!(st_cur, PriorLiveState::Current);
    assert!(stale_cur.is_empty());

    // 2. Edit prompt -> offline hash check immediately flags `prompt` as stale!
    fs::write(
        repo.join("prompts/billing.prompt.md"),
        format!("{prompt_content}- Added new rule.\n"),
    )
    .unwrap();
    let (st_after, stale_after) = evaluate_prior_live_state_with_hashes(&repo, &decl, &env_map);
    assert_eq!(st_after, PriorLiveState::Stale);
    assert_eq!(stale_after, vec!["prompt".to_string()]);

    // Restore original 2-rule prompt for mutation tests.
    fs::write(repo.join("prompts/billing.prompt.md"), prompt_content).unwrap();

    // 3. Weak Story mutation check (check command passes even when a rule is deleted) -> exit 1!
    let (c_weak, o_weak, e_weak) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--json"],
        &[(
            "PDD_MUTATION_CHECK_CMD",
            "grep -q 'rate cap' prompts/billing.prompt.md",
        )],
    );
    assert_eq!(c_weak, 1, "{o_weak}{e_weak}");
    let jw: Value = serde_json::from_str(o_weak.trim()).unwrap();
    assert_eq!(jw["status"], "weak");
    assert_eq!(jw["outcome"], "Failed");
    assert_eq!(jw["killed_rules"].as_array().unwrap().len(), 1);
    assert_eq!(jw["surviving_rules"].as_array().unwrap().len(), 1);
    // Real repo prompt must remain completely untouched!
    assert_eq!(
        fs::read_to_string(repo.join("prompts/billing.prompt.md")).unwrap(),
        prompt_content
    );

    // 4. Strong Story mutation check (check fails when EITHER rule is deleted) -> exit 0!
    let (c_strong, o_strong, e_strong) = run_pdd(
        &repo,
        &home,
        &state,
        &["prove", "--check-mutations", "--json"],
        &[(
            "PDD_MUTATION_CHECK_CMD",
            "grep -q 'rate cap' prompts/billing.prompt.md && grep -q 'redact secret' prompts/billing.prompt.md",
        )],
    );
    assert_eq!(c_strong, 0, "{o_strong}{e_strong}");
    let js: Value = serde_json::from_str(o_strong.trim()).unwrap();
    assert_eq!(js["status"], "strong");
    assert_eq!(js["outcome"], "Proved");
    assert_eq!(js["killed_rules"].as_array().unwrap().len(), 2);
    assert!(js["surviving_rules"].as_array().unwrap().is_empty());
}
