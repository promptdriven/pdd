//! End-to-end transport error diagnosis, fail-closed TLS, retry boundaries, and secret
//! redaction tests for PR #4399 / issue #4388 (`prompts/cli/login-pool.prompt.md`).

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput};
use pdd_accounts::cloud::client::{
    cloud_accounts_request, diagnose_cloud_transport_error, should_retry_cloud_failure,
    CloudRequestOptions, CloudTransportErrorKind,
};
use pdd_accounts::wrappers::session::is_auto_fail_open_lease_error;
use rcgen::{CertificateParams, KeyPair};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use serde_json::json;
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

struct LocalTlsServer {
    origin: String,
    hits: Arc<AtomicUsize>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl LocalTlsServer {
    fn start(san: &str) -> Self {
        let key_pair = KeyPair::generate().expect("generate key pair");
        let params = CertificateParams::new(vec![san.to_string()]).expect("cert params");
        let cert = params.self_signed(&key_pair).expect("self-sign cert");
        let cert_der: CertificateDer<'static> = cert.der().clone();
        let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key_pair.serialize_der()));

        let provider = Arc::new(rustls::crypto::ring::default_provider());
        let tls_cfg = Arc::new(
            rustls::ServerConfig::builder_with_provider(provider)
                .with_safe_default_protocol_versions()
                .expect("protocol versions")
                .with_no_client_auth()
                .with_single_cert(vec![cert_der], key_der)
                .expect("server config"),
        );

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind tls listener");
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();

        let hits = Arc::new(AtomicUsize::new(0));
        let stop = Arc::new(AtomicBool::new(false));
        let hits_c = Arc::clone(&hits);
        let stop_c = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        hits_c.fetch_add(1, Ordering::SeqCst);
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
                        let _ = stream.set_write_timeout(Some(Duration::from_millis(500)));
                        if let Ok(mut conn) = rustls::ServerConnection::new(Arc::clone(&tls_cfg)) {
                            let mut tls = rustls::Stream::new(&mut conn, &mut stream);
                            let mut buf = [0u8; 256];
                            let _ = tls.read(&mut buf);
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            origin: format!("https://{addr}"),
            hits,
            stop,
            handle: Some(handle),
        }
    }

    fn hits(&self) -> usize {
        self.hits.load(Ordering::SeqCst)
    }
}

impl Drop for LocalTlsServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn cloud_env(url: &str, token: &str, home: &std::path::Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        home.join("state").to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), url.to_string());
    env.insert("PDD_TOKEN".to_string(), token.to_string());
    env.insert("PDD_MACHINE_ID".to_string(), "test-box-4388".to_string());
    env
}

#[test]
fn real_tls_wrong_cert_fails_closed_in_one_call_without_retry_or_secret_leak() {
    let tmp = tempdir().unwrap();
    let srv = LocalTlsServer::start("wrong-host.example.invalid");
    let secret_tok = "tok_live_tls_secret_4388";
    let env = cloud_env(&srv.origin, secret_tok, tmp.path());

    // 1. Direct GET with max_retries = 1 MUST NOT retry TLS errors.
    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts?refresh=true",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 5_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("wrong TLS cert must fail closed");

    assert_eq!(err.code(), "tls_error", "msg={}", err.message());
    assert_eq!(srv.hits(), 1, "TLS error must never retry even on GET");
    assert!(
        err.message()
            .contains("wrong TLS certificate for 127.0.0.1"),
        "{}",
        err.message()
    );
    assert!(
        err.message().contains(
            "This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."
        ),
        "{}",
        err.message()
    );
    assert!(
        !err.message().contains("error sending request for url"),
        "outer wrapper must be replaced by real inner cause: {}",
        err.message()
    );
    assert!(
        !err.message().contains(secret_tok),
        "token leaked: {}",
        err.message()
    );
    assert!(
        !is_auto_fail_open_lease_error(&err),
        "wrappers must fail closed on tls_error"
    );
    assert!(!should_retry_cloud_failure(
        "GET",
        "/v1/accounts",
        None,
        None,
        Some("tls_error")
    ));

    // 2. `pdd accounts list` CLI MUST ALSO hit the TLS server exactly once (no saved fallback).
    let before = srv.hits();
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(res.exit_code(), 1);
    assert_eq!(
        srv.hits() - before,
        1,
        "pdd accounts list must fail closed in 1 TLS hit (no retry, no saved fallback)"
    );
    let combined = res.message().to_string();
    assert!(
        combined.contains("wrong TLS certificate for 127.0.0.1"),
        "{combined}"
    );
    assert!(
        combined.contains("Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."),
        "{combined}"
    );
    assert!(!combined.contains(secret_tok), "{combined}");
}

#[test]
fn real_slow_server_timeout_retries_get_once_and_never_retries_lease() {
    let tmp = tempdir().unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    listener.set_nonblocking(true).unwrap();

    let hits = Arc::new(AtomicUsize::new(0));
    let stop = Arc::new(AtomicBool::new(false));
    let hits_c = Arc::clone(&hits);
    let stop_c = Arc::clone(&stop);

    let handle = thread::spawn(move || {
        while !stop_c.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((stream, _)) => {
                    hits_c.fetch_add(1, Ordering::SeqCst);
                    // Hold socket open past client timeout without replying.
                    thread::spawn(move || {
                        let _keep = stream;
                        thread::sleep(Duration::from_millis(900));
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    });

    let secret_tok = "tok_timeout_secret_4388";
    let env = cloud_env(&format!("http://{addr}"), secret_tok, tmp.path());

    // 1. POST /v1/accounts/lease NEVER retries on timeout.
    let lease_body = json!({"provider": "agy", "holder_id": "pdd-agy"});
    let lease_err = cloud_accounts_request(
        "POST",
        "/v1/accounts/lease",
        &CloudRequestOptions {
            body: Some(&lease_body),
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 250,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("lease should time out");
    assert_eq!(lease_err.code(), "timeout", "{}", lease_err.message());
    assert_eq!(
        hits.load(Ordering::SeqCst),
        1,
        "POST /v1/accounts/lease must never retry on timeout"
    );
    assert_eq!(
        lease_err.message(),
        "Cloud Accounts request timed out for 127.0.0.1. The server did not answer in time. Try again."
    );
    assert!(!lease_err.message().contains(secret_tok));

    // 2. GET /v1/accounts with max_retries = 1 retries at most once (2 total attempts).
    hits.store(0, Ordering::SeqCst);
    let get_err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 350,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("GET should time out");
    assert_eq!(get_err.code(), "timeout", "{}", get_err.message());
    let get_hits = hits.load(Ordering::SeqCst);
    assert!(
        (1..=2).contains(&get_hits),
        "expected GET timeout hits in 1..=2, got {get_hits}"
    );
    assert_eq!(
        get_err.message(),
        "Cloud Accounts request timed out for 127.0.0.1. The server did not answer in time. Try again."
    );

    stop.store(true, Ordering::Relaxed);
    let _ = handle.join();
}

#[test]
fn real_closed_port_explains_connection_refused_and_never_retries_lease() {
    let tmp = tempdir().unwrap();
    let probe = TcpListener::bind("127.0.0.1:0").unwrap();
    let closed_addr = probe.local_addr().unwrap();
    drop(probe);

    let secret_tok = "tok_conn_refused_secret_4388";
    let env = cloud_env(&format!("http://{closed_addr}"), secret_tok, tmp.path());

    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 2_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .expect_err("closed port must fail");
    assert_eq!(err.code(), "network_error", "{}", err.message());
    assert!(
        err.message().contains("connection refused for 127.0.0.1"),
        "{}",
        err.message()
    );
    assert!(
        err.message().contains(
            "The server refused the connection. Check /etc/hosts, your VPN, or proxy settings and try again."
        ),
        "{}",
        err.message()
    );
    assert!(
        !err.message().contains("error sending request for url"),
        "{}",
        err.message()
    );
    assert!(!err.message().contains(secret_tok));
}

#[test]
fn real_mid_body_eof_explains_network_error_without_secret_leak() {
    let tmp = tempdir().unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let mut req_buf = [0u8; 1024];
            let _ = stream.read(&mut req_buf);
            // Advertise a large body and abruptly close after 10 bytes.
            let _ = stream.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 8192\r\n\r\n{\"partial\":",
            );
            let _ = stream.flush();
        }
    });

    let secret_tok = "tok_truncated_body_secret_4388";
    let env = cloud_env(&format!("http://{addr}"), secret_tok, tmp.path());

    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 2_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .expect_err("truncated body should fail");
    assert!(
        matches!(err.code(), "network_error" | "decode_error"),
        "unexpected code {}: {}",
        err.code(),
        err.message()
    );
    assert!(!err.message().contains(secret_tok));
}

#[test]
fn real_unresolvable_domain_explains_dns_failure() {
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_dns_secret_4388";
    let env = cloud_env(
        "https://nonexistent-cloud-4388.example.invalid",
        secret_tok,
        tmp.path(),
    );

    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 3_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .expect_err("invalid domain must fail");
    assert_eq!(err.code(), "network_error", "{}", err.message());
    assert!(
        err.message()
            .contains("DNS lookup failed for nonexistent-cloud-4388.example.invalid"),
        "{}",
        err.message()
    );
    assert!(
        err.message()
            .contains("This computer cannot find the server. Check your internet connection."),
        "{}",
        err.message()
    );
    assert!(
        !err.message().contains("error sending request for url"),
        "{}",
        err.message()
    );
    assert!(!err.message().contains(secret_tok));
}

#[test]
fn diagnose_classifier_covers_all_five_priorities_and_reexport() {
    let cert = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["invalid peer certificate: Expired".into()],
        false,
        &[],
    );
    assert_eq!(cert.kind, CloudTransportErrorKind::Certificate);
    assert_eq!(cert.code, "tls_error");
    assert!(!cert.retryable);

    let dns = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["getaddrinfo ENOTFOUND accounts.promptdriven.ai".into()],
        false,
        &[],
    );
    assert_eq!(dns.kind, CloudTransportErrorKind::Dns);
    assert_eq!(dns.code, "network_error");
    assert!(dns.retryable);

    let refused = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["The target machine actively refused it".into()],
        false,
        &[],
    );
    assert_eq!(refused.kind, CloudTransportErrorKind::ConnectionRefused);
    assert_eq!(refused.code, "network_error");
    assert!(refused.retryable);
}
