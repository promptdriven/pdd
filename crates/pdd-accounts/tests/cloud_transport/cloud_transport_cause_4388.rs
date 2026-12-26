//! End-to-end transport error diagnosis, fail-closed TLS, retry boundaries, gzip transport vs
//! decode classification, and secret redaction tests for PR #4399 / issue #4388
//! (`prompts/cli/login-pool.prompt.md`).

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput};
use pdd_accounts::cloud::client::{
    cloud_accounts_request, diagnose_cloud_transport_error, resolve_cloud_accounts_endpoint,
    should_retry_cloud_failure, CloudRequestOptions, CloudTransportErrorKind,
};
use pdd_accounts::wrappers::codex::run_pdd_codex_cli_with_tty;
use pdd_accounts::wrappers::session::is_auto_fail_open_lease_error;
use pdd_infra::http::diagnose_io_error;
use rcgen::{CertificateParams, KeyPair};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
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
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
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

struct ManagedTcpServer {
    addr: SocketAddr,
    hits: Arc<AtomicUsize>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl ManagedTcpServer {
    fn start<F>(handler: F) -> Self
    where
        F: Fn(usize, TcpStream, &AtomicBool) + Send + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind tcp listener");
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
                        let attempt = hits_c.fetch_add(1, Ordering::SeqCst) + 1;
                        let _ = stream.set_nonblocking(false);
                        handler(attempt, stream, &stop_c);
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            addr,
            hits,
            stop,
            handle: Some(handle),
        }
    }

    fn hits(&self) -> usize {
        self.hits.load(Ordering::SeqCst)
    }
}

impl Drop for ManagedTcpServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn read_http_request_headers(stream: &mut TcpStream) -> String {
    let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
    let mut data = Vec::new();
    let mut buf = [0u8; 512];
    while !data.windows(4).any(|w| w == b"\r\n\r\n") && data.len() < 16_384 {
        match stream.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => data.extend_from_slice(&buf[..n]),
            Err(_) => break,
        }
    }
    String::from_utf8_lossy(&data).into_owned()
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
    env
}

fn seed_saved_accounts_state(home: &std::path::Path) {
    let state_dir = home.join("state");
    fs::create_dir_all(&state_dir).unwrap();
    fs::write(
        state_dir.join("accounts-state.json"),
        json!({
            "version": 1,
            "enrolled": true,
            "providers": ["codex"],
            "active": {
                "codex": {
                    "account_id": "acc-codex-1",
                    "label": "cx-saved"
                }
            }
        })
        .to_string(),
    )
    .unwrap();
}

#[test]
fn real_tls_untrusted_issuer_with_matching_san_fails_closed_in_one_call() {
    // Certificate SAN matches 127.0.0.1, isolating untrusted-issuer validation from hostname mismatch.
    let server = LocalTlsServer::start("127.0.0.1");
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_self_signed_issuer_secret_4388";
    let env = cloud_env(&server.origin, secret_tok, tmp.path());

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
    .expect_err("self-signed certificate must fail closed");

    assert_eq!(err.code(), "tls_error", "unexpected err: {}", err.message());
    assert_eq!(
        server.hits(),
        1,
        "tls_error must never retry even on GET with max_retries=1"
    );
    assert!(
        err.message()
            .contains("wrong TLS certificate for 127.0.0.1"),
        "{}",
        err.message()
    );
    assert!(
        err.message()
            .contains("This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."),
        "{}",
        err.message()
    );
    assert!(!err.message().contains("error sending request for url"));
    assert!(!err.message().contains(secret_tok));
    assert!(!is_auto_fail_open_lease_error(&err));
}

#[test]
fn real_tls_wrong_san_fails_closed_across_client_cli_and_wrapper_without_fallback() {
    let server = LocalTlsServer::start("other-company.example.invalid");
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_wrong_san_secret_4388";
    let mut env = cloud_env(&server.origin, secret_tok, tmp.path());
    seed_saved_accounts_state(tmp.path());

    // 1. Direct GET /v1/accounts fails closed in 1 call (zero retries).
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
    .expect_err("wrong-SAN certificate must fail closed");
    assert_eq!(err.code(), "tls_error", "{}", err.message());
    assert_eq!(server.hits(), 1);
    assert!(!err.message().contains(secret_tok));
    assert!(!should_retry_cloud_failure(
        "GET",
        "/v1/accounts",
        None,
        None,
        Some("tls_error")
    ));

    // 2. `pdd accounts list` with seeded saved state must NOT fall back to saved list (exact +1 hit).
    let hits_before_list = server.hits();
    let cli_res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.list",
        operands: &[],
        options: &BTreeMap::new(),
        cwd: tmp.path(),
        env: &env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text: None,
    });
    assert_eq!(cli_res.exit_code(), 1);
    assert_eq!(
        server.hits() - hits_before_list,
        1,
        "pdd accounts list must fail closed in 1 call without attempting saved-list fallback"
    );
    assert!(
        cli_res.message().contains("wrong TLS certificate"),
        "cli output: {}",
        cli_res.message()
    );
    assert!(
        cli_res.message().contains("Check /etc/hosts"),
        "cli output: {}",
        cli_res.message()
    );
    assert!(!cli_res.message().contains(secret_tok));

    // 3. Real `pdd-codex` wrapper entrypoint fails closed and NEVER spawns personal `codex`.
    let fake_bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&fake_bin_dir).unwrap();
    let sentinel = tmp.path().join("personal-codex-invoked");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let fake_codex = fake_bin_dir.join("codex");
        fs::write(
            &fake_codex,
            format!(
                "#!/bin/sh\necho invoked > \"{}\"\nexit 0\n",
                sentinel.display()
            ),
        )
        .unwrap();
        fs::set_permissions(&fake_codex, fs::Permissions::from_mode(0o755)).unwrap();
    }
    env.insert(
        "PATH".to_string(),
        fake_bin_dir.to_string_lossy().into_owned(),
    );
    // Even with auto fail-open explicitly enabled, tls_error MUST fail closed and never launch
    // personal codex.
    env.insert("PDD_CODEX_AUTO_FAIL_OPEN".to_string(), "1".to_string());

    let hits_before_wrapper = server.hits();
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let wrapper_code = run_pdd_codex_cli_with_tty(
        &["hello".to_string()],
        tmp.path(),
        &env,
        &mut stdout,
        &mut stderr,
        false,
    );
    let wrapper_err = String::from_utf8_lossy(&stderr);
    assert_eq!(
        wrapper_code,
        1,
        "wrapper must fail closed on tls_error; stdout={} stderr={}",
        String::from_utf8_lossy(&stdout),
        wrapper_err
    );
    assert_eq!(
        server.hits() - hits_before_wrapper,
        1,
        "wrapper lease call must fail closed in 1 call with zero retries"
    );
    assert!(
        !sentinel.exists(),
        "wrapper must NEVER fall back to personal codex login on tls_error"
    );
    assert!(
        wrapper_err.contains("wrong TLS certificate"),
        "wrapper stderr: {wrapper_err}"
    );
    assert!(
        wrapper_err.contains("Check /etc/hosts"),
        "wrapper stderr: {wrapper_err}"
    );
    assert!(!wrapper_err.contains(secret_tok));
}

#[test]
fn real_tls_handshake_eof_stays_retryable_network_error_and_retries_get_once() {
    // Claude P1-1 regression: accepting a TCP connection for https:// and closing immediately
    // produces a TLS handshake EOF ("tls handshake eof" / UnexpectedEof), NOT a certificate error.
    let server = ManagedTcpServer::start(|_attempt, stream, _stop| {
        drop(stream);
    });
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_tls_eof_secret_4388";
    let env = cloud_env(&format!("https://{}", server.addr), secret_tok, tmp.path());

    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 4_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("TLS handshake EOF should fail after 1 retry");

    assert_eq!(
        err.code(),
        "network_error",
        "TLS handshake EOF must NOT be misclassified as tls_error: {}",
        err.message()
    );
    assert_eq!(
        server.hits(),
        2,
        "retryable GET network_error must execute exactly 2 attempts"
    );
    assert!(!err.message().contains("wrong TLS certificate"));
    assert!(!err.message().contains(secret_tok));
}

#[test]
fn real_get_retries_once_on_transport_drop_while_post_lease_never_retries() {
    // 1. GET drops attempt 1, succeeds on attempt 2 -> exact 2 hits.
    let recover_server = ManagedTcpServer::start(|attempt, mut stream, _stop| {
        if attempt == 1 {
            drop(stream);
            return;
        }
        let _ = read_http_request_headers(&mut stream);
        let body = r#"{"accounts":[]}"#;
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        );
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.flush();
    });
    let tmp = tempdir().unwrap();
    let env_get = cloud_env(
        &format!("http://{}", recover_server.addr),
        "tok_retry_get_4388",
        tmp.path(),
    );
    let data = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env_get,
            timeout_ms: 4_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect("GET should recover on retry");
    assert_eq!(data, json!({"accounts": []}));
    assert_eq!(recover_server.hits(), 2);

    // 2. POST /v1/accounts/lease with generous 4s budget (>1s retry floor) still makes exact 1 hit
    //    on transport failure.
    let drop_server = ManagedTcpServer::start(|_attempt, stream, _stop| {
        drop(stream);
    });
    let env_post = cloud_env(
        &format!("http://{}", drop_server.addr),
        "tok_post_drop_4388",
        tmp.path(),
    );
    let post_body = json!({"provider": "codex"});
    let err = cloud_accounts_request(
        "POST",
        "/v1/accounts/lease",
        &CloudRequestOptions {
            body: Some(&post_body),
            cwd: tmp.path(),
            env: &env_post,
            timeout_ms: 4_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("POST lease drop must fail");
    assert_eq!(err.code(), "network_error", "{}", err.message());
    assert_eq!(
        drop_server.hits(),
        1,
        "POST /v1/accounts/lease must NEVER retry on transport failure"
    );
}

#[test]
fn real_timeout_explains_cause_retries_get_once_and_never_retries_post_lease() {
    let held_streams: Arc<std::sync::Mutex<Vec<TcpStream>>> =
        Arc::new(std::sync::Mutex::new(Vec::new()));
    let held_c = Arc::clone(&held_streams);
    let slow_server = ManagedTcpServer::start(move |_attempt, stream, _stop| {
        // Hold the socket open without blocking the accept loop so every attempt is counted.
        held_c.lock().unwrap().push(stream);
    });
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_timeout_secret_4388";
    let env = cloud_env(
        &format!("http://{}", slow_server.addr),
        secret_tok,
        tmp.path(),
    );

    // 1. POST /v1/accounts/lease with >1s budget still makes exact 1 attempt on timeout.
    let body = json!({"provider": "codex"});
    let err = cloud_accounts_request(
        "POST",
        "/v1/accounts/lease",
        &CloudRequestOptions {
            body: Some(&body),
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 1_500,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("slow lease server must time out");

    assert_eq!(err.code(), "timeout", "{}", err.message());
    assert_eq!(
        slow_server.hits(),
        1,
        "POST /v1/accounts/lease must never retry on timeout"
    );
    assert!(
        err.message()
            .contains("Cloud Accounts request timed out for 127.0.0.1"),
        "{}",
        err.message()
    );
    assert!(
        err.message()
            .contains("The server did not answer in time. Try again."),
        "{}",
        err.message()
    );
    assert!(!err.message().contains(secret_tok));

    // 2. GET /v1/accounts with 4,500ms budget (attempt 1 = ~2925ms, remaining >= 1000ms after
    //    250-500ms backoff) retries once -> exact +2 hits.
    let hits_before = slow_server.hits();
    let get_err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 4_500,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("slow GET server must time out after 1 retry");
    assert_eq!(get_err.code(), "timeout", "{}", get_err.message());
    assert_eq!(
        slow_server.hits() - hits_before,
        2,
        "GET with sufficient remaining budget must retry timeout exactly once"
    );
    assert!(!get_err.message().contains(secret_tok));
}

#[test]
fn manual_xgzip_transport_truncation_is_network_error_while_corrupt_xgzip_is_decode_error() {
    let tmp = tempdir().unwrap();

    // 1. x-gzip response whose TCP connection terminates mid-body (Content-Length: 4096, only 10
    //    bytes sent) -> transport I/O failure (`network_error`) and retries GET once (exact 2 hits).
    let xgzip_drop_server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        let header =
            b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Encoding: x-gzip\r\nContent-Length: 4096\r\nConnection: close\r\n\r\n";
        let _ = stream.write_all(header);
        // Valid 10-byte gzip header followed by abrupt EOF before Content-Length is satisfied.
        let _ = stream.write_all(&[0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff]);
        let _ = stream.flush();
    });
    let secret_tok = "tok_xgzip_drop_4388";
    let env_drop = cloud_env(
        &format!("http://{}", xgzip_drop_server.addr),
        secret_tok,
        tmp.path(),
    );
    let err_drop = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env_drop,
            timeout_ms: 4_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("truncated x-gzip transport must fail");
    assert_eq!(
        err_drop.code(),
        "network_error",
        "transport drop on x-gzip must NOT become decode_error: {}",
        err_drop.message()
    );
    assert_eq!(
        xgzip_drop_server.hits(),
        2,
        "GET transport failure on x-gzip must retry once"
    );
    assert!(!err_drop.message().contains(secret_tok));

    // 2. Complete HTTP x-gzip response containing corrupt gzip bytes -> decode_error in exact 1 hit.
    let xgzip_corrupt_server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        let body = b"not-a-valid-gzip";
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Encoding: x-gzip\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            body.len()
        );
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.write_all(body);
        let _ = stream.flush();
    });
    let env_corrupt = cloud_env(
        &format!("http://{}", xgzip_corrupt_server.addr),
        secret_tok,
        tmp.path(),
    );
    let err_corrupt = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env_corrupt,
            timeout_ms: 4_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("corrupt x-gzip must fail");
    assert_eq!(
        err_corrupt.code(),
        "decode_error",
        "{}",
        err_corrupt.message()
    );
    assert_eq!(
        xgzip_corrupt_server.hits(),
        1,
        "decode_error must never retry"
    );
}

#[test]
fn real_mid_body_eof_explains_network_error_without_secret_leak() {
    let server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        let _ = stream.write_all(
            b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 8192\r\nConnection: close\r\n\r\n{\"partial\":",
        );
        let _ = stream.flush();
    });
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_truncated_body_secret_4388";
    let env = cloud_env(&format!("http://{}", server.addr), secret_tok, tmp.path());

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
    assert_eq!(err.code(), "network_error", "{}", err.message());
    assert!(!err.message().contains(secret_tok));
}

#[test]
fn endpoint_resolution_handles_blank_fallback_query_rejection_and_exact_loopback() {
    let mut env = BTreeMap::new();
    env.insert("PDD_ACCOUNTS_URL".to_string(), "   ".to_string());
    env.insert(
        "PDD_CLOUD_URL".to_string(),
        "https://fallback.example.invalid/".to_string(),
    );
    assert_eq!(
        resolve_cloud_accounts_endpoint(&env).unwrap(),
        "https://fallback.example.invalid"
    );

    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "https://accounts.promptdriven.ai/?token=secret".to_string(),
    );
    assert_eq!(
        resolve_cloud_accounts_endpoint(&env).unwrap_err().code(),
        "invalid_url"
    );

    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "http://localhost.:8080".to_string(),
    );
    assert_eq!(
        resolve_cloud_accounts_endpoint(&env).unwrap_err().code(),
        "insecure_url"
    );
}

#[test]
fn diagnose_classifier_covers_all_five_priorities_and_structured_localized_refusal() {
    // 1. Certificate
    let cert = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["invalid peer certificate: Expired".into()],
        false,
        &[],
    );
    assert_eq!(cert.kind, CloudTransportErrorKind::Certificate);
    assert_eq!(cert.code, "tls_error");
    assert!(!cert.retryable);

    // 2. Timeout
    let timeout = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["operation timed out".into()],
        true,
        &[],
    );
    assert_eq!(timeout.kind, CloudTransportErrorKind::Timeout);
    assert_eq!(timeout.code, "timeout");
    assert!(timeout.retryable);

    // 3. DNS
    let dns = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["getaddrinfo ENOTFOUND accounts.promptdriven.ai".into()],
        false,
        &[],
    );
    assert_eq!(dns.kind, CloudTransportErrorKind::Dns);
    assert_eq!(dns.code, "network_error");
    assert!(dns.retryable);

    // 4. Connection refused (both text and localized structured ErrorKind::ConnectionRefused)
    let refused = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["The target machine actively refused it".into()],
        false,
        &[],
    );
    assert_eq!(refused.kind, CloudTransportErrorKind::ConnectionRefused);
    assert_eq!(refused.code, "network_error");
    assert!(refused.retryable);

    let localized_refused = io::Error::new(
        io::ErrorKind::ConnectionRefused,
        "Verbindung abgelehnt (os error 111)",
    );
    let localized_diag = diagnose_io_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &localized_refused,
        &[],
    );
    assert_eq!(
        localized_diag.kind,
        CloudTransportErrorKind::ConnectionRefused
    );
    assert_eq!(localized_diag.code, "network_error");
    assert!(localized_diag.retryable);

    // 5. Generic network
    let net = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["connection reset by peer".into()],
        false,
        &[],
    );
    assert_eq!(net.kind, CloudTransportErrorKind::Network);
    assert_eq!(net.code, "network_error");
    assert!(net.retryable);
}
