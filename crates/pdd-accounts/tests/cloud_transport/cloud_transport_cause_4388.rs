//! End-to-end transport error diagnosis, fail-closed TLS, retry boundaries, gzip transport vs
//! decode classification, and secret redaction tests (`prompts/cli/login-pool.prompt.md`).

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput};
use pdd_accounts::cloud::client::{
    cloud_accounts_request, diagnose_cloud_transport_error, resolve_cloud_accounts_endpoint,
    should_retry_cloud_failure, CloudRequestOptions, CloudTransportErrorKind,
};
use pdd_accounts::wrappers::agy::run_pdd_agy_cli;
use pdd_accounts::wrappers::claude::run_pdd_claude_cli;
use pdd_accounts::wrappers::codex::run_pdd_codex_cli_with_tty;
use pdd_accounts::wrappers::session::is_auto_fail_open_lease_error;
use pdd_infra::http::{diagnose_io_error, diagnose_reqwest_error, no_redirect_client_builder};
use rcgen::{BasicConstraints, CertificateParams, IsCa, Issuer, KeyPair};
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
    addr: SocketAddr,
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
        Self::start_with_cert_chain(vec![cert_der], key_der)
    }

    fn start_signed_by_test_ca(san: &str) -> (Self, Vec<u8>) {
        let ca_key = KeyPair::generate().expect("generate CA key");
        let mut ca_params = CertificateParams::default();
        ca_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        let ca_cert = ca_params.self_signed(&ca_key).expect("self-sign CA");
        let ca_pem = ca_cert.pem().into_bytes();
        let issuer = Issuer::new(ca_params, ca_key);

        let leaf_key = KeyPair::generate().expect("generate leaf key");
        let leaf_params = CertificateParams::new(vec![san.to_string()]).expect("leaf params");
        let leaf_cert = leaf_params
            .signed_by(&leaf_key, &issuer)
            .expect("sign leaf cert");

        let chain = vec![leaf_cert.der().clone(), ca_cert.der().clone()];
        let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der()));
        (Self::start_with_cert_chain(chain, key_der), ca_pem)
    }

    fn start_with_cert_chain(
        certs: Vec<CertificateDer<'static>>,
        key_der: PrivateKeyDer<'static>,
    ) -> Self {
        let provider = Arc::new(rustls::crypto::ring::default_provider());
        let tls_cfg = Arc::new(
            rustls::ServerConfig::builder_with_provider(provider)
                .with_safe_default_protocol_versions()
                .expect("protocol versions")
                .with_no_client_auth()
                .with_single_cert(certs, key_der)
                .expect("server config"),
        );

        let listener = TcpListener::bind("127.0.0.1:0").expect("bind tls listener");
        let addr = listener.local_addr().unwrap();

        let hits = Arc::new(AtomicUsize::new(0));
        let stop = Arc::new(AtomicBool::new(false));
        let hits_c = Arc::clone(&hits);
        let stop_c = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            while !stop_c.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        if stop_c.load(Ordering::Acquire) {
                            break;
                        }
                        hits_c.fetch_add(1, Ordering::SeqCst);
                        let _ = stream.set_read_timeout(Some(Duration::from_millis(2_000)));
                        let _ = stream.set_write_timeout(Some(Duration::from_millis(2_000)));
                        if let Ok(mut conn) = rustls::ServerConnection::new(Arc::clone(&tls_cfg)) {
                            let mut tls = rustls::Stream::new(&mut conn, &mut stream);
                            let mut buf = [0u8; 256];
                            let _ = tls.read(&mut buf);
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
        });

        Self {
            addr,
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
        self.stop.store(true, Ordering::Release);
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_millis(200));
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

        let hits = Arc::new(AtomicUsize::new(0));
        let stop = Arc::new(AtomicBool::new(false));
        let hits_c = Arc::clone(&hits);
        let stop_c = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            while !stop_c.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        if stop_c.load(Ordering::Acquire) {
                            break;
                        }
                        let attempt = hits_c.fetch_add(1, Ordering::SeqCst) + 1;
                        handler(attempt, stream, &stop_c);
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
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
        self.stop.store(true, Ordering::Release);
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_millis(200));
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn read_http_request_headers(stream: &mut TcpStream) -> String {
    let _ = stream.set_read_timeout(Some(Duration::from_millis(2_000)));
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
    crate::warm_shared_cloud_client();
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
            "providers": ["codex", "claude", "agy"],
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
fn real_tls_trusted_ca_with_wrong_san_isolates_hostname_mismatch_diagnosis() {
    // Sign the server cert with an isolated test CA trusted by the test client so issuer
    // validation succeeds and rustls specifically rejects the mismatched SAN hostname.
    let (server, ca_pem) = LocalTlsServer::start_signed_by_test_ca("other-company.example.invalid");
    let root_cert = reqwest::Certificate::from_pem(&ca_pem).expect("parse test CA");
    let client = no_redirect_client_builder()
        .no_proxy()
        .add_root_certificate(root_cert)
        .timeout(Duration::from_secs(3))
        .build()
        .expect("build test client");

    let req_url = format!("{}/v1/accounts?refresh=true", server.origin);
    let err = client
        .get(&req_url)
        .send()
        .expect_err("trusted CA with wrong SAN must still fail hostname verification");
    let diag = diagnose_reqwest_error(&req_url, &err, &[]);
    assert_eq!(diag.code, "tls_error", "{}", diag.message);
    assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
    assert!(!diag.retryable);
    assert!(
        diag.message
            .to_ascii_lowercase()
            .contains("not valid for name")
            || diag
                .message
                .to_ascii_lowercase()
                .contains("notvalidforname"),
        "expected hostname-specific mismatch detail, got: {}",
        diag.message
    );
    assert_eq!(server.hits(), 1);
}

#[test]
fn real_tls_untrusted_issuer_with_matching_san_fails_closed_in_one_call() {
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
fn real_tls_wrong_san_fails_closed_across_client_cli_codex_and_agy_wrappers_in_one_call() {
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

    // 2. `pdd accounts list` with seeded saved state fails closed in 1 call without fallback.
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

    // 3. Real `pdd-codex` wrapper entrypoint fails closed in 1 call even with auto fail-open on.
    let fake_bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&fake_bin_dir).unwrap();
    let sentinel = tmp.path().join("personal-codex-invoked");
    #[cfg(unix)]
    {
        let fake_codex = fake_bin_dir.join("codex");
        crate::test_executable::write_executable(
            &fake_codex,
            format!(
                "#!/bin/sh\necho invoked > \"{}\"\nexit 0\n",
                sentinel.display()
            ),
            0o755,
        );
        let fake_agy = fake_bin_dir.join("agy");
        crate::test_executable::write_executable(
            &fake_agy,
            format!(
                "#!/bin/sh\necho invoked > \"{}\"\nexit 0\n",
                sentinel.display()
            ),
            0o755,
        );
    }
    env.insert(
        "PATH".to_string(),
        fake_bin_dir.to_string_lossy().into_owned(),
    );
    env.insert("PDD_CODEX_AUTO_FAIL_OPEN".to_string(), "1".to_string());
    env.insert("PDD_AGY_AUTO_FAIL_OPEN".to_string(), "1".to_string());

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
        "codex wrapper must fail closed on tls_error; stdout={} stderr={}",
        String::from_utf8_lossy(&stdout),
        wrapper_err
    );
    assert_eq!(
        server.hits() - hits_before_wrapper,
        1,
        "codex wrapper lease call must fail closed in 1 call"
    );
    assert!(
        !sentinel.exists(),
        "codex wrapper fell back to personal login"
    );
    assert!(
        wrapper_err.contains("wrong TLS certificate"),
        "{wrapper_err}"
    );
    assert!(!wrapper_err.contains(secret_tok));

    // 4. Real `pdd-agy` wrapper entrypoint ALSO fails closed in exactly 1 call (list propagates tls_error).
    let hits_before_agy = server.hits();
    let mut agy_out = Vec::new();
    let mut agy_err_buf = Vec::new();
    let agy_code = run_pdd_agy_cli(
        &["chat".to_string()],
        tmp.path(),
        &env,
        &mut agy_out,
        &mut agy_err_buf,
    );
    let agy_err = String::from_utf8_lossy(&agy_err_buf);
    assert_eq!(
        agy_code,
        1,
        "agy wrapper must fail closed on tls_error; stdout={} stderr={}",
        String::from_utf8_lossy(&agy_out),
        agy_err
    );
    assert_eq!(
        server.hits() - hits_before_agy,
        1,
        "agy wrapper must fail closed in 1 HTTP call (must not swallow tls_error from list)"
    );
    assert!(
        !sentinel.exists(),
        "agy wrapper fell back to personal login"
    );
    assert!(agy_err.contains("wrong TLS certificate"), "{agy_err}");
    assert!(!agy_err.contains(secret_tok));
}

#[test]
fn real_tls_handshake_eof_stays_retryable_network_error_and_retries_get_once() {
    // Accepting a TCP connection for https:// and closing immediately produces a TLS handshake
    // EOF, which must stay a retryable network_error rather than a certificate tls_error.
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
        held_c.lock().unwrap().push(stream);
    });
    let tmp = tempdir().unwrap();
    let secret_tok = "tok_timeout_secret_4388";
    let env = cloud_env(
        &format!("http://{}", slow_server.addr),
        secret_tok,
        tmp.path(),
    );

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
fn manual_xgzip_transport_truncation_is_network_error_while_corrupt_xgzip_and_bad_json_are_decode_error(
) {
    let tmp = tempdir().unwrap();

    // 1. x-gzip response whose TCP connection terminates mid-body -> transport network_error + retry once.
    let xgzip_drop_server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        let header =
            b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Encoding: x-gzip\r\nContent-Length: 4096\r\nConnection: close\r\n\r\n";
        let _ = stream.write_all(header);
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
    assert_eq!(err_drop.code(), "network_error", "{}", err_drop.message());
    assert_eq!(xgzip_drop_server.hits(), 2);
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
    assert_eq!(xgzip_corrupt_server.hits(), 1);

    // 3. Non-blank malformed JSON on HTTP 200 -> decode_error in exact 1 hit (not `{}`).
    let bad_json_server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        let body = b"{malformed-json";
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            body.len()
        );
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.write_all(body);
        let _ = stream.flush();
    });
    let env_bad_json = cloud_env(
        &format!("http://{}", bad_json_server.addr),
        secret_tok,
        tmp.path(),
    );
    let err_json = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env_bad_json,
            timeout_ms: 4_000,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect_err("malformed non-blank 200 JSON must fail with decode_error");
    assert_eq!(err_json.code(), "decode_error", "{}", err_json.message());
    assert_eq!(bad_json_server.hits(), 1);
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
            timeout_ms: 5_000,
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
        "invalid_endpoint"
    );

    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "http://localhost.:8080".to_string(),
    );
    assert_eq!(
        resolve_cloud_accounts_endpoint(&env).unwrap_err().code(),
        "invalid_endpoint"
    );
}

#[test]
fn diagnose_classifier_covers_all_five_priorities_and_structured_localized_refusal() {
    let cert = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["invalid peer certificate: Expired".into()],
        false,
        &[],
    );
    assert_eq!(cert.kind, CloudTransportErrorKind::Certificate);
    assert_eq!(cert.code, "tls_error");
    assert!(!cert.retryable);

    let timeout = diagnose_cloud_transport_error(
        "https://accounts.promptdriven.ai/v1/accounts",
        &["operation timed out".into()],
        true,
        &[],
    );
    assert_eq!(timeout.kind, CloudTransportErrorKind::Timeout);
    assert_eq!(timeout.code, "timeout");
    assert!(timeout.retryable);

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

#[test]
fn get_with_tight_budget_does_not_split_prematurely_and_succeeds_past_split_point() {
    // `client.rs` splits 65% for attempt 1 only when `remaining_ms - split >= 1_000` (MIN_RETRY_REMAINING_MS).
    // At 2,400ms, a naive 65% split would cap attempt 1 at 1,560ms (< 1,650ms server delay and fail),
    // while keeping the full 2,400ms budget gives 750ms of headroom above 1,650ms under CI load.
    let server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        std::thread::sleep(Duration::from_millis(1_650));
        let body = r#"{"accounts":[]}"#;
        let resp = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        );
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.flush();
    });
    let tmp = tempdir().unwrap();
    let env = cloud_env(
        &format!("http://{}", server.addr),
        "tok_budget_tight_4388",
        tmp.path(),
    );
    let data = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 2_400,
            max_retries: Some(1),
            deadline_ms: None,
        },
    )
    .expect(
        "GET responding at 1650ms inside an unsplit 2400ms budget must not time out prematurely",
    );
    assert_eq!(data, json!({"accounts": []}));
    assert_eq!(server.hits(), 1);
}

#[test]
fn plain_invalid_utf8_response_reports_generic_decode_error_without_gzip_label() {
    let server = ManagedTcpServer::start(|_attempt, mut stream, _stop| {
        let _ = read_http_request_headers(&mut stream);
        let raw = [0xffu8, 0xfe, 0xfd, 0xfc];
        let header = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
            raw.len()
        );
        let _ = stream.write_all(header.as_bytes());
        let _ = stream.write_all(&raw);
        let _ = stream.flush();
    });
    let tmp = tempdir().unwrap();
    let env = cloud_env(
        &format!("http://{}", server.addr),
        "tok_bad_utf8_4388",
        tmp.path(),
    );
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
    .expect_err("invalid UTF-8 identity response must fail");
    assert_eq!(err.code(), "decode_error", "{}", err.message());
    assert!(
        !err.message().to_ascii_lowercase().contains("gzip"),
        "plain UTF-8 decode error must not claim gzip: {}",
        err.message()
    );
    assert_eq!(server.hits(), 1);
}

#[test]
fn double_trailing_dot_endpoint_is_rejected_identically_by_accounts_client() {
    let tmp = tempdir().unwrap();
    let env = cloud_env(
        "https://accounts.example.invalid..",
        "tok_double_dot_4388",
        tmp.path(),
    );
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
    .expect_err("double-dot host must be rejected by Accounts client");
    assert_eq!(err.code(), "invalid_endpoint", "{}", err.message());
}

#[cfg(unix)]
#[test]
fn real_claude_and_reusable_agy_shared_lease_fail_closed_in_one_call_on_tls_error() {
    use std::os::unix::fs::PermissionsExt;

    let server = LocalTlsServer::start("wrong.example.invalid");
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let sentinel = tmp.path().join("personal-login-launched");

    for bin_name in ["claude", "agy"] {
        let fake_bin = bin_dir.join(bin_name);
        crate::test_executable::write_executable(
            &fake_bin,
            format!(
                "#!/bin/sh\necho invoked > \"{}\"\nexit 0\n",
                sentinel.display()
            ),
            0o755,
        );
    }

    seed_saved_accounts_state(tmp.path());
    let secret_tok = "tok_claude_agy_reuse_tls_4388";
    let mut env = cloud_env(&server.origin, secret_tok, tmp.path());
    env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
    env.insert("PDD_CLAUDE_AUTO_FAIL_OPEN".to_string(), "1".to_string());
    env.insert("PDD_AGY_AUTO_FAIL_OPEN".to_string(), "1".to_string());

    // 1. Real Claude wrapper with auto-fail-open enabled must fail closed in 1 TLS hit.
    let hits_before_claude = server.hits();
    let mut claude_out = Vec::new();
    let mut claude_err_buf = Vec::new();
    let claude_code = run_pdd_claude_cli(
        &["-p".to_string(), "hello".to_string()],
        tmp.path(),
        &env,
        &mut claude_out,
        &mut claude_err_buf,
    );
    let claude_err = String::from_utf8_lossy(&claude_err_buf);
    assert_eq!(
        claude_code,
        1,
        "claude wrapper must fail closed on tls_error; stdout={} stderr={}",
        String::from_utf8_lossy(&claude_out),
        claude_err
    );
    assert_eq!(
        server.hits() - hits_before_claude,
        1,
        "claude wrapper must fail closed in 1 HTTP call"
    );
    assert!(
        !sentinel.exists(),
        "claude wrapper fell back to personal login"
    );
    assert!(claude_err.contains("wrong TLS certificate"), "{claude_err}");
    assert!(!claude_err.contains(secret_tok));

    // 2. Real Antigravity wrapper with an existing reusable shared lease (stale heartbeat so
    //    `validate_for_reuse` runs) must fail closed in 1 HTTP call AND preserve `shared.json`
    //    and `lease.json` (`invalidated: false`) intact.
    let state_dir = tmp.path().join("state");
    let agy_root = state_dir.join("agy-runtime");
    let group_id = "11111111-1111-4111-8111-111111111111";
    let lease_dir = agy_root.join(format!("lease-{group_id}"));
    let pids_dir = lease_dir.join("pids");
    fs::create_dir_all(&pids_dir).unwrap();
    fs::set_permissions(&agy_root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&lease_dir, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&pids_dir, fs::Permissions::from_mode(0o700)).unwrap();

    let shared_path = agy_root.join("shared.json");
    let lease_path = lease_dir.join("lease.json");
    let pid_file = pids_dir.join(format!("{}", std::process::id()));
    fs::write(&pid_file, "live").unwrap();
    fs::write(
        &shared_path,
        serde_json::to_vec(&json!({ "group": group_id })).unwrap(),
    )
    .unwrap();
    fs::write(
        &lease_path,
        serde_json::to_vec(&json!({
            "lease_id": "lease-existing-4388",
            "route": "https://127.0.0.1:443/v1/agy-gateway/lease-existing-4388",
            "grant": "pddg_existing_grant_4388",
            "email": "alice@example.invalid",
            "account_id": "agy-seat-1",
            "label": "seat-1",
            "invalidated": false,
            "expires_at": "2099-01-01T00:00:00Z",
            "last_heartbeat_at": "2020-01-01T00:00:00Z"
        }))
        .unwrap(),
    )
    .unwrap();
    fs::set_permissions(&shared_path, fs::Permissions::from_mode(0o600)).unwrap();
    fs::set_permissions(&lease_path, fs::Permissions::from_mode(0o600)).unwrap();

    // First verify against a loopback HTTP path recorder that this exact seeded shared-lease
    // fixture deterministically enters `validate_for_reuse` and sends the lease heartbeat route
    // as its first HTTP request (rather than skipping straight to a fresh `/v1/accounts` list).
    let seen_paths: Arc<std::sync::Mutex<Vec<String>>> =
        Arc::new(std::sync::Mutex::new(Vec::new()));
    let seen_paths_c = Arc::clone(&seen_paths);
    let route_probe = ManagedTcpServer::start(move |_attempt, mut stream, _stop| {
        let headers = read_http_request_headers(&mut stream);
        if let Some(req_line) = headers.lines().next() {
            seen_paths_c.lock().unwrap().push(req_line.to_string());
        }
        let body = r#"{"error":"temporary"}"#;
        let resp = format!(
            "HTTP/1.1 500 Internal Server Error\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        );
        let _ = stream.write_all(resp.as_bytes());
        let _ = stream.flush();
    });
    let shared_bytes_before = fs::read(&shared_path).unwrap();
    let lease_bytes_before = fs::read(&lease_path).unwrap();
    {
        let mut probe_env = env.clone();
        probe_env.insert(
            "PDD_ACCOUNTS_URL".to_string(),
            format!("http://{}", route_probe.addr),
        );
        let mut o = Vec::new();
        let mut e = Vec::new();
        let _ = run_pdd_agy_cli(
            &["chat".to_string()],
            tmp.path(),
            &probe_env,
            &mut o,
            &mut e,
        );
        let paths = seen_paths.lock().unwrap();
        assert!(
            paths
                .first()
                .is_some_and(|line| line
                    .starts_with("POST /v1/accounts/leases/lease-existing-4388/heartbeat ")),
            "seeded reusable fixture must enter validate_for_reuse heartbeat first; saw={paths:?}"
        );
    }
    // HTTP 500 with auto-fail-open enabled legitimately fails open (creating sentinel), proving
    // our sentinel check works; clear it and restore exact fixture bytes before the TLS check.
    assert!(
        sentinel.exists(),
        "expected HTTP 500 auto-fail-open probe to launch fake agy sentinel"
    );
    fs::remove_file(&sentinel).unwrap();
    fs::write(&shared_path, &shared_bytes_before).unwrap();
    fs::write(&lease_path, &lease_bytes_before).unwrap();

    let hits_before_agy = server.hits();
    let mut agy_out = Vec::new();
    let mut agy_err_buf = Vec::new();
    let agy_code = run_pdd_agy_cli(
        &["chat".to_string()],
        tmp.path(),
        &env,
        &mut agy_out,
        &mut agy_err_buf,
    );
    let agy_err = String::from_utf8_lossy(&agy_err_buf);
    assert_eq!(
        agy_code,
        1,
        "reusable-lease agy wrapper must fail closed on tls_error; stdout={} stderr={}",
        String::from_utf8_lossy(&agy_out),
        agy_err
    );
    assert_eq!(
        server.hits() - hits_before_agy,
        1,
        "reusable-lease agy wrapper must stop on heartbeat tls_error in 1 HTTP call (must not tear down lease and retry)"
    );
    assert!(
        !sentinel.exists(),
        "reusable-lease agy wrapper fell back to personal login"
    );
    assert!(agy_err.contains("wrong TLS certificate"), "{agy_err}");
    assert!(!agy_err.contains(secret_tok));
    assert!(
        shared_path.is_file(),
        "shared.json must stay intact on tls_error"
    );
    let lease_after: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&lease_path).unwrap()).unwrap();
    assert_eq!(
        lease_after["invalidated"],
        json!(false),
        "lease.json must not be marked invalidated on tls_error: {lease_after}"
    );
    assert_eq!(
        fs::read(&shared_path).unwrap(),
        shared_bytes_before,
        "shared.json must remain byte-for-byte unchanged on tls_error"
    );
    assert_eq!(
        fs::read(&lease_path).unwrap(),
        lease_bytes_before,
        "lease.json must remain byte-for-byte unchanged on tls_error"
    );
}

#[test]
fn explicit_max_retries_above_one_is_capped_at_one_retry() {
    let server = ManagedTcpServer::start(|_attempt, stream, _stop| {
        drop(stream);
    });
    let tmp = tempdir().unwrap();
    let env = cloud_env(
        &format!("http://{}", server.addr),
        "tok_cap_retries_4388",
        tmp.path(),
    );
    let err = cloud_accounts_request(
        "GET",
        "/v1/accounts",
        &CloudRequestOptions {
            body: None,
            cwd: tmp.path(),
            env: &env,
            timeout_ms: 4_000,
            max_retries: Some(3),
            deadline_ms: None,
        },
    )
    .expect_err("dropping server should fail after capped retries");
    assert_eq!(err.code(), "network_error");
    assert_eq!(
        server.hits(),
        2,
        "explicit max_retries > 1 must be capped at 1 retry (2 total attempts)"
    );
}
