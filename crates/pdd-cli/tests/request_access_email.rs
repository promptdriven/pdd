//! Built-binary E2E CLI tests for `pdd request-access [--email EMAIL] [--json]`.

use serde_json::{json, Value};
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener};
use std::process::{Command, Output, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

fn run_pdd(args: &[&str], extra_env: &[(&str, &str)]) -> Output {
    let tmp = tempfile::tempdir().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.args(args)
        .current_dir(tmp.path())
        .env_clear()
        .env("HOME", tmp.path())
        .env("PATH", "/usr/bin:/bin")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.output().unwrap()
}

type RecordedRequests = Arc<Mutex<Vec<(String, String)>>>;

fn spawn_mock_accounts(
    responses: Vec<(&'static str, &'static str)>,
) -> (SocketAddr, RecordedRequests, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    listener.set_nonblocking(true).unwrap();
    let recorded = Arc::new(Mutex::new(Vec::<(String, String)>::new()));
    let recorded_srv = Arc::clone(&recorded);
    let handle = thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(10);
        for (status_line, body) in responses {
            let mut stream = loop {
                match listener.accept() {
                    Ok((stream, _)) => break stream,
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        if Instant::now() >= deadline {
                            return;
                        }
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => return,
                }
            };
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let mut raw = Vec::new();
            let mut buf = [0u8; 4096];
            let mut header_end = None;
            let mut content_len = 0usize;
            loop {
                let n = stream.read(&mut buf).unwrap_or(0);
                if n == 0 {
                    break;
                }
                raw.extend_from_slice(&buf[..n]);
                if header_end.is_none() {
                    if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                        header_end = Some(pos + 4);
                        let headers = String::from_utf8_lossy(&raw[..pos]);
                        for line in headers.lines() {
                            if let Some((k, v)) = line.split_once(':') {
                                if k.eq_ignore_ascii_case("content-length") {
                                    content_len = v.trim().parse().unwrap_or(0);
                                }
                            }
                        }
                    }
                }
                if let Some(start) = header_end {
                    if raw.len() >= start + content_len {
                        break;
                    }
                }
            }
            let start = header_end.unwrap_or(raw.len());
            let head = String::from_utf8_lossy(&raw[..start]);
            let method = head.split_whitespace().next().unwrap_or("").to_owned();
            let req_body = String::from_utf8_lossy(&raw[start..]).into_owned();
            recorded_srv.lock().unwrap().push((method, req_body));
            let resp = format!(
                "HTTP/1.1 {status_line}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            );
            let _ = stream.write_all(resp.as_bytes());
        }
    });
    (addr, recorded, handle)
}

#[test]
fn binary_request_access_email_submit_and_validation_e2e() {
    // 1. --help documents --email and --json within 79 columns.
    let help = run_pdd(&["request-access", "--help"], &[]);
    assert_eq!(help.status.code(), Some(0));
    let help_out = String::from_utf8_lossy(&help.stdout);
    assert!(help_out.contains("--email EMAIL"), "{help_out}");
    assert!(help_out.contains("--json"), "{help_out}");
    for line in help_out.lines() {
        assert!(
            line.chars().count() <= 79,
            "help line exceeds 79 chars: {line:?}"
        );
    }

    // 2. Noreply & malformed --email reject with exit 2 and empty stdout before any HTTP call.
    for (bad_email, needle) in [
        ("12345+dev@users.noreply.github.com", "noreply"),
        ("dev@noreply.github.com", "noreply"),
        ("not-an-email", "valid email"),
    ] {
        let out = run_pdd(
            &[
                "request-access",
                "--accept-terms",
                "--use-case",
                "personal",
                "--email",
                bad_email,
            ],
            &[],
        );
        assert_eq!(out.status.code(), Some(2), "{bad_email}");
        assert!(out.stdout.is_empty(), "{bad_email}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(needle), "{bad_email}: {err}");
    }

    // 3. --status --email fails with exit 2 before any HTTP call.
    let conflict = run_pdd(
        &["request-access", "--status", "--email", "alice@example.org"],
        &[],
    );
    assert_eq!(conflict.status.code(), Some(2));
    assert!(conflict.stdout.is_empty());
    assert!(String::from_utf8_lossy(&conflict.stderr).contains("--status"));

    // 4. Valid --email submits normalized lowercase contact_email and outputs JSON cleanly with --json.
    let (addr, recorded, handle) = spawn_mock_accounts(vec![
        (
            "200 OK",
            r#"{"status":"not_requested","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
        ),
        (
            "201 Created",
            r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
        ),
    ]);
    let base_url = format!("http://{addr}");
    let ok = run_pdd(
        &[
            "request-access",
            "--accept-terms",
            "--use-case",
            "personal",
            "--email",
            "Alice@Example.ORG",
            "--json",
        ],
        &[
            ("PDD_ACCOUNTS_URL", &base_url),
            ("GH_TOKEN", "gho_e2e_token"),
        ],
    );
    assert_eq!(
        ok.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&ok.stderr)
    );
    handle.join().unwrap();
    assert!(ok.stderr.is_empty());
    let snap: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(snap["status"], "pending");
    assert_eq!(snap["has_contact_email"], true);
    let reqs = recorded.lock().unwrap();
    assert_eq!(reqs.len(), 2);
    let sent: Value = serde_json::from_str(&reqs[1].1).unwrap();
    assert_eq!(sent["contact_email"], "alice@example.org");
    assert_eq!(sent["accept_terms"], true);
    assert_eq!(sent["use_case"], "personal");
}

#[test]
fn binary_request_access_pending_backfill_and_noninteractive_no_hang() {
    // 1. Existing pending request without contact_email backfills cleanly via --email.
    let (addr, recorded, handle) = spawn_mock_accounts(vec![
        (
            "200 OK",
            r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
        ),
        (
            "200 OK",
            r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":true}"#,
        ),
    ]);
    let base_url = format!("http://{addr}");
    let out = run_pdd(
        &["request-access", "--email", "alice@example.org"],
        &[
            ("PDD_ACCOUNTS_URL", &base_url),
            ("GH_TOKEN", "gho_e2e_backfill"),
        ],
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    handle.join().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Contact email saved"), "{stdout}");
    let reqs = recorded.lock().unwrap();
    assert_eq!(reqs.len(), 2);
    assert_eq!(
        serde_json::from_str::<Value>(&reqs[1].1).unwrap(),
        json!({ "contact_email": "alice@example.org" })
    );

    // 2. Non-interactive --status on pending missing email never hangs and prints tip.
    let (addr2, recorded2, handle2) = spawn_mock_accounts(vec![(
        "200 OK",
        r#"{"status":"pending","current_terms_version":"2026-01","github_login":"alice","has_contact_email":false}"#,
    )]);
    let base_url2 = format!("http://{addr2}");
    let out2 = run_pdd(
        &["request-access", "--status"],
        &[
            ("PDD_ACCOUNTS_URL", &base_url2),
            ("GH_TOKEN", "gho_e2e_status"),
        ],
    );
    handle2.join().unwrap();
    assert_eq!(out2.status.code(), Some(0));
    let stdout2 = String::from_utf8_lossy(&out2.stdout);
    assert!(stdout2.contains("pdd request-access --email"), "{stdout2}");
    assert_eq!(recorded2.lock().unwrap().len(), 1);
}
