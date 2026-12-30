//! End-to-end tests for `pdd doctor` hosts-file override detection, strict-TLS Cloud Accounts
//! reachability probe, timeout cap, secret redaction, JSON schema, and plain-English formatting
//! (`prompts/cli/doctor.prompt.md`).

use pdd_infra::http::{
    diagnose_cloud_transport_error_with_signals, probe_cloud_accounts_url, CloudProbeOutcome,
    CloudTransportErrorKind,
};
use pdd_setup::doctor::{
    check_cloud_access_health_with_hooks, collect_doctor_report, format_doctor_report,
    resolve_hosts_file_path_for_platform, DoctorHostsOverrideEntry, DoctorOptions,
};
use rcgen::{CertificateParams, KeyPair};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[path = "../../test-support/executable.rs"]
mod test_executable;

fn make_enrolled_home(home: &Path) {
    fs::create_dir_all(home.join(".local/state/pdd")).unwrap();
    fs::write(
        home.join(".local/state/pdd/accounts-state.json"),
        r#"{"version":1,"enrolled":true,"providers":["codex"],"active":{"codex":{"account_id":"acc-codex-1"}}}"#,
    )
    .unwrap();
}

/// Captures recursive `(rel_path, kind, len, sha256_hex)` across an entire fixture directory so
/// same-size content overwrites or extra files in `$HOME` / hosts dir are caught reliably.
fn recursive_dir_snapshot(root: &Path) -> Vec<String> {
    fn walk(base: &Path, cur: &Path, out: &mut Vec<String>) {
        let mut entries: Vec<_> = fs::read_dir(cur).unwrap().map(|e| e.unwrap()).collect();
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let rel = path
                .strip_prefix(base)
                .unwrap()
                .to_string_lossy()
                .into_owned();
            let meta = fs::symlink_metadata(&path).unwrap();
            if meta.is_dir() {
                out.push(format!("dir:{rel}"));
                walk(base, &path, out);
            } else if meta.is_file() {
                let bytes = fs::read(&path).unwrap();
                let hash = hex::encode(Sha256::digest(&bytes));
                out.push(format!("file:{rel}:len={}:sha256={hash}", bytes.len()));
            } else {
                out.push(format!("other:{rel}"));
            }
        }
    }
    let mut out = Vec::new();
    walk(root, root, &mut out);
    out.sort();
    out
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
        F: Fn(TcpStream, &AtomicBool) + Send + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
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
                        hits_c.fetch_add(1, Ordering::SeqCst);
                        handler(stream, &stop_c);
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

struct ManagedTlsServer {
    addr: SocketAddr,
    origin: String,
    hits: Arc<AtomicUsize>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl ManagedTlsServer {
    fn start(san: &str) -> Self {
        let key_pair = KeyPair::generate().expect("generate key");
        let params = CertificateParams::new(vec![san.to_string()]).expect("cert params");
        let cert = params.self_signed(&key_pair).expect("self-sign cert");
        let cert_der: CertificateDer<'static> = cert.der().clone();
        let key_der = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key_pair.serialize_der()));
        let provider = Arc::new(rustls::crypto::ring::default_provider());
        let tls_cfg = Arc::new(
            rustls::ServerConfig::builder_with_provider(provider)
                .with_safe_default_protocol_versions()
                .expect("versions")
                .with_no_client_auth()
                .with_single_cert(vec![cert_der], key_der)
                .expect("tls cfg"),
        );
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind tls");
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

impl Drop for ManagedTlsServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Release);
        let _ = TcpStream::connect_timeout(&self.addr, Duration::from_millis(200));
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn read_full_http_headers(stream: &mut TcpStream) -> String {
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

#[test]
fn doctor_collect_report_end_to_end_reports_unix_hosts_override_and_tls_cert_problem_readonly() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    make_enrolled_home(&home);

    let hosts_dir = tmp.path().join("etc");
    fs::create_dir_all(&hosts_dir).unwrap();
    let hosts_file = hosts_dir.join("hosts");
    fs::write(
        &hosts_file,
        "127.0.0.1 localhost\n\
         # 198.51.100.1 accounts.promptdriven.ai\n\
         203.0.113.42 accounts.promptdriven.ai # old test server\n\
         203.0.113.9 my-accounts.promptdriven.ai\n\
         not-an-ip accounts.promptdriven.ai\n",
    )
    .unwrap();
    let snap_before = recursive_dir_snapshot(tmp.path());

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "GH_TOKEN".to_string(),
        "synthetic-fixture-token".to_string(),
    );

    let probe_calls = AtomicUsize::new(0);
    let probe = |url: &str, timeout_ms: u64| {
        probe_calls.fetch_add(1, Ordering::SeqCst);
        assert_eq!(url, "https://accounts.promptdriven.ai");
        assert!(
            timeout_ms > 0 && timeout_ms <= 1500,
            "timeout_ms={timeout_ms}"
        );
        CloudProbeOutcome::failed(
            vec![
                "error sending request for url (https://accounts.promptdriven.ai)".to_string(),
                "invalid peer certificate: no alternative certificate subject name matches target host name 'accounts.promptdriven.ai'".to_string(),
            ],
            false,
        )
    };

    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: tmp.path(),
        env: &env,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1500),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: Some((hosts_file.as_path(), Some("/etc/hosts"))),
        cloud_probe_override: Some(&probe),
    });

    assert_eq!(probe_calls.load(Ordering::SeqCst), 1);
    assert_eq!(report.exit_code, 1);
    assert!(!report.ok);
    assert!(report.summary.issues >= 2);

    let check = &report.checks.cloud_access;
    assert_eq!(check.status, "warn");
    assert!(!check.ready);
    assert_eq!(check.accounts_url, "https://accounts.promptdriven.ai");
    assert_eq!(check.accounts_host, "accounts.promptdriven.ai");
    assert_eq!(check.enrolled_accounts, 1);

    let ov = check
        .hosts_override
        .as_ref()
        .expect("expected hosts_override");
    assert_eq!(ov.path, "/etc/hosts");
    assert_eq!(ov.host, "accounts.promptdriven.ai");
    assert_eq!(
        ov.entries,
        vec![DoctorHostsOverrideEntry {
            line: 3,
            address: "203.0.113.42".to_string(),
        }]
    );

    assert_eq!(check.reachability.status, "tls_error");
    assert_eq!(check.reachability.kind.as_deref(), Some("certificate"));
    assert!(report
        .findings
        .iter()
        .any(|f| f.code == "cloud-accounts-hosts-override" && f.severity == "warn"));
    assert!(report
        .findings
        .iter()
        .any(|f| f.code == "cloud-accounts-tls-error" && f.severity == "warn"));

    let val: Value = serde_json::to_value(&report).unwrap();
    assert!(val.get("cloud_access").is_none());
    assert_eq!(val["checks"]["cloud_access"]["status"], "warn");
    assert_eq!(
        val["checks"]["cloud_access"]["hosts_override"]["entries"][0]["line"],
        3
    );
    assert_eq!(
        val["checks"]["cloud_access"]["hosts_override"]["entries"][0]["address"],
        "203.0.113.42"
    );
    assert_eq!(
        val["checks"]["cloud_access"]["reachability"]["status"],
        "tls_error"
    );

    let rendered = format_doctor_report(&report, Some(&home.to_string_lossy()));
    assert!(rendered.contains("⚠ PDD Cloud"), "{rendered}");
    assert!(
        rendered.contains("/etc/hosts line 3 overrides accounts.promptdriven.ai to 203.0.113.42"),
        "{rendered}"
    );
    assert!(
        rendered.contains("wrong TLS certificate for accounts.promptdriven.ai"),
        "{rendered}"
    );
    assert!(
        rendered.contains("Remove the accounts.promptdriven.ai line from /etc/hosts"),
        "{rendered}"
    );
    assert!(
        rendered.contains("This computer reached the wrong server. Check /etc/hosts, your VPN, or your Wi-Fi sign-in page."),
        "{rendered}"
    );
    assert!(!rendered.contains('\x1b'));

    assert_eq!(recursive_dir_snapshot(tmp.path()), snap_before);
}

#[test]
fn doctor_detects_windows_hosts_override_with_bom_crlf_and_blank_systemroot_windir_fallback() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    make_enrolled_home(&home);

    let hosts_file = tmp.path().join("win-hosts");
    fs::write(
        &hosts_file,
        "\u{feff}127.0.0.1 localhost\r\n\
         # 198.51.100.1 accounts.promptdriven.ai\r\n\
         198.51.100.77 ACCOUNTS.PROMPTDRIVEN.AI.\r\n\
         2001:db8::99 accounts.promptdriven.ai\r\n",
    )
    .unwrap();
    let snap_before = recursive_dir_snapshot(tmp.path());

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("SystemRoot".to_string(), "   ".to_string());
    env.insert("WINDIR".to_string(), r"D:\Win\".to_string());
    env.insert("GH_TOKEN".to_string(), "synthetic-win-tok".to_string());

    let (_, display_path) = resolve_hosts_file_path_for_platform(&env, true);
    assert_eq!(display_path, r"D:\Win\System32\drivers\etc\hosts");

    let probe = |_url: &str, _timeout_ms: u64| {
        CloudProbeOutcome::failed(
            vec!["invalid peer certificate: UnknownIssuer".to_string()],
            false,
        )
    };

    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: tmp.path(),
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1500),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: Some((hosts_file.as_path(), Some(display_path.as_str()))),
        cloud_probe_override: Some(&probe),
    });

    let ov = report
        .checks
        .cloud_access
        .hosts_override
        .as_ref()
        .expect("windows hosts override");
    assert_eq!(ov.path, r"D:\Win\System32\drivers\etc\hosts");
    assert_eq!(ov.entries.len(), 2);
    assert_eq!(ov.entries[0].line, 3);
    assert_eq!(ov.entries[0].address, "198.51.100.77");
    assert_eq!(ov.entries[1].line, 4);
    assert_eq!(ov.entries[1].address, "2001:db8::99");

    let rendered = format_doctor_report(&report, Some(&home.to_string_lossy()));
    assert!(
        rendered.contains(
            r"D:\Win\System32\drivers\etc\hosts overrides accounts.promptdriven.ai (lines 3: 198.51.100.77, 4: 2001:db8::99)"
        ),
        "{rendered}"
    );
    assert_eq!(recursive_dir_snapshot(tmp.path()), snap_before);
}

#[test]
fn doctor_clean_hosts_dns_advisory_preserves_gh_unauthenticated_advisory_and_exits_zero() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    make_enrolled_home(&home);

    // Construct an otherwise healthy installation fixture so we prove end-to-end that DNS +
    // unauthenticated advisories produce exit_code == 0, ok == true, summary.issues == 0.
    let pkg_root = tmp.path().join("pkg");
    fs::create_dir_all(&pkg_root).unwrap();
    fs::write(
        pkg_root.join("package.json"),
        format!(
            r#"{{"name":"@promptdriven/pdd","version":"{}"}}"#,
            env!("CARGO_PKG_VERSION")
        ),
    )
    .unwrap();
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let fake_pdd = bin_dir.join("pdd");
    test_executable::write_executable(&fake_pdd, "#!/bin/sh\necho 0.2.11\n", 0o755);

    // Install current bundled skills into the test home so skills check is ok and only
    // advisories remain (proving advisory-only doctor exits 0 end-to-end).
    let mut setup_env = BTreeMap::new();
    setup_env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let _ = pdd_setup::skills::setup_skills(&pdd_setup::skills::SetupSkillsOptions {
        package_root: Some(&pkg_root),
        cwd: tmp.path(),
        home: &home,
        claude_config_dir: None,
        codex_home: None,
        skills_dir: None,
        env: &setup_env,
    });

    let hosts_file = tmp.path().join("clean-hosts");
    fs::write(
        &hosts_file,
        "127.0.0.1 localhost\n# 203.0.113.42 accounts.promptdriven.ai\n",
    )
    .unwrap();
    let snap_before = recursive_dir_snapshot(tmp.path());

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PATH".to_string(), bin_dir.to_string_lossy().into_owned());
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "https://dns-fail.example.invalid.".to_string(),
    );

    let dns_probe = |_url: &str, _timeout_ms: u64| {
        CloudProbeOutcome::failed(
            vec![
                "error sending request for url (https://dns-fail.example.invalid.)".to_string(),
                "dns error: failed to lookup address information: Name or service not known"
                    .to_string(),
            ],
            false,
        )
    };

    let report = collect_doctor_report(&DoctorOptions {
        package_root: Some(&pkg_root),
        current_bin: Some(&fake_pdd),
        cwd: tmp.path(),
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1500),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: Some(&|program, _args, _cwd, _env, _timeout_ms| {
            if program == "git" {
                pdd_infra::subprocess::ExecResult::synthetic(
                    Some(0),
                    "git version 2.45.0\n",
                    "",
                    None,
                )
            } else {
                pdd_infra::subprocess::ExecResult::synthetic(None, "", "", Some("ENOENT"))
            }
        }),
        hosts_override_path: Some((hosts_file.as_path(), Some("/etc/hosts"))),
        cloud_probe_override: Some(&dns_probe),
    });

    assert_eq!(
        report.exit_code, 0,
        "advisory-only report must exit 0; findings={:?}",
        report.findings
    );
    assert!(report.ok);
    assert_eq!(report.summary.issues, 0);
    assert!(report.summary.advisories >= 2);
    assert_eq!(
        report.checks.cloud_access.accounts_host,
        "dns-fail.example.invalid"
    );
    assert!(report.checks.cloud_access.hosts_override.is_none());
    assert_eq!(report.checks.cloud_access.status, "advisory");
    assert_eq!(report.checks.cloud_access.reachability.status, "dns_error");

    let rendered = format_doctor_report(&report, Some(&home.to_string_lossy()));
    assert!(rendered.contains("– PDD Cloud"), "{rendered}");
    assert!(
        rendered.contains("DNS lookup failed for dns-fail.example.invalid"),
        "{rendered}"
    );
    assert!(
        rendered.contains("This computer cannot find the server. Check your internet connection."),
        "{rendered}"
    );
    assert!(
        rendered.contains("GitHub CLI not signed in"),
        "gh unauthenticated advisory disappeared from human output:\n{rendered}"
    );
    assert!(
        rendered.contains("fix: gh auth login && pdd request-access"),
        "gh unauthenticated fix disappeared from human output:\n{rendered}"
    );
    assert_eq!(recursive_dir_snapshot(tmp.path()), snap_before);
}

#[test]
fn doctor_redacts_env_secrets_across_url_host_hosts_override_and_enforces_cap_and_independent_advisory(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();

    // 1. Opaque PDD_TOKEN and GH_TOKEN in isolated env must be redacted from accounts_url,
    //    accounts_host, hosts_override.host, findings, and transport diagnosis.
    let opaque_pdd_tok = "opaque-pdd-tok-isolated-4388-xyz";
    let opaque_gh_tok = "opaque-gh-tok-isolated-4388-abc";
    let secret_hosts = tmp.path().join("secret-hosts");
    fs::write(
        &secret_hosts,
        format!("203.0.113.42 {opaque_pdd_tok}.example.invalid\n"),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("PDD_TOKEN".to_string(), opaque_pdd_tok.to_string());
    env.insert("GH_TOKEN".to_string(), opaque_gh_tok.to_string());
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        format!("https://{opaque_pdd_tok}.example.invalid"),
    );

    let seen_timeout = AtomicUsize::new(0);
    let leaky_probe = |_url: &str, timeout_ms: u64| {
        seen_timeout.store(timeout_ms as usize, Ordering::SeqCst);
        CloudProbeOutcome::failed(
            vec![format!(
                "invalid peer certificate: echoed {opaque_pdd_tok} and {opaque_gh_tok}"
            )],
            false,
        )
    };

    // Request 5,000ms -> strictly capped to <= 1,500ms at check_cloud_access_health boundary.
    let (check, findings) = check_cloud_access_health_with_hooks(
        &env,
        &home.to_string_lossy(),
        true,
        5_000,
        Some((secret_hosts.as_path(), Some("/etc/hosts"))),
        Some(&leaky_probe),
    );
    let passed_timeout = seen_timeout.load(Ordering::SeqCst);
    assert!(
        passed_timeout > 0 && passed_timeout <= 1_500,
        "probe timeout exceeded 1500ms cap: {passed_timeout}"
    );
    assert!(
        check.hosts_override.is_some(),
        "operational host matching must still find hosts override"
    );
    let json_text = serde_json::to_string(&check).unwrap();
    assert!(!json_text.contains(opaque_pdd_tok), "{json_text}");
    assert!(!json_text.contains(opaque_gh_tok), "{json_text}");
    for f in &findings {
        assert!(!f.message.contains(opaque_pdd_tok), "{}", f.message);
        assert!(!f.message.contains(opaque_gh_tok), "{}", f.message);
        if let Some(ref rem) = f.remediation {
            assert!(!rem.contains(opaque_pdd_tok), "{rem}");
            assert!(!rem.contains(opaque_gh_tok), "{rem}");
        }
    }

    // 2. Query-string PDD_ACCOUNTS_URL must be rejected and redacted, never serialized raw.
    let mut env_q = env.clone();
    env_q.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        format!("https://accounts.promptdriven.ai/?token=query-secret-4388&extra={opaque_pdd_tok}"),
    );
    let probe_calls = AtomicUsize::new(0);
    let never_probe = |_u: &str, _t: u64| {
        probe_calls.fetch_add(1, Ordering::SeqCst);
        CloudProbeOutcome::Reachable { status: 200 }
    };
    let (check_q, findings_q) = check_cloud_access_health_with_hooks(
        &env_q,
        &home.to_string_lossy(),
        true,
        1_500,
        Some((Path::new(""), Some("/etc/hosts"))),
        Some(&never_probe),
    );
    assert_eq!(probe_calls.load(Ordering::SeqCst), 0);
    assert_eq!(check_q.status, "warn");
    assert_eq!(check_q.reachability.status, "skipped");
    assert!(findings_q
        .iter()
        .any(|f| f.code == "cloud-accounts-url-invalid"));
    let q_json = serde_json::to_string(&check_q).unwrap();
    assert!(!q_json.contains("query-secret-4388"), "{q_json}");
    assert!(!q_json.contains(opaque_pdd_tok), "{q_json}");

    // 3. Invalid PDD_RUNTIME_URL must NOT suppress `cloud-access-unverified` when gh is signed in,
    //    enrolled_accounts == 0, hosts are clean, and accounts reachability is ok.
    let mut env_rt = BTreeMap::new();
    let gh_tok = "gho_synthetic_mixed_advisory_4388";
    env_rt.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env_rt.insert("GH_TOKEN".to_string(), gh_tok.to_string());
    env_rt.insert(
        "PDD_RUNTIME_URL".to_string(),
        "http://insecure.example.invalid".to_string(),
    );
    env_rt.insert("PDD_ACCOUNTS_URL".to_string(), "   ".to_string());
    env_rt.insert(
        "PDD_CLOUD_URL".to_string(),
        "https://accounts.promptdriven.ai.".to_string(),
    );
    let ok_probe = |_u: &str, _t: u64| CloudProbeOutcome::Reachable { status: 200 };
    let report_rt = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: tmp.path(),
        env: &env_rt,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1500),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: Some((Path::new(""), Some("/etc/hosts"))),
        cloud_probe_override: Some(&ok_probe),
    });
    assert_eq!(report_rt.checks.cloud_access.status, "warn");
    assert!(report_rt.checks.cloud_access.gh_authenticated);
    assert_eq!(
        report_rt.checks.cloud_access.accounts_host,
        "accounts.promptdriven.ai"
    );
    assert!(
        report_rt
            .findings
            .iter()
            .any(|f| f.code == "cloud-runtime-url-invalid" && f.severity == "warn"),
        "expected cloud-runtime-url-invalid on report_rt: {:?}",
        report_rt.findings
    );
    assert!(
        report_rt
            .findings
            .iter()
            .any(|f| f.code == "cloud-access-unverified" && f.severity == "advisory"),
        "invalid PDD_RUNTIME_URL must not suppress cloud-access-unverified on report_rt: {:?}",
        report_rt.findings
    );
    let rendered_rt = format_doctor_report(&report_rt, Some(&home.to_string_lossy()));
    assert!(
        rendered_rt.contains("⚠ PDD Cloud       1 issue, 1 advisory"),
        "expected accurate mixed warn+advisory header:\n{rendered_rt}"
    );
    assert!(rendered_rt.contains("(advisory)"), "{rendered_rt}");
    assert!(
        rendered_rt.contains("pdd request-access --status"),
        "expected cloud-access-unverified guidance on rendered_rt:\n{rendered_rt}"
    );
    assert!(!rendered_rt.contains(gh_tok), "{rendered_rt}");
}

#[test]
fn real_probe_sends_head_zero_auth_disables_redirects_fails_closed_on_bad_tls_and_caps_timeout() {
    let redirect_target = ManagedTcpServer::start(|mut s, _stop| {
        let _ = read_full_http_headers(&mut s);
        let _ = s.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n");
    });
    let target_addr = redirect_target.addr;

    let seen_req = Arc::new(Mutex::new(String::new()));
    let seen_req_c = Arc::clone(&seen_req);
    let redirect_origin = ManagedTcpServer::start(move |mut s, _stop| {
        let headers = read_full_http_headers(&mut s);
        *seen_req_c.lock().unwrap() = headers;
        let resp = format!(
            "HTTP/1.1 302 Found\r\nLocation: http://{target_addr}/evil\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
        );
        let _ = s.write_all(resp.as_bytes());
        let _ = s.flush();
    });

    let outcome = probe_cloud_accounts_url(&format!("http://{}", redirect_origin.addr), 1500);
    assert_eq!(outcome, CloudProbeOutcome::Reachable { status: 302 });
    assert_eq!(redirect_origin.hits(), 1);
    assert_eq!(
        redirect_target.hits(),
        0,
        "probe must never follow redirects"
    );
    let raw_req = seen_req.lock().unwrap().clone();
    assert!(
        raw_req.starts_with("HEAD / HTTP/"),
        "probe must send HEAD request: {raw_req}"
    );
    assert!(
        !raw_req.to_ascii_lowercase().contains("authorization:"),
        "probe must send zero auth headers: {raw_req}"
    );

    let tls_server = ManagedTlsServer::start("wrong-server.example.invalid");
    let tls_outcome = probe_cloud_accounts_url(&tls_server.origin, 1500);
    assert_eq!(tls_server.hits(), 1, "TLS probe must not retry");
    match tls_outcome {
        CloudProbeOutcome::Failed {
            error_chain,
            signals,
            ..
        } => {
            let diag = diagnose_cloud_transport_error_with_signals(
                &tls_server.origin,
                &error_chain,
                signals,
                &[],
            );
            assert_eq!(diag.kind, CloudTransportErrorKind::Certificate);
            assert_eq!(diag.code, "tls_error");
            assert!(!diag.retryable);
        }
        other => panic!("expected TLS failure, got {other:?}"),
    }

    let slow_held: Arc<Mutex<Vec<TcpStream>>> = Arc::new(Mutex::new(Vec::new()));
    let slow_held_c = Arc::clone(&slow_held);
    let slow = ManagedTcpServer::start(move |stream, _stop| {
        slow_held_c.lock().unwrap().push(stream);
    });
    let start = Instant::now();
    let timeout_outcome = probe_cloud_accounts_url(&format!("http://{}", slow.addr), 250);
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_millis(1_200),
        "250ms probe exceeded timeout bound: {elapsed:?}"
    );
    assert_eq!(slow.hits(), 1, "slow probe must never retry");
    match timeout_outcome {
        CloudProbeOutcome::Failed { is_timeout, .. } => {
            assert!(is_timeout, "expected timeout flag");
        }
        other => panic!("expected timeout failure, got {other:?}"),
    }

    let start_cap = Instant::now();
    let capped_outcome = probe_cloud_accounts_url(&format!("http://{}", slow.addr), 5_000);
    let elapsed_cap = start_cap.elapsed();
    assert!(
        elapsed_cap < Duration::from_millis(2_800),
        "5000ms probe was not capped to 1500ms: {elapsed_cap:?}"
    );
    assert_eq!(slow.hits(), 2);
    match capped_outcome {
        CloudProbeOutcome::Failed { is_timeout, .. } => assert!(is_timeout),
        other => panic!("expected capped timeout failure, got {other:?}"),
    }
}

#[test]
fn doctor_never_leaks_credentials_in_rejected_uppercase_or_malformed_urls_json_and_human() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_RUNTIME_URL".to_string(),
        "HTTPS://alice:runtime-secret-pw-4388@runtime.example.invalid/?%74oken=rt-q-4388"
            .to_string(),
    );
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "HTTPS://bob:accounts-secret-pw-4388@accounts.example.invalid/?%74oken=ac-q-4388"
            .to_string(),
    );

    let never_probe = |_u: &str, _t: u64| -> CloudProbeOutcome {
        panic!("invalid accounts URL must not be probed");
    };
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: tmp.path(),
        env: &env,
        home: Some(&home),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1500),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
        hosts_override_path: Some((Path::new(""), Some("/etc/hosts"))),
        cloud_probe_override: Some(&never_probe),
    });

    assert_eq!(report.exit_code, 1);
    assert_eq!(report.checks.cloud_access.runtime_url, "[redacted]");
    assert_eq!(report.checks.cloud_access.accounts_url, "[redacted]");
    assert_eq!(report.checks.cloud_access.reachability.status, "skipped");
    assert!(report
        .findings
        .iter()
        .any(|f| f.code == "cloud-runtime-url-invalid"
            && f.message.contains("embedded credentials are not allowed")));
    assert!(report
        .findings
        .iter()
        .any(|f| f.code == "cloud-accounts-url-invalid"
            && f.message.contains("embedded credentials are not allowed")));

    let json_text = serde_json::to_string(&report).unwrap();
    let human_text = format_doctor_report(&report, Some(&home.to_string_lossy()));
    for secret in [
        "runtime-secret-pw-4388",
        "accounts-secret-pw-4388",
        "rt-q-4388",
        "ac-q-4388",
        "alice:",
        "bob:",
    ] {
        assert!(
            !json_text.contains(secret),
            "leaked {secret} in JSON: {json_text}"
        );
        assert!(
            !human_text.contains(secret),
            "leaked {secret} in human output: {human_text}"
        );
    }
}

#[test]
fn resolve_hosts_file_path_rejects_windows_unc_device_and_traversal_bases() {
    let mut env = BTreeMap::new();
    env.insert("SystemRoot".to_string(), r"\\evil-host\share".to_string());
    env.insert("WINDIR".to_string(), r"\\?\UNC\evil\share".to_string());
    let (_fs_path, display) = resolve_hosts_file_path_for_platform(&env, true);
    assert_eq!(display, r"C:\Windows\System32\drivers\etc\hosts");

    env.insert("WINDIR".to_string(), r"D:\WinNT\".to_string());
    let (_fs_path2, display2) = resolve_hosts_file_path_for_platform(&env, true);
    assert_eq!(display2, r"D:\WinNT\System32\drivers\etc\hosts");

    env.insert("SystemRoot".to_string(), r"C:\Windows\..\Evil".to_string());
    let (_fs_path3, display3) = resolve_hosts_file_path_for_platform(&env, true);
    assert_eq!(display3, r"D:\WinNT\System32\drivers\etc\hosts");
}

#[test]
fn doctor_redacts_ipv6_zone_secrets_in_structured_hosts_entries_without_mangling_etc_hosts_with_short_secret(
) {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let zone_secret = "zone-secret-tok-4388";
    let hosts_file = tmp.path().join("hosts-zone");
    fs::write(
        &hosts_file,
        format!("fe80::1%{zone_secret} accounts.promptdriven.ai\n"),
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("CUSTOM_API_TOKEN".to_string(), zone_secret.to_string());
    // Short env secret matching `"etc"` must NOT corrupt fixed `/etc/hosts` or static remediation.
    env.insert("SHORT_TOKEN".to_string(), "etc".to_string());

    let ok_probe = |_u: &str, _t: u64| CloudProbeOutcome::Reachable { status: 200 };
    let (check, findings) = check_cloud_access_health_with_hooks(
        &env,
        &home.to_string_lossy(),
        true,
        1_500,
        Some((hosts_file.as_path(), Some("/etc/hosts"))),
        Some(&ok_probe),
    );
    let ov = check.hosts_override.as_ref().expect("expected override");
    assert_eq!(
        ov.path, "/etc/hosts",
        "fixed /etc/hosts must not be mangled"
    );
    assert!(
        !ov.entries[0].address.contains(zone_secret),
        "IPv6 zone secret leaked in structured entry: {:?}",
        ov.entries[0]
    );
    let json_text = serde_json::to_string(&check).unwrap();
    assert!(!json_text.contains(zone_secret), "{json_text}");
    let finding = findings
        .iter()
        .find(|f| f.code == "cloud-accounts-hosts-override")
        .expect("override finding");
    assert!(
        finding
            .message
            .contains("/etc/hosts line 1 overrides accounts.promptdriven.ai to "),
        "{}",
        finding.message
    );
    assert!(
        !finding.message.contains(zone_secret),
        "{}",
        finding.message
    );
    assert!(
        finding
            .remediation
            .as_deref()
            .unwrap_or("")
            .contains("Remove the accounts.promptdriven.ai line from /etc/hosts"),
        "{:?}",
        finding.remediation
    );
}
