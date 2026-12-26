//! Tests for `pdd doctor` hosts-file override detection, strict-TLS Cloud Accounts
//! reachability probe, JSON schema, and plain-English formatting (PR #4399 / issue #4388).

use pdd_infra::http::{probe_cloud_accounts_url, CloudProbeOutcome};
use pdd_setup::doctor::{
    check_cloud_access_health_with_hooks, collect_doctor_report, format_doctor_report,
    resolve_hosts_file_path, DoctorHostsOverrideEntry, DoctorOptions,
};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn make_enrolled_home(home: &std::path::Path) {
    fs::create_dir_all(home.join(".local/state/pdd")).unwrap();
    fs::write(
        home.join(".local/state/pdd/accounts-state.json"),
        r#"{"version":1,"enrolled":true,"providers":["codex"],"active":{"codex":{"account_id":"acc-codex-1"}}}"#,
    )
    .unwrap();
}

fn dir_snapshot(dir: &std::path::Path) -> Vec<String> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let meta = entry.metadata().unwrap();
        out.push(format!(
            "{}:len={}",
            entry.file_name().to_string_lossy(),
            meta.len()
        ));
    }
    out.sort();
    out
}

#[test]
fn doctor_reports_unix_hosts_override_and_tls_cert_problem_readonly() {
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
         # 203.0.113.88 clean-accounts.example.invalid\n",
    )
    .unwrap();
    let snap_before = dir_snapshot(&hosts_dir);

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
        assert_eq!(timeout_ms, 1500);
        CloudProbeOutcome::Failed {
            error_chain: vec![
                "error sending request for url (https://accounts.promptdriven.ai)".to_string(),
                "invalid peer certificate: no alternative certificate subject name matches target host name 'accounts.promptdriven.ai'".to_string(),
            ],
            is_timeout: false,
        }
    };

    let (check, findings) = check_cloud_access_health_with_hooks(
        &env,
        &home.to_string_lossy(),
        true,
        1500,
        Some((hosts_file.as_path(), Some("/etc/hosts"))),
        Some(&probe),
    );

    assert_eq!(probe_calls.load(Ordering::SeqCst), 1);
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

    assert!(findings
        .iter()
        .any(|f| f.code == "cloud-accounts-hosts-override" && f.severity == "warn"));
    assert!(findings
        .iter()
        .any(|f| f.code == "cloud-accounts-tls-error" && f.severity == "warn"));

    // Verify full report formatting contains exact hosts + TLS details and excludes comments/partials.
    let mut report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: tmp.path(),
        env: &{
            let mut e = env.clone();
            e.insert(
                "PDD_ACCOUNTS_URL".to_string(),
                "http://127.0.0.1:1".to_string(),
            );
            e
        },
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(200),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
    });
    report.findings.retain(|f| f.check != "cloud_access");
    report.findings.extend(findings.clone());
    report.checks.cloud_access = check;
    report.summary.issues = report
        .findings
        .iter()
        .filter(|f| f.severity == "warn" || f.severity == "error")
        .count();
    report.ok = report.summary.issues == 0;
    report.exit_code = if report.ok { 0 } else { 1 };

    assert_eq!(report.exit_code, 1);
    let text = format_doctor_report(&report, Some(&home.to_string_lossy()));
    assert!(text.contains("⚠ PDD Cloud"), "{text}");
    assert!(
        text.contains("wrong TLS certificate for accounts.promptdriven.ai"),
        "{text}"
    );
    assert!(text.contains("/etc/hosts"), "{text}");
    assert!(text.contains("203.0.113.42"), "{text}");
    assert!(!text.contains("198.51.100.1"), "{text}");
    assert!(!text.contains("203.0.113.9"), "{text}");
    assert!(!text.contains('\x1b'), "no ANSI escapes: {text}");

    // Verify JSON nests checks.cloud_access and does NOT flatten cloud_access to top level.
    let json_val: Value = serde_json::to_value(&report).unwrap();
    assert!(json_val.get("cloud_access").is_none());
    assert_eq!(json_val["checks"]["cloud_access"]["status"], "warn");
    assert_eq!(
        json_val["checks"]["cloud_access"]["hosts_override"]["entries"][0]["line"],
        3
    );
    assert_eq!(
        json_val["checks"]["cloud_access"]["reachability"]["status"],
        "tls_error"
    );

    // Strictly read-only check.
    assert_eq!(snap_before, dir_snapshot(&hosts_dir));
}

#[test]
fn doctor_detects_windows_hosts_override_and_trailing_dot_case_insensitively() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    make_enrolled_home(&home);

    let win_hosts = tmp.path().join("win_hosts");
    fs::write(
        &win_hosts,
        "# Windows hosts file\r\n198.51.100.55 ACCOUNTS.PROMPTDRIVEN.AI.\r\n",
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert("OS".to_string(), "Windows_NT".to_string());
    env.insert("SystemRoot".to_string(), r"C:\Windows".to_string());

    let (_, resolved_display) = resolve_hosts_file_path(&env);
    assert_eq!(resolved_display, r"C:\Windows\System32\drivers\etc\hosts");

    let probe = |_url: &str, _timeout_ms: u64| CloudProbeOutcome::Failed {
        error_chain: vec!["invalid peer certificate: UnknownIssuer".to_string()],
        is_timeout: false,
    };

    let (check, findings) = check_cloud_access_health_with_hooks(
        &env,
        &home.to_string_lossy(),
        true,
        1500,
        Some((win_hosts.as_path(), Some(&resolved_display))),
        Some(&probe),
    );

    assert_eq!(check.status, "warn");
    assert!(!check.ready);
    let ov = check.hosts_override.as_ref().unwrap();
    assert_eq!(ov.path, r"C:\Windows\System32\drivers\etc\hosts");
    assert_eq!(ov.host, "accounts.promptdriven.ai");
    assert_eq!(ov.entries.len(), 1);
    assert_eq!(ov.entries[0].line, 2);
    assert_eq!(ov.entries[0].address, "198.51.100.55");
    assert_eq!(check.reachability.status, "tls_error");
    assert!(findings
        .iter()
        .any(|f| f.code == "cloud-accounts-hosts-override"));
    assert!(findings
        .iter()
        .any(|f| f.code == "cloud-accounts-tls-error"));
}

#[test]
fn doctor_clean_hosts_reachable_is_ok_and_dns_or_timeout_is_advisory() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    make_enrolled_home(&home);

    let hosts_file = tmp.path().join("hosts");
    fs::write(
        &hosts_file,
        "127.0.0.1 localhost\n# 203.0.113.88 clean-accounts.example.invalid\n",
    )
    .unwrap();

    // 1. Clean hosts + reachable -> ok, ready=true, 0 findings.
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "https://clean-accounts.example.invalid".to_string(),
    );
    let ok_probe = |_url: &str, _timeout_ms: u64| CloudProbeOutcome::Reachable { status: 200 };
    let (ok_check, ok_findings) = check_cloud_access_health_with_hooks(
        &env,
        &home.to_string_lossy(),
        true,
        1500,
        Some((hosts_file.as_path(), Some("/etc/hosts"))),
        Some(&ok_probe),
    );
    assert_eq!(ok_check.status, "ok");
    assert!(ok_check.ready);
    assert!(ok_check.hosts_override.is_none());
    assert_eq!(ok_check.reachability.status, "ok");
    assert!(ok_findings.is_empty());

    // 2. Clean hosts + DNS failure -> advisory (exit 0), exact DNS message + next step.
    env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "https://dns-fail.example.invalid".to_string(),
    );
    let dns_probe = |_url: &str, _timeout_ms: u64| CloudProbeOutcome::Failed {
        error_chain: vec![
            "error sending request for url (https://dns-fail.example.invalid)".to_string(),
            "dns error: failed to lookup address information: Name or service not known"
                .to_string(),
        ],
        is_timeout: false,
    };
    let (dns_check, dns_findings) = check_cloud_access_health_with_hooks(
        &env,
        &home.to_string_lossy(),
        true,
        1500,
        Some((hosts_file.as_path(), Some("/etc/hosts"))),
        Some(&dns_probe),
    );
    assert_eq!(dns_check.status, "advisory");
    assert!(!dns_check.ready);
    assert!(dns_check.hosts_override.is_none());
    assert_eq!(dns_check.reachability.status, "dns_error");
    assert_eq!(dns_check.reachability.kind.as_deref(), Some("dns"));
    assert!(dns_check
        .reachability
        .message
        .as_deref()
        .unwrap()
        .contains("DNS lookup failed for dns-fail.example.invalid"));
    assert_eq!(
        dns_check.reachability.next_step.as_deref(),
        Some("This computer cannot find the server. Check your internet connection.")
    );
    assert_eq!(dns_findings.len(), 1);
    assert_eq!(dns_findings[0].severity, "advisory");
    assert_eq!(dns_findings[0].code, "cloud-accounts-unreachable");

    // Verify human formatter prints exact DNS advisory + fix and stays Healthy (exit 0).
    let mut report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: tmp.path(),
        env: &{
            let mut e = env.clone();
            e.insert(
                "PDD_ACCOUNTS_URL".to_string(),
                "http://127.0.0.1:1".to_string(),
            );
            e
        },
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(200),
        node_version: Some("22.23.2"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
    });
    report.checks.cloud_access = dns_check;
    report.findings = dns_findings;
    report.summary.issues = 0;
    report.summary.advisories = 1;
    report.ok = true;
    report.exit_code = 0;
    report.next_steps.clear();

    let text = format_doctor_report(&report, Some(&home.to_string_lossy()));
    assert!(text.contains("– PDD Cloud"), "{text}");
    assert!(
        text.contains("DNS lookup failed for dns-fail.example.invalid"),
        "{text}"
    );
    assert!(
        text.contains(
            "    fix: This computer cannot find the server. Check your internet connection."
        ),
        "{text}"
    );
    assert!(
        text.contains("Healthy: no actionable issues found."),
        "{text}"
    );
}

#[test]
fn doctor_rejects_insecure_or_credentialed_accounts_url_without_probing_or_leaking() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    make_enrolled_home(&home);

    let probe_calls = AtomicUsize::new(0);
    let probe = |_url: &str, _timeout_ms: u64| {
        probe_calls.fetch_add(1, Ordering::SeqCst);
        CloudProbeOutcome::Reachable { status: 200 }
    };

    for bad_url in [
        "http://accounts.promptdriven.ai",
        "https://alice:top-secret-pw-4388@accounts.promptdriven.ai",
    ] {
        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert("PDD_ACCOUNTS_URL".to_string(), bad_url.to_string());

        let (check, findings) = check_cloud_access_health_with_hooks(
            &env,
            &home.to_string_lossy(),
            true,
            1500,
            None,
            Some(&probe),
        );
        assert_eq!(check.status, "warn");
        assert_eq!(check.reachability.status, "skipped");
        assert!(findings
            .iter()
            .any(|f| f.code == "cloud-accounts-url-invalid" && f.severity == "warn"));
        for f in &findings {
            assert!(!f.message.contains("top-secret-pw-4388"), "{}", f.message);
            assert!(!f.message.contains("alice:"), "{}", f.message);
        }
        assert!(!check.accounts_url.contains("top-secret-pw-4388"));
    }
    assert_eq!(
        probe_calls.load(Ordering::SeqCst),
        0,
        "invalid accounts URL must never be probed"
    );
}

#[test]
fn real_probe_sends_zero_auth_headers_disables_redirects_and_bounds_timeout() {
    // 1. Verify zero auth headers and disabled redirects on 302.
    let redirect_target = TcpListener::bind("127.0.0.1:0").unwrap();
    let target_addr = redirect_target.local_addr().unwrap();
    let target_hits = Arc::new(AtomicUsize::new(0));
    let target_hits_c = Arc::clone(&target_hits);
    thread::spawn(move || {
        for _ in redirect_target.incoming().flatten() {
            target_hits_c.fetch_add(1, Ordering::SeqCst);
        }
    });

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let seen_req = Arc::new(Mutex::new(String::new()));
    let seen_req_c = Arc::clone(&seen_req);
    thread::spawn(move || {
        if let Ok((mut s, _)) = listener.accept() {
            let mut buf = [0u8; 2048];
            let n = s.read(&mut buf).unwrap_or(0);
            *seen_req_c.lock().unwrap() = String::from_utf8_lossy(&buf[..n]).into_owned();
            let resp = format!(
                "HTTP/1.1 302 Found\r\nLocation: http://{target_addr}/evil\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = s.write_all(resp.as_bytes());
            let _ = s.flush();
        }
    });

    let outcome = probe_cloud_accounts_url(&format!("http://{addr}"), 1500);
    assert_eq!(outcome, CloudProbeOutcome::Reachable { status: 302 });
    assert_eq!(
        target_hits.load(Ordering::SeqCst),
        0,
        "probe must never follow redirects"
    );
    let raw_req = seen_req.lock().unwrap().to_ascii_lowercase();
    assert!(
        !raw_req.contains("authorization:"),
        "probe must send zero auth headers: {raw_req}"
    );

    // 2. Verify slow server is bounded by timeout_ms and reports timeout.
    let slow = TcpListener::bind("127.0.0.1:0").unwrap();
    let slow_addr = slow.local_addr().unwrap();
    thread::spawn(move || {
        if let Ok((stream, _)) = slow.accept() {
            let _keep = stream;
            thread::sleep(Duration::from_millis(1200));
        }
    });
    let start = Instant::now();
    let timeout_outcome = probe_cloud_accounts_url(&format!("http://{slow_addr}"), 250);
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_millis(1200),
        "probe exceeded timeout bound: {elapsed:?}"
    );
    match timeout_outcome {
        CloudProbeOutcome::Failed { is_timeout, .. } => {
            assert!(is_timeout, "expected timeout flag");
        }
        other => panic!("expected timeout failure, got {other:?}"),
    }
}
