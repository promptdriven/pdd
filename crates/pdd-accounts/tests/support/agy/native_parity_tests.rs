#![cfg(unix)]

use super::{
    fake_script, pool_account, run_wrapper, wait_for, FakeCloud, LEASE_A, LEASE_B, TOKEN_PATH,
};
use pdd_accounts::wrappers::agy::run_pdd_agy_subcommand;
use rustls::pki_types::{pem::PemObject, CertificateDer, ServerName};
use serde_json::{json, Value};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[test]
fn agy_native_parity_subcommands_standalone_separator_settings_pool_and_fail_open() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let personal = Path::new(&env["HOME"]);
    let personal_token = personal.join(TOKEN_PATH);
    fs::create_dir_all(personal_token.parent().unwrap()).unwrap();
    fs::write(&personal_token, "personal-agy-oauth-token").unwrap();

    let marker = tmp.path().join("agy-args.txt");
    let fixture = fake_script(
        tmp.path(),
        &format!("printf '%s\\n' \"$@\" > \"{}\"", marker.display()),
    );

    // 1. --pdd-help documents --allow-credits and --no-credits
    let help = run_wrapper(&env, &fixture)
        .arg("--pdd-help")
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0));
    let help_text = String::from_utf8_lossy(&help.stdout);
    assert!(help_text.contains("--allow-credits"), "{help_text}");
    assert!(help_text.contains("--no-credits"), "{help_text}");
    assert!(cloud.captured.lock().unwrap().leases.is_empty());

    // 2. Leading subcommands update, login, logout intercepted cleanly (zero leases, personal token untouched)
    for (sub, needle) in [
        ("update", "auto-update"),
        ("login", "pdd accounts add --provider agy"),
        ("logout", "personal Antigravity login was left untouched"),
    ] {
        let out = run_wrapper(&env, &fixture).arg(sub).output().unwrap();
        assert_eq!(out.status.code(), Some(0), "{sub}: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains(needle), "{sub}: {stdout}");
        assert!(!marker.exists(), "{sub} must not spawn stock agy");
    }
    assert!(cloud.captured.lock().unwrap().leases.is_empty());
    assert_eq!(
        fs::read_to_string(&personal_token).unwrap(),
        "personal-agy-oauth-token"
    );

    // 3. Standalone `pdd-agy -- --version` strips single leading `--`; subcommand mode preserves `--` verbatim.
    let standalone = run_wrapper(&env, &fixture)
        .args(["--", "--version"])
        .output()
        .unwrap();
    assert!(standalone.status.success(), "{standalone:?}");
    assert_eq!(fs::read_to_string(&marker).unwrap(), "--version\n");
    fs::remove_file(&marker).unwrap();

    let mut sub_env = env.clone();
    sub_env.insert("PDD_AGY_BIN".into(), fixture.display().to_string());
    let mut sub_out = Vec::new();
    let mut sub_err = Vec::new();
    let sub_code = super::with_exec_read_lock(|| {
        run_pdd_agy_subcommand(
            &["--".into(), "--version".into()],
            tmp.path(),
            &sub_env,
            &mut sub_out,
            &mut sub_err,
        )
    });
    assert_eq!(sub_code, 0, "stderr={}", String::from_utf8_lossy(&sub_err));
    assert_eq!(fs::read_to_string(&marker).unwrap(), "--\n--version\n");
    fs::remove_file(&marker).unwrap();

    // 4. settings.json default model -> requested_pool: "claude_gpt"; explicit --model gemini -> "gemini"
    cloud.captured.lock().unwrap().leases.clear();
    let settings_path = personal.join(".gemini/antigravity-cli/settings.json");
    fs::write(&settings_path, r#"{"model":"claude-sonnet-4-6"}"#).unwrap();
    let from_settings = run_wrapper(&env, &fixture).arg("hello").output().unwrap();
    assert!(from_settings.status.success(), "{from_settings:?}");
    let override_gemini = run_wrapper(&env, &fixture)
        .args(["--model", "gemini-3-pro", "hello"])
        .output()
        .unwrap();
    assert!(override_gemini.status.success(), "{override_gemini:?}");
    {
        let calls = cloud.captured.lock().unwrap();
        assert_eq!(calls.leases.len(), 2);
        assert_eq!(calls.leases[0]["requested_pool"], "claude_gpt");
        assert_eq!(calls.leases[1]["requested_pool"], "gemini");
    }

    // 5. PDD_AGY_AUTO_FAIL_OPEN=1 fails open on unavailable/cooling seats, fails closed on reauth_required & symlinked runtime!
    cloud.captured.lock().unwrap().pool = Some(vec![]);
    let fail_open = run_wrapper(&env, &fixture)
        .env("PDD_AGY_AUTO_FAIL_OPEN", "1")
        .arg("fail-open-ok")
        .output()
        .unwrap();
    assert!(fail_open.status.success(), "{fail_open:?}");
    assert_eq!(fs::read_to_string(&marker).unwrap(), "fail-open-ok\n");
    fs::remove_file(&marker).unwrap();

    // Fail closed on reauth_required even when PDD_AGY_AUTO_FAIL_OPEN=1!
    let reauth_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let reauth_origin = format!(
        "http://127.0.0.1:{}",
        reauth_listener.local_addr().unwrap().port()
    );
    thread::spawn(move || {
        for stream in reauth_listener.incoming().flatten() {
            let mut s = stream;
            let mut r = BufReader::new(s.try_clone().unwrap());
            let mut line = String::new();
            let _ = r.read_line(&mut line);
            let mut cl = 0usize;
            loop {
                let mut h = String::new();
                if r.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
                    break;
                }
                if let Some((k, v)) = h.split_once(':') {
                    if k.eq_ignore_ascii_case("content-length") {
                        cl = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let mut b = vec![0u8; cl];
            let _ = r.read_exact(&mut b);
            let payload = if line.contains("/v1/accounts/lease") {
                json!({"state": "reauth_required", "account": {"state": "reauth_required", "label": "expired"}}).to_string()
            } else {
                json!({"accounts": []}).to_string()
            };
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                payload.len(),
                payload
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });
    let reauth_out = run_wrapper(&env, &fixture)
        .env("PDD_ACCOUNTS_URL", &reauth_origin)
        .env("PDD_AGY_AUTO_FAIL_OPEN", "1")
        .arg("must-fail-closed")
        .output()
        .unwrap();
    assert!(
        !reauth_out.status.success(),
        "reauth_required must fail closed"
    );
    assert!(
        !marker.exists(),
        "reauth_required must never spawn stock agy"
    );

    // Fail closed on symlinked agy-rt runtime dir even with PDD_AGY_AUTO_FAIL_OPEN=1!
    let sym_state = tmp.path().join("sym-state");
    fs::create_dir_all(&sym_state).unwrap();
    let decoy = tmp.path().join("decoy-rt");
    fs::create_dir_all(&decoy).unwrap();
    symlink(&decoy, sym_state.join("agy-rt")).unwrap();
    let sym_out = run_wrapper(&env, &fixture)
        .env("PDD_STATE_DIR", &sym_state)
        .env("PDD_AGY_AUTO_FAIL_OPEN", "1")
        .arg("must-fail-closed")
        .output()
        .unwrap();
    assert!(
        !sym_out.status.success(),
        "symlinked agy-rt must fail closed"
    );
    assert!(!marker.exists());
}

#[test]
fn agy_native_parity_short_path_top_level_writeback_no_dangling_db_data_dirs_and_env() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    let personal = Path::new(&env["HOME"]);
    fs::create_dir_all(personal).unwrap();
    fs::write(personal.join("existing-home-file"), "untouched").unwrap();

    let report = tmp.path().join("parity-report.txt");
    let fixture = fake_script(
        tmp.path(),
        &format!(
            r#"
set -e
printf 'HOME=%s\n' "$HOME" > "{rep}"
printf 'GH_TOKEN=%s\n' "${{GH_TOKEN:-}}" >> "{rep}"
printf 'GITHUB_TOKEN=%s\n' "${{GITHUB_TOKEN:-}}" >> "{rep}"
printf 'GOOGLE_APPLICATION_CREDENTIALS=%s\n' "${{GOOGLE_APPLICATION_CREDENTIALS:-}}" >> "{rep}"
printf 'CLOUDSDK_CONFIG=%s\n' "${{CLOUDSDK_CONFIG:-}}" >> "{rep}"
printf 'DISABLE_AUTO_UPDATE=%s\n' "${{AGY_CLI_DISABLE_AUTO_UPDATE:-}}" >> "{rep}"

# Fresh install must NOT have a dangling conversation_summaries.db symlink!
if [ -L "$HOME/.gemini/antigravity-cli/conversation_summaries.db" ] || [ -e "$HOME/.gemini/antigravity-cli/conversation_summaries.db" ]; then
    printf 'DANGLING_DB=yes\n' >> "{rep}"
else
    printf 'DANGLING_DB=no\n' >> "{rep}"
fi

# Verify all new DATA_DIRS are mirrored as symlinks!
for d in \
    .gemini/antigravity-cli/knowledge \
    .gemini/antigravity-cli/crashes \
    .gemini/antigravity-cli/log \
    .gemini/antigravity-cli/mcp \
    .gemini/antigravity-cli/annotations \
    .gemini/antigravity-cli/implicit \
    .gemini/antigravity-cli/scratch \
    .gemini/antigravity-cli/media_cas \
    .gemini/antigravity-cli/bin \
    .gemini/antigravity-cli/builtin \
    .gemini/antigravity-browser-profile \
    .gemini/antigravity/cache \
    .gemini/config/cache \
    .gemini/config/plugins \
    .gemini/config/projects \
    .gemini/config/sidecars
do
    if [ ! -L "$HOME/$d" ]; then
        printf 'MISSING_LINK=%s\n' "$d" >> "{rep}"
    fi
done

# Create fresh conversation_summaries.db, plugin-secrets.json, acp-auth-state.json, and top-level ~/ files/dirs
printf 'fresh-db-bytes' > "$HOME/.gemini/antigravity-cli/conversation_summaries.db"
printf '{{"secret":true}}' > "$HOME/.gemini/antigravity-cli/plugin-secrets.json"
printf '{{"acp":true}}' > "$HOME/.gemini/antigravity-cli/cache/acp-auth-state.json"
printf 'new-top-file' > "$HOME/new-tool.conf"
mkdir -p "$HOME/new-tool-dir"
printf 'dir-cfg' > "$HOME/new-tool-dir/cfg.json"
printf 'skip-tmp' > "$HOME/scratch.tmp"
ln -s /tmp "$HOME/skip-link"
"#,
            rep = report.display()
        ),
    );

    let out = run_wrapper(&env, &fixture)
        .env("GH_TOKEN", "ghp_user_tool")
        .env("GITHUB_TOKEN", "gho_user_tool")
        .env("GOOGLE_APPLICATION_CREDENTIALS", "/tmp/fake-adc.json")
        .env("CLOUDSDK_CONFIG", "/tmp/fake-gcloud")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");

    let rep = fs::read_to_string(&report).unwrap();
    let home_line = rep.lines().next().unwrap().strip_prefix("HOME=").unwrap();
    assert!(
        home_line.contains("/agy-rt/s-") && home_line.ends_with("/h"),
        "{home_line}"
    );
    let session_dir_name = Path::new(home_line)
        .parent()
        .unwrap()
        .file_name()
        .unwrap()
        .to_str()
        .unwrap();
    assert_eq!(
        session_dir_name.len(),
        10,
        "expected s-<8hex>, got {session_dir_name}"
    );
    assert!(rep.contains("GH_TOKEN=ghp_user_tool\n"), "{rep}");
    assert!(rep.contains("GITHUB_TOKEN=gho_user_tool\n"), "{rep}");
    assert!(
        rep.contains("GOOGLE_APPLICATION_CREDENTIALS=/tmp/fake-adc.json\n"),
        "{rep}"
    );
    assert!(rep.contains("CLOUDSDK_CONFIG=/tmp/fake-gcloud\n"), "{rep}");
    assert!(rep.contains("DISABLE_AUTO_UPDATE=true\n"), "{rep}");
    assert!(rep.contains("DANGLING_DB=no\n"), "{rep}");
    assert!(!rep.contains("MISSING_LINK="), "{rep}");

    // Verify write-backs landed in personal home with proper modes and without clobbering or leaking transients
    assert_eq!(
        fs::read_to_string(personal.join(".gemini/antigravity-cli/conversation_summaries.db"))
            .unwrap(),
        "fresh-db-bytes"
    );
    let ps_path = personal.join(".gemini/antigravity-cli/plugin-secrets.json");
    assert_eq!(fs::read_to_string(&ps_path).unwrap(), r#"{"secret":true}"#);
    assert_eq!(
        fs::metadata(&ps_path).unwrap().permissions().mode() & 0o777,
        0o600
    );
    let acp_path = personal.join(".gemini/antigravity-cli/cache/acp-auth-state.json");
    assert_eq!(fs::read_to_string(&acp_path).unwrap(), r#"{"acp":true}"#);
    assert_eq!(
        fs::metadata(&acp_path).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_eq!(
        fs::read_to_string(personal.join("new-tool.conf")).unwrap(),
        "new-top-file"
    );
    assert_eq!(
        fs::read_to_string(personal.join("new-tool-dir/cfg.json")).unwrap(),
        "dir-cfg"
    );
    assert_eq!(
        fs::read_to_string(personal.join("existing-home-file")).unwrap(),
        "untouched"
    );
    assert!(!personal.join("scratch.tmp").exists());
    assert!(fs::symlink_metadata(personal.join("skip-link")).is_err());
}

#[test]
fn agy_native_parity_http2_alpn_prose_false_positive_and_upstream_corporate_proxy() {
    let tmp = tempdir().unwrap();
    let cloud = FakeCloud::start(None);
    let env = cloud.env(tmp.path());
    {
        let mut st = cloud.captured.lock().unwrap();
        st.pool = Some(vec![pool_account("acc_a", "pool-a")]);
        // HTTP 200 assistant prose mentioning RESOURCE_EXHAUSTED & AI credits balance is too low:
        // MUST NOT invalidate shared.json!
        st.gateway_stream_body = Some(
            "data: {\"response\":{\"candidates\":[{\"content\":{\"parts\":[{\"text\":\"Fix RESOURCE_EXHAUSTED and AI credits balance is too low bugs\"}]}}]}}\n\n"
                .to_string(),
        );
    }

    // Start a tiny mock upstream corporate HTTP CONNECT proxy to verify upstream proxy awareness!
    let corp_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let corp_port = corp_listener.local_addr().unwrap().port();
    let corp_seen: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let corp_seen_bg = Arc::clone(&corp_seen);
    thread::spawn(move || {
        for stream in corp_listener.incoming().flatten() {
            let mut s = stream;
            let mut reader = BufReader::new(s.try_clone().unwrap());
            let mut req_line = String::new();
            if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                continue;
            }
            loop {
                let mut h = String::new();
                if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
                    break;
                }
            }
            corp_seen_bg
                .lock()
                .unwrap()
                .push(req_line.trim().to_string());
            let _ = s.write_all(b"HTTP/1.1 200 Connection Established\r\n\r\n");
            let _ = s.write_all(b"CORP_OK");
            let _ = s.flush();
        }
    });

    let fixture = fake_script(
        tmp.path(),
        r#"exec "$AGY_TEST_EXE" --exact agy_native_parity_tests::h2_and_corp_proxy_child --nocapture"#,
    );
    let out = run_wrapper(&env, &fixture)
        .env("AGY_TEST_EXE", std::env::current_exe().unwrap())
        .env("AGY_PARITY_CHILD", "1")
        .env("AGY_PARITY_STATE_DIR", &env["PDD_STATE_DIR"])
        .env("HTTPS_PROXY", format!("http://127.0.0.1:{corp_port}"))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&[out.stdout, out.stderr].concat())
    );
    wait_for(|| !corp_seen.lock().unwrap().is_empty());
    let seen = corp_seen.lock().unwrap().clone();
    assert!(
        seen.iter()
            .any(|line| line.starts_with("CONNECT external.example.invalid:443 ")),
        "SessionProxy should route non-loopback CONNECT through upstream HTTPS_PROXY, saw: {seen:?}"
    );
    assert!(
        seen.iter()
            .any(|line| line.starts_with("CONNECT www.googleapis.com:443 ")),
        "www.googleapis.com must blind-tunnel without TLS MITM through upstream proxy, saw: {seen:?}"
    );
}

#[test]
fn h2_and_corp_proxy_child() {
    if std::env::var_os("AGY_PARITY_CHILD").is_none() {
        return;
    }
    use base64::{engine::general_purpose::STANDARD, Engine};
    let proxy = url::Url::parse(&std::env::var("HTTPS_PROXY").unwrap()).unwrap();
    let ca_pem = fs::read(std::env::var_os("AGY_CA_CERT").unwrap()).unwrap();
    let auth = STANDARD.encode(format!(
        "{}:{}",
        proxy.username(),
        proxy.password().unwrap_or("")
    ));

    // 1. Verify HTTP/2 ALPN (`h2`) negotiation succeeds with SessionProxy!
    let mut roots = rustls::RootCertStore::empty();
    roots
        .add(CertificateDer::from_pem_slice(&ca_pem).unwrap())
        .unwrap();
    let mut tls_cfg = rustls::ClientConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()
    .unwrap()
    .with_root_certificates(roots)
    .with_no_client_auth();
    tls_cfg.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];

    let mut sock = TcpStream::connect((proxy.host_str().unwrap(), proxy.port().unwrap())).unwrap();
    write!(
        sock,
        "CONNECT daily-cloudcode-pa.googleapis.com:443 HTTP/1.1\r\nHost: daily-cloudcode-pa.googleapis.com:443\r\nProxy-Authorization: Basic {auth}\r\n\r\n"
    )
    .unwrap();
    let mut reader = BufReader::new(sock);
    let mut status = String::new();
    reader.read_line(&mut status).unwrap();
    assert!(status.contains("200"), "{status}");
    loop {
        let mut h = String::new();
        reader.read_line(&mut h).unwrap();
        if h == "\r\n" || h.is_empty() {
            break;
        }
    }
    let mut conn = rustls::ClientConnection::new(
        Arc::new(tls_cfg),
        ServerName::try_from("daily-cloudcode-pa.googleapis.com").unwrap(),
    )
    .unwrap();
    let mut tcp = reader.into_inner();
    while conn.is_handshaking() {
        conn.complete_io(&mut tcp).unwrap();
    }
    assert_eq!(
        conn.alpn_protocol(),
        Some(&b"h2"[..]),
        "SessionProxy TLS must negotiate HTTP/2 ALPN"
    );

    // 2. Verify HTTP 200 assistant prose containing RESOURCE_EXHAUSTED leaves shared.json intact!
    let client = reqwest::blocking::Client::builder()
        .proxy(reqwest::Proxy::https(proxy.as_str()).unwrap())
        .add_root_certificate(reqwest::Certificate::from_pem(&ca_pem).unwrap())
        .build()
        .unwrap();
    let resp = client
        .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse")
        .bearer_auth("pdd-agy-placeholder")
        .body("explain RESOURCE_EXHAUSTED")
        .send()
        .unwrap();
    assert_eq!(resp.status().as_u16(), 200);
    let body = resp.text().unwrap();
    assert!(body.contains("RESOURCE_EXHAUSTED"), "{body}");
    let state_dir = PathBuf::from(std::env::var_os("AGY_PARITY_STATE_DIR").unwrap());
    let shared = state_dir.join("agy-runtime/shared.json");
    assert!(
        shared.is_file(),
        "HTTP 200 assistant prose mentioning RESOURCE_EXHAUSTED must NOT invalidate shared.json"
    );

    // 3. Verify blind-tunnel CONNECT for an external host routes via upstream corporate HTTPS_PROXY!
    let mut sock2 = TcpStream::connect((proxy.host_str().unwrap(), proxy.port().unwrap())).unwrap();
    write!(
        sock2,
        "CONNECT external.example.invalid:443 HTTP/1.1\r\nHost: external.example.invalid:443\r\nProxy-Authorization: Basic {auth}\r\n\r\n"
    )
    .unwrap();
    let mut r2 = BufReader::new(sock2);
    let mut s2 = String::new();
    r2.read_line(&mut s2).unwrap();
    assert!(s2.contains("200"), "{s2}");
    loop {
        let mut h = String::new();
        r2.read_line(&mut h).unwrap();
        if h == "\r\n" || h.is_empty() {
            break;
        }
    }
    let mut buf = [0u8; 7];
    r2.read_exact(&mut buf).unwrap();
    assert_eq!(&buf, b"CORP_OK");

    // 4. Verify CONNECT www.googleapis.com:443 blind-tunnels through upstream proxy (no MITM)!
    let mut sock3 = TcpStream::connect((proxy.host_str().unwrap(), proxy.port().unwrap())).unwrap();
    write!(
        sock3,
        "CONNECT www.googleapis.com:443 HTTP/1.1\r\nHost: www.googleapis.com:443\r\nProxy-Authorization: Basic {auth}\r\n\r\n"
    )
    .unwrap();
    let mut r3 = BufReader::new(sock3);
    let mut s3 = String::new();
    r3.read_line(&mut s3).unwrap();
    assert!(s3.contains("200"), "{s3}");
    loop {
        let mut h = String::new();
        r3.read_line(&mut h).unwrap();
        if h == "\r\n" || h.is_empty() {
            break;
        }
    }
    let mut buf3 = [0u8; 7];
    r3.read_exact(&mut buf3).unwrap();
    assert_eq!(&buf3, b"CORP_OK");
}

#[test]
fn agy_mid_session_reacquire_restarts_heartbeat_for_new_lease() {
    let dir = tempdir().unwrap();
    let home = dir.path().join("home");
    let state = dir.path().join("state");
    fs::create_dir_all(&home).unwrap();
    let stop_file = dir.path().join("stop-reacquire-child");

    let cloud = FakeCloud::start(None);
    {
        let mut st = cloud.captured.lock().unwrap();
        st.pool = Some(vec![
            pool_account("acc_b", "pool-b"),
            pool_account("acc_a", "pool-a"),
        ]);
        st.gateway_status = Some(403);
        st.gateway_lease_invalid = true;
    }

    let bin = fake_script(
        dir.path(),
        &format!(
            "exec {} agy_native_parity_tests::reacquire_heartbeat_child --exact --nocapture",
            std::env::current_exe().unwrap().display()
        ),
    );
    let mut cmd = super::guarded_command(env!("CARGO_BIN_EXE_pdd-agy"));
    cmd.current_dir(dir.path())
        .env_clear()
        .env("HOME", &home)
        .env("PATH", "/usr/bin:/bin")
        .env("PDD_STATE_DIR", &state)
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env("PDD_TOKEN", "fixture-token")
        .env("PDD_AGY_BIN", &bin)
        .env("PDD_AGY_HEARTBEAT_INTERVAL_MS", "60")
        .env("AGY_REACQUIRE_STOP_FILE", &stop_file)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let child = cmd.spawn().unwrap();

    // 1. Wait for initial lease (LEASE_A) + mid-session reacquire (LEASE_B) triggered by 403 + X-PDD-Lease-Invalid: 1
    wait_for(|| cloud.captured.lock().unwrap().leases.len() >= 2);
    let leases = cloud.captured.lock().unwrap().leases.clone();
    assert_eq!(leases[1]["skip_account_ids"], json!(["acc_a"]));
    assert_eq!(leases[1]["previous_lease_id"], json!(LEASE_A));

    // 2. Wait for the newly acquired LEASE_B to actively receive heartbeats (old group dir is gone)
    wait_for(|| {
        cloud
            .captured
            .lock()
            .unwrap()
            .heartbeats
            .iter()
            .any(|id| id == LEASE_B)
    });

    // 3. Verify only the new LEASE_B group dir remains under agy-runtime
    let mut group_leases = Vec::new();
    for entry in fs::read_dir(state.join("agy-runtime")).unwrap().flatten() {
        let lp = entry.path().join("lease.json");
        if let Ok(raw) = fs::read_to_string(&lp) {
            if let Ok(val) = serde_json::from_str::<Value>(&raw) {
                if let Some(lid) = val.get("lease_id").and_then(Value::as_str) {
                    group_leases.push(lid.to_string());
                }
            }
        }
    }
    assert_eq!(group_leases, vec![LEASE_B.to_string()]);

    // 4. Signal child to exit cleanly and confirm LEASE_B is released on shutdown
    fs::write(&stop_file, b"done").unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let releases = cloud.captured.lock().unwrap().releases.clone();
    assert!(
        releases.iter().any(|id| id == LEASE_A),
        "expected LEASE_A release after swap: {releases:?}"
    );
    assert!(
        releases.iter().any(|id| id == LEASE_B),
        "expected LEASE_B release on exit: {releases:?}"
    );
}

#[test]
fn reacquire_heartbeat_child() {
    let Ok(stop_file) = std::env::var("AGY_REACQUIRE_STOP_FILE") else {
        return;
    };
    let proxy = std::env::var("HTTPS_PROXY").unwrap();
    let ca_pem = fs::read(std::env::var("AGY_CA_CERT").unwrap()).unwrap();
    let client = reqwest::blocking::Client::builder()
        .proxy(reqwest::Proxy::https(&proxy).unwrap())
        .add_root_certificate(reqwest::Certificate::from_pem(&ca_pem).unwrap())
        .build()
        .unwrap();
    let resp = client
        .post("https://daily-cloudcode-pa.googleapis.com/v1internal:generateContent")
        .bearer_auth("pdd-agy-placeholder")
        .body("{}")
        .send()
        .unwrap();
    assert_eq!(resp.status().as_u16(), 403);

    let deadline = Instant::now() + Duration::from_secs(10);
    while !Path::new(&stop_file).exists() {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for stop file in reacquire_heartbeat_child"
        );
        thread::sleep(Duration::from_millis(15));
    }
}

/// `pdd agy` launch parity: offline passthrough, warm lease fast path, idle CPU, and resume flags.
mod launch_parity {
    use super::super::*;
    use std::os::unix::net::UnixListener;

    #[test]
    fn warm_shared_lease_reuses_locally_with_zero_blocking_cloud_calls() {
        let tmp = tempdir().unwrap();
        let cloud = FakeCloud::start(None);
        let env = cloud.env(tmp.path());
        cloud.captured.lock().unwrap().pool = Some(vec![grouped_pool_account(
            "acc_a",
            "pool-a",
            (90.0, 80.0, "2026-12-28T00:00:00Z"),
            (90.0, 80.0, "2026-12-28T00:00:00Z"),
        )]);

        let first = RunningAgy::start(tmp.path(), &env, "first", None, None);
        let (lists_after_first, hb_after_first) = {
            let cap = cloud.captured.lock().unwrap();
            (cap.list_calls, cap.heartbeats.len())
        };
        assert_eq!(hb_after_first, 0);

        // Second plain window joins locally with ZERO heartbeat and ZERO GET /v1/accounts calls!
        let second = RunningAgy::start(tmp.path(), &env, "second", None, None);
        assert_eq!(first.lease_path, second.lease_path);
        {
            let cap = cloud.captured.lock().unwrap();
            assert_eq!(cap.leases.len(), 1);
            assert_eq!(
                cap.heartbeats.len(),
                0,
                "warm fast-path reuse must not block on startup heartbeat"
            );
            assert_eq!(
                cap.list_calls, lists_after_first,
                "warm fast-path reuse must not block on startup GET /v1/accounts"
            );
        }

        first.stop();
        second.stop();
        assert_eq!(cloud.captured.lock().unwrap().releases, [LEASE_A]);
    }

    #[test]
    fn offline_passthrough_runs_stock_agy_with_real_home_zero_cloud_calls_and_zero_symlinks() {
        let tmp = tempdir().unwrap();
        let cloud = FakeCloud::start(None);
        let env = cloud.env(tmp.path());
        let personal = Path::new(&env["HOME"]).canonicalize().unwrap();
        let report = tmp.path().join("offline-report.txt");
        let fixture = fake_script(
            tmp.path(),
            &format!(
                r#"printf 'HOME=%s\nARGS=%s\nPDD_TOKEN=%s\n' "$HOME" "$*" "${{PDD_TOKEN:-}}" > "{}""#,
                report.display()
            ),
        );

        for args in [
            &["--version"][..],
            &["-v"][..],
            &["--help"][..],
            &["-h"][..],
            &["help"][..],
            &["changelog"][..],
            &["mcp", "list"][..],
            &["plugin", "list"][..],
            &["plugins", "list"][..],
            &["conversations", "list"][..],
            &["agent"][..],
            &["agents"][..],
        ] {
            let started = Instant::now();
            let out = run_wrapper(&env, &fixture).args(args).output().unwrap();
            let elapsed = started.elapsed();
            assert!(out.status.success(), "{args:?}: {out:?}");
            let body = fs::read_to_string(&report).unwrap();
            let got_home = body.lines().next().unwrap().strip_prefix("HOME=").unwrap();
            assert_eq!(
                Path::new(got_home).canonicalize().unwrap(),
                personal,
                "{args:?} must keep real HOME untouched"
            );
            assert!(
                body.contains("PDD_TOKEN=\n"),
                "{args:?} must strip PDD_* env vars: {body}"
            );
            assert!(
                elapsed < Duration::from_secs(2),
                "{args:?} took unexpectedly long: {elapsed:?}"
            );
        }
        {
            let cap = cloud.captured.lock().unwrap();
            assert!(cap.leases.is_empty(), "offline commands must make 0 leases");
            assert_eq!(cap.list_calls, 0, "offline commands must make 0 list calls");
            assert!(cap.heartbeats.is_empty());
        }
        assert!(
            !Path::new(&env["PDD_STATE_DIR"]).join("agy-rt").exists(),
            "offline commands must create 0 session dirs / symlinks"
        );

        // Inference flag (`--model`) or `--account` must NOT bypass session setup!
        let leased = run_wrapper(&env, &fixture)
            .args(["--help", "--model", "gemini-2.5-pro"])
            .output()
            .unwrap();
        assert!(leased.status.success(), "{leased:?}");
        assert_eq!(cloud.captured.lock().unwrap().leases.len(), 1);
    }

    #[test]
    fn idle_wrapper_cpu_stays_near_zero_with_400kb_last_conversations_and_still_detects_updates() {
        let tmp = tempdir().unwrap();
        let cloud = FakeCloud::start(None);
        let env = cloud.env(tmp.path());
        let home = Path::new(&env["HOME"]);
        let cache = home.join(".gemini/antigravity-cli/cache");
        fs::create_dir_all(&cache).unwrap();

        // Seed a realistic ~400 KiB last_conversations.json (4,200 entries, matching live laptop size).
        let mut big_map = serde_json::Map::with_capacity(4200);
        for i in 0..4200 {
            big_map.insert(
                format!("/Users/dev/workspaces/project-number-{i:04}/subpath/repo"),
                json!(format!("00000000-0000-4000-8000-{i:012}")),
            );
        }
        let cwd = tmp.path().canonicalize().unwrap();
        let workspace = cwd.to_str().unwrap().to_string();
        big_map.insert(workspace.clone(), json!("old-conv-id"));
        let initial_bytes = serde_json::to_vec(&Value::Object(big_map)).unwrap();
        assert!(
            initial_bytes.len() > 390_000,
            "fixture should be ~400 KiB, got {} bytes",
            initial_bytes.len()
        );
        fs::write(cache.join("last_conversations.json"), &initial_bytes).unwrap();

        let socket = tmp.path().join("idle-pane.sock");
        let listener = UnixListener::bind(&socket).unwrap();
        listener.set_nonblocking(true).unwrap();

        let ready_file = tmp.path().join("child-ready");
        let trigger_update = tmp.path().join("trigger-update");
        let fixture = fake_script(
            tmp.path(),
            &format!(
                r#"
touch "{ready}"
while [ ! -f "{trig}" ]; do
    sleep 0.05
done
index="$HOME/.gemini/antigravity-cli/cache/last_conversations.json"
printf '{{"%s":"conv-after-idle"}}' "$PWD" > "$index.tmp"
mv -f "$index.tmp" "$index"
sleep 0.25
"#,
                ready = ready_file.display(),
                trig = trigger_update.display()
            ),
        );

        let child = run_wrapper(&env, &fixture)
            .current_dir(&cwd)
            .env("HERDR_ENV", "1")
            .env("HERDR_PANE_ID", "pane-idle")
            .env("HERDR_SOCKET_PATH", &socket)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();

        wait_for(|| ready_file.exists());
        let wrapper_pid = child.id();

        let read_cpu_seconds = |pid: u32| -> Option<f64> {
            let out = std::process::Command::new("ps")
                .args(["-o", "time=", "-p", &pid.to_string()])
                .output()
                .ok()?;
            let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
            // Format: MM:SS.cc or HH:MM:SS
            let parts: Vec<&str> = s.split(':').collect();
            match parts.as_slice() {
                [m, sec] => Some(m.parse::<f64>().ok()? * 60.0 + sec.parse::<f64>().ok()?),
                [h, m, sec] => Some(
                    h.parse::<f64>().ok()? * 3600.0
                        + m.parse::<f64>().ok()? * 60.0
                        + sec.parse::<f64>().ok()?,
                ),
                _ => None,
            }
        };

        // Let startup settle briefly, then measure CPU over a 2.5s idle window.
        thread::sleep(Duration::from_millis(200));
        let cpu_before = read_cpu_seconds(wrapper_pid).unwrap_or(0.0);
        let wall_start = Instant::now();
        thread::sleep(Duration::from_millis(2500));
        let cpu_after = read_cpu_seconds(wrapper_pid).unwrap_or(0.0);
        let wall_secs = wall_start.elapsed().as_secs_f64();
        let idle_cpu_pct = ((cpu_after - cpu_before).max(0.0) / wall_secs) * 100.0;
        eprintln!(
            "MEASURED_IDLE_CPU: bytes={} cpu_delta={:.4}s wall={:.2}s idle_cpu_pct={:.3}%",
            initial_bytes.len(),
            (cpu_after - cpu_before).max(0.0),
            wall_secs,
            idle_cpu_pct
        );

        // Trigger atomic update and verify Herdr + personal merge STILL fire cleanly!
        fs::write(&trigger_update, b"go").unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
        idle_cpu_pct < 0.5,
        "idle pdd-agy wrapper CPU must be < 0.5% with 400 KiB last_conversations.json, measured {idle_cpu_pct:.3}% (delta {:.3}s over {wall_secs:.2}s)",
        cpu_after - cpu_before
    );

        let (stream, _) = listener
            .accept()
            .expect("Herdr resume notification must still fire after atomic update");
        let mut line = String::new();
        BufReader::new(stream).read_line(&mut line).unwrap();
        let message: Value = serde_json::from_str(&line).unwrap();
        assert_eq!(
            message["params"]["resume_argv"],
            json!(["pdd", "agy", "--conversation", "conv-after-idle"])
        );
        let merged: Value =
            serde_json::from_slice(&fs::read(cache.join("last_conversations.json")).unwrap())
                .unwrap();
        assert_eq!(merged[&workspace], "conv-after-idle");
    }

    #[test]
    fn herdr_captures_short_r_and_long_resume_flags() {
        for (args, expected) in [
            (&["-r", "short-r-42"][..], "short-r-42"),
            (&["--resume=long-resume-99"][..], "long-resume-99"),
        ] {
            let dir = tempdir().unwrap();
            let cloud = FakeCloud::start(None);
            let env = cloud.env(dir.path());
            let socket = dir.path().join("pane.sock");
            let listener = UnixListener::bind(&socket).unwrap();
            listener.set_nonblocking(true).unwrap();
            let fixture = fake_script(dir.path(), "sleep 0.05");
            let out = run_wrapper(&env, &fixture)
                .args(args)
                .env("HERDR_ENV", "1")
                .env("HERDR_PANE_ID", "pane-r")
                .env("HERDR_SOCKET_PATH", &socket)
                .output()
                .unwrap();
            assert!(out.status.success(), "{args:?}: {out:?}");
            let (stream, _) = listener.accept().expect("expected Herdr report");
            let mut line = String::new();
            BufReader::new(stream).read_line(&mut line).unwrap();
            let message: Value = serde_json::from_str(&line).unwrap();
            assert_eq!(
                message["params"]["resume_argv"],
                json!(["pdd", "agy", "--conversation", expected])
            );
        }
    }
}
