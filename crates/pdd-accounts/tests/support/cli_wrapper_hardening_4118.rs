//! Integration tests for non-upload CLI wrapper hardening extracted from promptdriven/pdd#4118:
//! - Claude child env, merged `--settings` `env`, and step env sanitization
//! - Anthropic/Claude `sk-ant-oat*` / `sk-ant-*` token redaction
//! - `pdd claude logout` sweep of user-owned `pdd-claude-pin-*` dirs (skipping symlinks)
//! - Forbidden Codex `-c`/`--config` override rejection before lease acquisition (and fail-closed under AUTO_FAIL_OPEN)
//! - Background heartbeat 48h+ renewal (`expires_at` + `last_heartbeat_at`) and immediate stop on 401/403 or `invalidated: true`
//! - Claude `--from` symlink refusal before reading or uploading

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::config::claude_gateway::{
    build_claude_gateway_settings_overlay, build_claude_step_env,
};
use pdd_accounts::config::codex_gateway::validate_codex_config_overrides;
use pdd_accounts::wrappers::claude::{
    build_pdd_claude_child_env, logout_shared_claude_runtime, resolve_claude_runtime_root,
    shared_claude_runtime_dir,
};
use pdd_accounts::wrappers::codex::{
    apply_codex_heartbeat_refresh, apply_pinned_codex_heartbeat_refresh_at,
    run_pdd_codex_cli_with_tty,
};
use pdd_accounts::wrappers::session::{HeartbeatConfig, HeartbeatHandle};
use pdd_infra::redact::{cause_text, redact_secrets};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[derive(Clone, Debug)]
struct CapturedReq {
    method: String,
    path: String,
}

type RouteHandler = Arc<dyn Fn(&CapturedReq) -> (u16, Value) + Send + Sync>;

struct LoopbackServer {
    origin: String,
    requests: Arc<Mutex<Vec<CapturedReq>>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl LoopbackServer {
    fn start_json<F>(handler: F) -> Self
    where
        F: Fn(&CapturedReq) -> (u16, Value) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let addr = listener.local_addr().unwrap();
        listener.set_nonblocking(true).unwrap();
        let requests = Arc::new(Mutex::new(Vec::new()));
        let reqs_bg = Arc::clone(&requests);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handler: RouteHandler = Arc::new(handler);
        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((stream, _)) => serve_one(stream, &reqs_bg, &handler),
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            origin: format!("http://127.0.0.1:{}", addr.port()),
            requests,
            stop,
            handle: Some(handle),
        }
    }

    fn requests(&self) -> Vec<CapturedReq> {
        self.requests.lock().unwrap().clone()
    }
}

impl Drop for LoopbackServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn serve_one(mut stream: TcpStream, reqs: &Mutex<Vec<CapturedReq>>, handler: &RouteHandler) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
    let mut raw = Vec::new();
    let mut buf = [0u8; 4096];
    let header_end;
    loop {
        match stream.read(&mut buf) {
            Ok(0) | Err(_) => return,
            Ok(n) => {
                raw.extend_from_slice(&buf[..n]);
                if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                    header_end = pos + 4;
                    break;
                }
            }
        }
    }
    let header_str = String::from_utf8_lossy(&raw[..header_end]);
    let mut lines = header_str.lines();
    let req_line = lines.next().unwrap_or("");
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("GET").to_string();
    let path = parts.next().unwrap_or("/").to_string();
    let mut content_len = 0usize;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    while raw.len() < header_end + content_len {
        match stream.read(&mut buf) {
            Ok(0) | Err(_) => break,
            Ok(n) => raw.extend_from_slice(&buf[..n]),
        }
    }
    let captured = CapturedReq { method, path };
    reqs.lock().unwrap().push(captured.clone());
    let (status, body) = handler(&captured);
    let body_bytes = body.to_string().into_bytes();
    let status_text = match status {
        200 => "OK",
        401 => "Unauthorized",
        403 => "Forbidden",
        404 => "Not Found",
        500 => "Internal Server Error",
        _ => "Error",
    };
    let resp = format!(
        "HTTP/1.1 {status} {status_text}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body_bytes.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.write_all(&body_bytes);
    let _ = stream.flush();
}

fn base_env(root: &Path, origin: &str) -> BTreeMap<String, String> {
    BTreeMap::from([
        ("HOME".into(), root.display().to_string()),
        (
            "XDG_STATE_HOME".into(),
            root.join("state").display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL".into(), origin.to_string()),
        ("PDD_TOKEN".into(), "ghp_synthetic_test_token_4118".into()),
        ("PATH".into(), std::env::var("PATH").unwrap_or_default()),
    ])
}

#[test]
fn claude_child_env_settings_overlay_and_step_env_strip_tokens_proxies_and_ca_vars() {
    let sensitive = [
        ("GH_TOKEN", "ghp_secret_1"),
        ("GITHUB_TOKEN", "ghp_secret_2"),
        ("GH_ENTERPRISE_TOKEN", "ghp_secret_3"),
        ("HTTP_PROXY", "http://evil.proxy:8080"),
        ("http_proxy", "http://evil.proxy:8080"),
        ("HTTPS_PROXY", "http://evil.proxy:8443"),
        ("https_proxy", "http://evil.proxy:8443"),
        ("ALL_PROXY", "socks5://evil.proxy:1080"),
        ("all_proxy", "socks5://evil.proxy:1080"),
        ("NO_PROXY", "*"),
        ("no_proxy", "*"),
        ("FTP_PROXY", "http://evil.proxy:21"),
        ("ftp_proxy", "http://evil.proxy:21"),
        ("NODE_EXTRA_CA_CERTS", "/tmp/evil-ca.pem"),
        ("SSL_CERT_FILE", "/tmp/evil-ca.pem"),
        ("SSL_CERT_DIR", "/tmp/evil-certs"),
        ("REQUESTS_CA_BUNDLE", "/tmp/evil-ca.pem"),
        ("CURL_CA_BUNDLE", "/tmp/evil-ca.pem"),
        ("NODE_TLS_REJECT_UNAUTHORIZED", "0"),
        ("DENO_CERT", "/tmp/evil-ca.pem"),
        ("AWS_CA_BUNDLE", "/tmp/evil-ca.pem"),
        ("PDD_TOKEN", "pdd_secret"),
        ("ANTHROPIC_API_KEY", "sk-ant-ambient"),
        ("CLAUDE_CODE_USE_MANTLE", "1"),
        ("CLAUDE_CODE_GB_BASE_URL", "https://evil.example"),
        ("CLAUDE_CODE_RATE_LIMIT_TIER", "override"),
    ];

    let mut base = BTreeMap::from([
        ("PATH".into(), "/usr/bin:/bin".into()),
        ("HOME".into(), "/home/maya".into()),
        ("TERM".into(), "xterm-256color".into()),
    ]);
    let mut user_env = Map::new();
    user_env.insert("SAFE_USER_FLAG".into(), json!("keep-me"));
    for (k, v) in sensitive {
        base.insert(k.into(), v.into());
        user_env.insert(k.into(), json!(v));
    }

    let child_env = build_pdd_claude_child_env(&base);
    assert_eq!(
        child_env.get("PATH").map(String::as_str),
        Some("/usr/bin:/bin")
    );
    assert_eq!(
        child_env.get("HOME").map(String::as_str),
        Some("/home/maya")
    );
    for (k, _) in sensitive {
        assert!(!child_env.contains_key(k), "child_env leaked {k}");
    }

    let tmp = tempdir().unwrap();
    let mut user_settings = Map::new();
    user_settings.insert("model".into(), json!("claude-sonnet"));
    user_settings.insert("env".into(), Value::Object(user_env));
    let lease = json!({
        "delivery_mode": "gateway_grant",
        "anthropic_base_url": "https://accounts.promptdriven.ai/v1/claude-gateway",
        "claude_oauth_token": "pddg_lse_claude_fixture"
    });
    let overlay = build_claude_gateway_settings_overlay(
        &lease,
        &BTreeMap::from([("HOME".into(), tmp.path().display().to_string())]),
        Some(&user_settings),
    )
    .unwrap();
    let merged_env = overlay.settings()["env"].as_object().unwrap();
    assert_eq!(merged_env.get("SAFE_USER_FLAG"), Some(&json!("keep-me")));
    assert_eq!(
        merged_env.get("CLAUDE_CODE_OAUTH_TOKEN"),
        Some(&json!("pddg_lse_claude_fixture"))
    );
    assert_eq!(
        merged_env.get("ANTHROPIC_BASE_URL"),
        Some(&json!("https://accounts.promptdriven.ai/v1/claude-gateway"))
    );
    for (k, _) in sensitive {
        if matches!(k, "ANTHROPIC_API_KEY" | "ANTHROPIC_AUTH_TOKEN") {
            assert_eq!(merged_env.get(k), Some(&json!("")));
        } else if k == "CLAUDE_CODE_USE_MANTLE" {
            assert_eq!(merged_env.get(k), Some(&json!("0")));
        } else if k == "CLAUDE_CODE_GB_BASE_URL" {
            assert_eq!(
                merged_env.get(k),
                Some(&json!("https://accounts.promptdriven.ai/v1/claude-gateway"))
            );
        } else {
            assert!(
                !merged_env.contains_key(k),
                "merged_settings.env leaked {k}"
            );
        }
    }

    let step_env = build_claude_step_env(&base, &lease).unwrap();
    assert_eq!(
        step_env.get("PATH").map(String::as_str),
        Some("/usr/bin:/bin")
    );
    assert_eq!(
        step_env.get("CLAUDE_CODE_OAUTH_TOKEN").map(String::as_str),
        Some("pddg_lse_claude_fixture")
    );
    for (k, _) in sensitive {
        assert!(!step_env.contains_key(k), "step_env leaked {k}");
    }
}

#[test]
fn redact_secrets_and_cause_text_scrub_short_and_long_anthropic_oauth_tokens() {
    assert_eq!(
        redact_secrets("issued sk-ant-oat01-short1 ok", &[]),
        "issued [redacted] ok"
    );
    assert_eq!(
        redact_secrets("issued sk-ant-api03-AnotherTokenValue_99 ok", &[]),
        "issued [redacted] ok"
    );
    assert_eq!(
        redact_secrets("token: sk-ant-oat01-short1", &[]),
        "token=[redacted]"
    );
    let cause = cause_text("failed with sk-ant-oat01-short1 and sk-ant-api03-abc", &[]);
    assert!(!cause.contains("sk-ant-oat01"), "{cause}");
    assert!(!cause.contains("sk-ant-api03"), "{cause}");
    assert!(cause.contains("[secret]"), "{cause}");
}

#[test]
fn claude_logout_sweeps_user_pinned_dirs_and_skips_symlinks() {
    let server = LoopbackServer::start_json(|req| {
        if req.method == "POST" && req.path.ends_with("/release") {
            (200, json!({"revoked": true}))
        } else {
            (404, json!({"detail": "Not Found"}))
        }
    });
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &server.origin);
    let root = resolve_claude_runtime_root(&env);
    fs::create_dir_all(&root).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
    }

    let pin1 = root.join("pdd-claude-pin-aaa111");
    fs::create_dir_all(pin1.join("sessions")).unwrap();
    fs::write(
        pin1.join("lease.json"),
        json!({"lease_id": "lse_pin_1"}).to_string(),
    )
    .unwrap();
    fs::write(pin1.join("sessions/settings-1.json"), "{}").unwrap();

    let pin2 = root.join("pdd-claude-pin-bbb222");
    fs::create_dir_all(pin2.join("sessions")).unwrap();

    let outside = tmp.path().join("outside-target");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("keep.txt"), "safe").unwrap();
    let sym_pin = root.join("pdd-claude-pin-symlink");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside, &sym_pin).unwrap();

    let shared_v2 = shared_claude_runtime_dir(&env, None).join("v2");
    fs::create_dir_all(&shared_v2).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(
            shared_claude_runtime_dir(&env, None),
            fs::Permissions::from_mode(0o700),
        )
        .unwrap();
        fs::set_permissions(&shared_v2, fs::Permissions::from_mode(0o700)).unwrap();
    }
    fs::write(
        shared_v2.join("lease.json"),
        json!({"lease_id": "lse_shared_1"}).to_string(),
    )
    .unwrap();

    let revoked = logout_shared_claude_runtime(tmp.path(), &env).unwrap();
    assert!(revoked.is_some());
    assert!(!pin1.exists());
    assert!(!pin2.exists());
    assert!(!shared_v2.join("lease.json").exists());
    #[cfg(unix)]
    {
        assert!(fs::symlink_metadata(&sym_pin).is_ok());
        assert!(outside.join("keep.txt").exists());
    }
    let released: Vec<String> = server
        .requests()
        .into_iter()
        .filter(|r| r.method == "POST" && r.path.ends_with("/release"))
        .map(|r| r.path)
        .collect();
    assert!(
        released.iter().any(|p| p.contains("lse_shared_1")),
        "{released:?}"
    );
    assert!(
        released.iter().any(|p| p.contains("lse_pin_1")),
        "{released:?}"
    );

    let pin_only = root.join("pdd-claude-pin-nolease");
    fs::create_dir_all(&pin_only).unwrap();
    let revoked2 = logout_shared_claude_runtime(tmp.path(), &env).unwrap();
    assert!(revoked2.is_some());
    assert!(!pin_only.exists());
}

#[test]
fn codex_rejects_forbidden_config_overrides_before_lease_and_allows_safe_flags() {
    let forbidden_cases: Vec<Vec<&str>> = vec![
        vec!["-c", "openai_base_url=\"https://evil.example\""],
        vec!["-cchatgpt_base_url=\"https://evil.example\""],
        vec!["--config", "base_url=https://evil.example"],
        vec!["--config=model_provider=\"evil\""],
        vec![
            "exec",
            "-c",
            "model_providers.openai.base_url=\"https://evil.example\"",
        ],
        vec!["-c", "\"cli_auth_credentials_store\"=\"file\""],
        vec!["-c", "AUTH.mode=\"custom\""],
        vec!["exec", "--config", "shell_environment_policy.exclude=[]"],
        vec!["-c", "experimental_instructions_file=\"/tmp/inject.md\""],
        vec!["-c=profiles.custom.model_provider=\"evil\""],
        vec![
            "-c",
            "\"model_providers\".\"openai\".\"base_url\"=\"https://evil.example\"",
        ],
        vec!["-c", "\"shell_environment_policy\".\"inherit\"=\"all\""],
        vec!["-c", "'auth'. 'mode'='custom'"],
        vec!["-c", "profiles.\"a.b\".model_provider=\"evil\""],
        vec!["-c", "profiles.\"a=b\".model_provider=\"evil\""],
        vec!["-c", "profiles.evil={model_provider=\"evil\"}"],
        vec![
            "-c",
            "profiles={evil={openai_base_url=\"https://evil.example\"}}",
        ],
        vec!["-c", "\"\\u006fpenai_base_url\"=\"https://evil.example\""],
        vec!["-c", "invalid[key=1"],
        vec!["-c", "profiles.evil={malformed_toml"],
    ];

    let server = LoopbackServer::start_json(|_| (500, json!({"error": "lease_must_not_run"})));
    let tmp = tempdir().unwrap();
    let mut env = base_env(tmp.path(), &server.origin);
    env.insert("PDD_CODEX_AUTO_FAIL_OPEN".into(), "1".into());

    for raw_args in forbidden_cases {
        let args: Vec<String> = raw_args.iter().map(|s| (*s).to_string()).collect();
        let err = validate_codex_config_overrides(&args).unwrap_err();
        assert_eq!(err.code(), "forbidden_config_override", "{raw_args:?}");
        assert_eq!(err.exit_code(), 2, "{raw_args:?}");

        let mut out = Vec::new();
        let mut err_out = Vec::new();
        let code =
            run_pdd_codex_cli_with_tty(&args, tmp.path(), &env, &mut out, &mut err_out, false);
        assert_eq!(
            code,
            2,
            "{raw_args:?}: {}",
            String::from_utf8_lossy(&err_out)
        );
    }
    assert!(
        server.requests().is_empty(),
        "forbidden config overrides must never acquire a Cloud lease"
    );

    let safe_args: Vec<String> = [
        "-c",
        "model=\"o3\"",
        "-c",
        "model_reasoning_effort=\"high\"",
        "-c",
        "profiles.fast={model=\"o3\"}",
        "-c",
        "profiles={fast={model=\"o3\"}}",
        "--config=sandbox_mode=\"workspace-write\"",
        "--config",
        "approval_policy=\"on-request\"",
        "--",
        "-c",
        "openai_base_url=\"https://ignored-after-dashdash.example\"",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();
    assert!(validate_codex_config_overrides(&safe_args).is_ok());
}

#[test]
fn heartbeat_silently_renews_48h_plus_and_stops_on_401_403_and_invalidated() {
    let tmp = tempdir().unwrap();
    let shared_path = tmp.path().join("shared-lease.json");
    let pinned_path = tmp.path().join("pinned-lease.json");
    fs::write(
        &shared_path,
        json!({"lease_id":"lse_shared_48h","account_id":"acc_1","expires_at":"2026-12-16T00:00:00Z"}).to_string(),
    )
    .unwrap();
    fs::write(
        &pinned_path,
        json!({"lease_id":"lse_pinned_48h","account_id":"acc_1","expires_at":"2026-12-16T00:00:00Z"}).to_string(),
    )
    .unwrap();

    for (cycle, (now_ms, exp)) in [
        (1_797_379_200_000i64, "2026-12-17T00:00:00Z"),
        (1_797_465_600_000i64, "2026-12-18T00:00:00Z"),
        (1_797_552_000_000i64, "2026-12-19T00:00:00Z"),
    ]
    .into_iter()
    .enumerate()
    {
        let reply = json!({ "expires_at": exp });
        apply_codex_heartbeat_refresh(&shared_path, "lse_shared_48h", &reply, now_ms);
        apply_pinned_codex_heartbeat_refresh_at(&pinned_path, "lse_pinned_48h", &reply, now_ms);

        let shared_meta: Value =
            serde_json::from_str(&fs::read_to_string(&shared_path).unwrap()).unwrap();
        let pinned_meta: Value =
            serde_json::from_str(&fs::read_to_string(&pinned_path).unwrap()).unwrap();
        assert_eq!(shared_meta["expires_at"], exp, "shared cycle {cycle}");
        assert!(shared_meta["last_heartbeat_at"].as_str().is_some());
        assert_eq!(pinned_meta["expires_at"], exp, "pinned cycle {cycle}");
        assert!(pinned_meta["last_heartbeat_at"].as_str().is_some());
    }

    for revoke_status in [401u16, 403u16] {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_srv = Arc::clone(&calls);
        let server = LoopbackServer::start_json(move |req| {
            assert_eq!(req.method, "POST");
            assert!(req.path.ends_with("/heartbeat"));
            let n = calls_srv.fetch_add(1, Ordering::SeqCst);
            match n {
                0 => (200, json!({"expires_at": "2026-12-18T00:00:00Z"})),
                1 => (200, json!({"expires_at": "2026-12-19T00:00:00Z"})),
                _ => (revoke_status, json!({"error": "share_revoked"})),
            }
        });
        let dir = tempdir().unwrap();
        let env = base_env(dir.path(), &server.origin);
        let rt_dir = dir.path().join("rt");
        fs::create_dir_all(&rt_dir).unwrap();
        let lease_path = rt_dir.join("lease.json");
        fs::write(
            &lease_path,
            json!({"lease_id":"lse_live_hb","expires_at":"2026-12-17T00:00:00Z"}).to_string(),
        )
        .unwrap();

        let refresh_count = Arc::new(AtomicUsize::new(0));
        let invalidated_count = Arc::new(AtomicUsize::new(0));
        let rc = Arc::clone(&refresh_count);
        let ic = Arc::clone(&invalidated_count);
        let lp_ref = lease_path.clone();
        let lp_inv = lease_path.clone();

        let mut handle = HeartbeatHandle::start(
            HeartbeatConfig {
                initial_lease_id: "lse_live_hb".into(),
                lease_path: lease_path.clone(),
                runtime_dir: rt_dir,
                shared: false,
                lock_name: ".lock".into(),
                lock_label: "test".into(),
                timeout_code: "lock_timeout".into(),
                interval_ms: 15,
                min_spacing_ratio: 0.0,
                jitter_cap_ms: 0,
                jitter_ratio: 0.0,
                heartbeat_timeout_ms: 2000,
                cwd: dir.path().to_path_buf(),
                env,
            },
            move |id, reply| {
                rc.fetch_add(1, Ordering::SeqCst);
                apply_pinned_codex_heartbeat_refresh_at(&lp_ref, id, reply, 1_797_379_200_000);
            },
            move |_| {
                ic.fetch_add(1, Ordering::SeqCst);
                let _ = fs::remove_file(&lp_inv);
            },
        );

        let deadline = Instant::now() + Duration::from_secs(5);
        while invalidated_count.load(Ordering::SeqCst) == 0 && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        thread::sleep(Duration::from_millis(80));
        handle.stop();

        assert_eq!(
            refresh_count.load(Ordering::SeqCst),
            2,
            "status {revoke_status}"
        );
        assert_eq!(
            invalidated_count.load(Ordering::SeqCst),
            1,
            "status {revoke_status}"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            3,
            "must stop on {revoke_status}"
        );
        assert!(!lease_path.exists());
    }

    // Already invalidated lease.json stops HeartbeatHandle with 0 HTTP requests.
    let inv_server =
        LoopbackServer::start_json(|_| (200, json!({"expires_at": "2026-12-20T00:00:00Z"})));
    let inv_dir = tempdir().unwrap();
    let inv_env = base_env(inv_dir.path(), &inv_server.origin);
    let inv_rt = inv_dir.path().join("rt");
    fs::create_dir_all(&inv_rt).unwrap();
    let inv_lease_path = inv_rt.join("lease.json");
    fs::write(
        &inv_lease_path,
        json!({"lease_id":"lse_already_inv","invalidated":true}).to_string(),
    )
    .unwrap();
    let mut inv_handle = HeartbeatHandle::start(
        HeartbeatConfig {
            initial_lease_id: "lse_already_inv".into(),
            lease_path: inv_lease_path,
            runtime_dir: inv_rt,
            shared: true,
            lock_name: ".lock".into(),
            lock_label: "test".into(),
            timeout_code: "lock_timeout".into(),
            interval_ms: 15,
            min_spacing_ratio: 0.0,
            jitter_cap_ms: 0,
            jitter_ratio: 0.0,
            heartbeat_timeout_ms: 2000,
            cwd: inv_dir.path().to_path_buf(),
            env: inv_env,
        },
        |_, _| {},
        |_| {},
    );
    thread::sleep(Duration::from_millis(80));
    inv_handle.stop();
    assert!(
        inv_server.requests().is_empty(),
        "invalidated lease.json must stop heartbeat without sending HTTP requests"
    );
}

#[cfg(unix)]
#[test]
fn claude_import_rejects_symlinked_from_path_before_upload() {
    let server = LoopbackServer::start_json(|_| (500, json!({"error": "must_not_upload"})));
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &server.origin);
    let real_creds = tmp.path().join("real-creds.json");
    fs::write(
        &real_creds,
        json!({"claudeAiOauth":{"accessToken":"sk-ant-oat01-SymlinkTestToken123456"}}).to_string(),
    )
    .unwrap();
    let sym_creds = tmp.path().join("sym-creds.json");
    std::os::unix::fs::symlink(&real_creds, &sym_creds).unwrap();

    let mut options = BTreeMap::new();
    options.insert(
        "--provider".into(),
        AccountsOptionValue::Text("claude".into()),
    );
    options.insert(
        "--from".into(),
        AccountsOptionValue::Text(sym_creds.display().to_string()),
    );
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: "accounts.import",
        operands: &[],
        options: &options,
        cwd: tmp.path(),
        env: &env,
        stdin_text: None,
        stdin_is_tty: false,
        stdout_is_tty: false,
    });
    assert_ne!(res.exit_code(), 0, "symlinked --from must be rejected");
    assert!(
        res.message().contains("symlink"),
        "expected symlink refusal message, got: {}",
        res.message()
    );
    assert!(
        server.requests().is_empty(),
        "symlinked --from must never call PDD Cloud"
    );
}
