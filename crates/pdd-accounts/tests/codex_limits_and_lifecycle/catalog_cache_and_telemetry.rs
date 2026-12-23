//! End-to-end integration and property tests for #4290:
//! - Loopback Codex catalog proxy (`/codex/models`, safe `/ps/plugins/installed`)
//! - Cross-process disk cache reuse, conditional `If-None-Match` -> `304` -> `200`, LRU & purge epochs
//! - Signed URL / secret hygiene, plugin mutation purge, `401`/`403` purge, local spoofing `403`
//! - Refreshed `0600` `auth.json` grant acceptance vs sibling `lease.json` rotation passthrough
//! - `NO_PROXY`/`no_proxy` loopback protection, `PDD_CODEX_CATALOG_CACHE=0` bypass, unsafe cache dir fail-open
//! - `PDD_CODEX_ANALYTICS` precedence (`CLI -c` > env > `config.toml` > native default) without faking telemetry

use pdd_accounts::codex_proxy::{
    apply_codex_catalog_response, codex_cache_dir_path, ensure_loopback_no_proxy,
    has_secret_content, has_signed_download_urls, plan_codex_catalog_request,
    purge_codex_catalog_cache_for_account, resolve_codex_analytics_flag,
    ApplyCodexCatalogResponseInput, CachedCatalogMeta, CodexCatalogProxy, CodexCatalogProxyConfig,
    PlanCodexCatalogRequestInput, MAX_CACHE_ENTRIES,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc, Mutex,
};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct RecordedGatewayReq {
    method: String,
    path: String,
    if_none_match: Option<String>,
    authorization: Option<String>,
}

struct MockCatalogCloudState {
    accounts: Vec<Value>,
    active_idx: usize,
    next_lease: usize,
    gateway_reqs: Vec<RecordedGatewayReq>,
    models_etag: String,
    plugins_etag: String,
    return_signed_plugin_body: bool,
    return_secret_model_body: bool,
    force_gateway_401: bool,
    analytics_status: u16,
}

struct MockCatalogCloud {
    origin: String,
    state: Arc<Mutex<MockCatalogCloudState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCatalogCloud {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        listener.set_nonblocking(true).unwrap();
        let origin = format!("http://127.0.0.1:{port}");
        let state = Arc::new(Mutex::new(MockCatalogCloudState {
            accounts,
            active_idx: 0,
            next_lease: 1,
            gateway_reqs: Vec::new(),
            models_etag: "W/\"models-etag-v1\"".to_string(),
            plugins_etag: "W/\"plugins-etag-v1\"".to_string(),
            return_signed_plugin_body: false,
            return_secret_model_body: false,
            force_gateway_401: false,
            analytics_status: 202,
        }));
        let stop = Arc::new(AtomicBool::new(false));
        let st_c = Arc::clone(&state);
        let stop_c = Arc::clone(&stop);
        let origin_c = origin.clone();
        let handle = thread::spawn(move || {
            while !stop_c.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
                        handle_mock_http(&mut stream, &st_c, &origin_c);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            origin,
            state,
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for MockCatalogCloud {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn handle_mock_http(
    stream: &mut TcpStream,
    st_lock: &Arc<Mutex<MockCatalogCloudState>>,
    origin: &str,
) {
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut first_line = String::new();
    if reader.read_line(&mut first_line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = first_line.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0].to_string();
    let full_path = parts[1].to_string();
    let mut content_len = 0usize;
    let mut if_none_match = None;
    let mut authorization = None;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse().unwrap_or(0);
            } else if k.eq_ignore_ascii_case("if-none-match") {
                if_none_match = Some(v.trim().to_string());
            } else if k.eq_ignore_ascii_case("authorization") {
                authorization = Some(v.trim().to_string());
            }
        }
    }
    let mut body = vec![0u8; content_len];
    if content_len > 0 {
        let _ = reader.read_exact(&mut body);
    }

    let (status, extra_headers, resp_body) = {
        let mut st = st_lock.lock().unwrap();
        let path_only = full_path.split('?').next().unwrap_or(&full_path);
        if method == "POST" && path_only == "/v1/accounts/lease" {
            let parsed_req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
            let pref = parsed_req
                .get("preferred_label")
                .and_then(Value::as_str)
                .map(String::from);
            let acc = if let Some(ref lbl) = pref {
                st.accounts
                    .iter()
                    .find(|a| a.get("label").and_then(Value::as_str) == Some(lbl.as_str()))
                    .cloned()
            } else {
                st.accounts.get(st.active_idx).cloned()
            }
            .unwrap_or_else(|| st.accounts[0].clone());
            let lid = format!("lse_{}", st.next_lease);
            st.next_lease += 1;
            let lbl = acc.get("label").and_then(Value::as_str).unwrap_or("seat");
            let plan = acc
                .get("plan_type")
                .and_then(Value::as_str)
                .unwrap_or("pro");
            let resp = json!({
                "state": "leased",
                "account": acc,
                "lease": {
                    "lease_id": lid,
                    "delivery_mode": "gateway_grant",
                    "codex_gateway_token": format!("pddg_{lid}_{lbl}_tok"),
                    "codex_gateway_url": format!("{origin}/v1/codex-gateway/{lid}"),
                    "codex_backend_api_url": format!("{origin}/v1/codex-gateway/backend-api"),
                    "expires_at": "2030-01-01T23:59:59.000Z",
                    "auto_rotate": pref.is_none(),
                    "plan_type": plan,
                }
            });
            (
                200u16,
                vec![("Content-Type", "application/json".to_string())],
                resp.to_string(),
            )
        } else if method == "POST"
            && path_only.starts_with("/v1/accounts/leases/")
            && path_only.ends_with("/release")
        {
            (
                200,
                vec![("Content-Type", "application/json".to_string())],
                r#"{"released":true}"#.to_string(),
            )
        } else if path_only.starts_with("/v1/codex-gateway/") {
            st.gateway_reqs.push(RecordedGatewayReq {
                method: method.clone(),
                path: full_path.clone(),
                if_none_match: if_none_match.clone(),
                authorization: authorization.clone(),
            });
            if st.force_gateway_401 {
                (
                    401,
                    vec![("Content-Type", "application/json".to_string())],
                    r#"{"error":"unauthorized"}"#.to_string(),
                )
            } else if path_only.ends_with("/codex/models") {
                if if_none_match.as_deref() == Some(st.models_etag.as_str()) {
                    (304, vec![("ETag", st.models_etag.clone())], String::new())
                } else if st.return_secret_model_body {
                    (
                        200,
                        vec![
                            ("Content-Type", "application/json".to_string()),
                            ("ETag", st.models_etag.clone()),
                        ],
                        json!({"models":[{"slug":"gpt-5","access_token":"secret_should_not_cache"}]}).to_string(),
                    )
                } else {
                    (
                        200,
                        vec![
                            ("Content-Type", "application/json".to_string()),
                            ("ETag", st.models_etag.clone()),
                            ("X-Models-Etag", st.models_etag.clone()),
                        ],
                        json!({"models":[{"slug":"gpt-5.4","seat": st.active_idx}]}).to_string(),
                    )
                }
            } else if path_only.ends_with("/ps/plugins/installed") {
                if if_none_match.as_deref() == Some(st.plugins_etag.as_str()) {
                    (304, vec![("ETag", st.plugins_etag.clone())], String::new())
                } else if st.return_signed_plugin_body {
                    (
                        200,
                        vec![
                            ("Content-Type", "application/json".to_string()),
                            ("ETag", st.plugins_etag.clone()),
                        ],
                        json!({"plugins":[{"id":"p1","downloadUrl":"https://s3.example.invalid/a.tgz?X-Amz-Signature=deadbeef"}]}).to_string(),
                    )
                } else {
                    (
                        200,
                        vec![
                            ("Content-Type", "application/json".to_string()),
                            ("ETag", st.plugins_etag.clone()),
                        ],
                        json!({"plugins":[{"id":"p1","name":"Safe Plugin"}]}).to_string(),
                    )
                }
            } else if path_only.contains("/ps/plugins/") && method != "GET" {
                (
                    200,
                    vec![("Content-Type", "application/json".to_string())],
                    r#"{"ok":true}"#.to_string(),
                )
            } else if path_only.ends_with("/codex/analytics-events/events") {
                (
                    st.analytics_status,
                    vec![("Content-Type", "application/json".to_string())],
                    r#"{"accepted":true}"#.to_string(),
                )
            } else {
                (
                    200,
                    vec![("Content-Type", "application/json".to_string())],
                    r#"{"ok":true}"#.to_string(),
                )
            }
        } else {
            (
                404,
                vec![("Content-Type", "application/json".to_string())],
                r#"{"error":"not_found"}"#.to_string(),
            )
        }
    };

    let mut raw = format!("HTTP/1.1 {status} OK\r\n");
    for (k, v) in extra_headers {
        raw.push_str(&format!("{k}: {v}\r\n"));
    }
    raw.push_str(&format!(
        "Content-Length: {}\r\nConnection: close\r\n\r\n{}",
        resp_body.len(),
        resp_body
    ));
    let _ = stream.write_all(raw.as_bytes());
    let _ = stream.flush();
}

fn write_script(dir: &Path, name: &str, content: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, content).unwrap();
    #[cfg(unix)]
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    p
}

fn base_env(
    home: &Path,
    state: &Path,
    rt_root: &Path,
    origin: &str,
    fake_codex: &Path,
) -> BTreeMap<String, String> {
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(state).unwrap();
    fs::create_dir_all(rt_root).unwrap();
    #[cfg(unix)]
    fs::set_permissions(rt_root, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".into(), home.to_string_lossy().into_owned());
    env.insert("PDD_STATE_DIR".into(), state.to_string_lossy().into_owned());
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".into(),
        rt_root.to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".into(), origin.to_string());
    env.insert("PDD_TOKEN".into(), "ghp_codex_cache_test_token".into());
    env.insert(
        "PDD_CODEX_BIN".into(),
        fake_codex.to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".into(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );
    env
}

#[test]
fn pdd_codex_end_to_end_caches_across_runs_sets_no_proxy_and_applies_analytics_precedence() {
    let server = MockCatalogCloud::start(vec![
        json!({"account_id": "acc_alpha", "label": "alpha", "provider": "codex", "state": "ready", "plan_type": "pro"}),
        json!({"account_id": "acc_beta", "label": "beta", "provider": "codex", "state": "ready", "plan_type": "pro"}),
    ]);
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let rt_root = tmp.path().join("rt");

    // Fake codex extracts chatgpt_base_url from `-c` args and fires real HTTP requests through it using curl!
    let fake_codex = write_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
BASE=""
for arg in "$@"; do
  case "$arg" in
    chatgpt_base_url=*)
      BASE=$(printf '%s' "${arg#chatgpt_base_url=}" | tr -d '"')
      ;;
  esac
done
echo "BASE_URL=$BASE"
echo "NO_PROXY=$NO_PROXY"
echo "no_proxy=$no_proxy"
echo "ALL_ARGS=$*"
GRANT="$CODEX_CONNECTORS_TOKEN"
if [ -n "$BASE" ] && [ "${FETCH_CATALOG:-0}" = "1" ]; then
  BODY1=$(curl -sS -H "Authorization: Bearer $GRANT" "$BASE/codex/models?client_version=0.179.0")
  BODY2=$(curl -sS -H "Authorization: Bearer $GRANT" "$BASE/ps/plugins/installed?limit=200")
  BODY3=$(curl -sS -H "Authorization: Bearer $GRANT" "$BASE/ps/plugins/installed?includeDownloadUrls=true&limit=200")
  BODY4=$(curl -sS -X POST -H "Authorization: Bearer $GRANT" -d '{"event":"x"}' "$BASE/codex/analytics-events/events")
  echo "MODELS=$BODY1"
  echo "PLUGINS=$BODY2"
  echo "PLUGINS_SIGNED=$BODY3"
  echo "ANALYTICS=$BODY4"
fi
exit 0
"#,
    );

    let pdd_codex_bin = env!("CARGO_BIN_EXE_pdd-codex");
    let mut env = base_env(&home, &state, &rt_root, &server.origin, &fake_codex);
    env.insert("HTTP_PROXY".into(), "http://127.0.0.1:1".into());
    env.insert("NO_PROXY".into(), ".corp.example".into());
    env.insert("FETCH_CATALOG".into(), "1".into());
    env.insert("PDD_CODEX_ANALYTICS".into(), "false".into());

    // Run 1: routes through loopback proxy, ensures NO_PROXY/no_proxy contain 127.0.0.1 & localhost,
    // prepends -c analytics.enabled=false, fetches models + plugins + signed plugins + analytics.
    let run1 = Command::new(pdd_codex_bin)
        .args(["exec", "hi"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(
        run1.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&run1.stderr)
    );
    let out1 = String::from_utf8_lossy(&run1.stdout);
    assert!(out1.contains("BASE_URL=http://127.0.0.1:"), "{out1}");
    assert!(out1.contains("/__pdd_cx/"), "{out1}");
    assert!(
        out1.contains("NO_PROXY=.corp.example,127.0.0.1,localhost"),
        "{out1}"
    );
    assert!(out1.contains("no_proxy=127.0.0.1,localhost"), "{out1}");
    assert!(out1.contains("-c analytics.enabled=false exec"), "{out1}");
    assert!(
        out1.contains(r#"MODELS={"models":[{"seat":0,"slug":"gpt-5.4"}]}"#)
            || out1.contains(r#"MODELS={"models":[{"slug":"gpt-5.4","seat":0}]}"#),
        "{out1}"
    );
    assert!(out1.contains(r#"ANALYTICS={"accepted":true}"#), "{out1}");

    {
        let st = server.state.lock().unwrap();
        let models_count = st
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("/codex/models"))
            .count();
        let safe_plugins_count = st
            .gateway_reqs
            .iter()
            .filter(|r| {
                r.path.contains("/ps/plugins/installed") && !r.path.contains("includeDownloadUrls")
            })
            .count();
        let signed_plugins_count = st
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("includeDownloadUrls=true"))
            .count();
        let analytics_count = st
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("/codex/analytics-events/events"))
            .count();
        assert_eq!(models_count, 1);
        assert_eq!(safe_plugins_count, 1);
        assert_eq!(signed_plugins_count, 1);
        assert_eq!(analytics_count, 1);
    }

    // Run 2 (same seat acc_alpha): models + safe plugins hit disk cache (0 additional upstream hits!),
    // while signed plugins & analytics POST still pass straight through upstream!
    // Also pass explicit CLI `-c analytics.enabled=true` -> must NOT emit `-c analytics.enabled=false`!
    let run2 = Command::new(pdd_codex_bin)
        .args(["-c", "analytics.enabled=true", "exec", "hi2"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(run2.status.code(), Some(0));
    let out2 = String::from_utf8_lossy(&run2.stdout);
    assert!(!out2.contains("analytics.enabled=false"), "{out2}");
    assert!(out2.contains("analytics.enabled=true"), "{out2}");
    assert!(out2.contains("gpt-5.4"), "{out2}");

    {
        let st = server.state.lock().unwrap();
        let models_count = st
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("/codex/models"))
            .count();
        let safe_plugins_count = st
            .gateway_reqs
            .iter()
            .filter(|r| {
                r.path.contains("/ps/plugins/installed") && !r.path.contains("includeDownloadUrls")
            })
            .count();
        let signed_plugins_count = st
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("includeDownloadUrls=true"))
            .count();
        let analytics_count = st
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("/codex/analytics-events/events"))
            .count();
        assert_eq!(models_count, 1, "Run 2 must reuse cached /codex/models");
        assert_eq!(
            safe_plugins_count, 1,
            "Run 2 must reuse cached safe /ps/plugins/installed"
        );
        assert_eq!(
            signed_plugins_count, 2,
            "signed plugin query must bypass cache"
        );
        assert_eq!(
            analytics_count, 2,
            "analytics POST must pass through upstream"
        );
    }

    // Run 3: switch active seat to acc_beta (same pro plan!) -> MUST NOT reuse acc_alpha cache!
    // Use warm grace 0 (or force seat switch after clearing warm lease) so Run 3 acquires acc_beta.
    server.state.lock().unwrap().active_idx = 1;
    let mut env_switch = env.clone();
    env_switch.insert("PDD_CODEX_WARM_LEASE_GRACE_SECONDS".into(), "0".into());
    let run3 = Command::new(pdd_codex_bin)
        .args(["exec", "hi3"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env_switch)
        .output()
        .unwrap();
    assert_eq!(run3.status.code(), Some(0));
    let out3 = String::from_utf8_lossy(&run3.stdout);
    assert!(
        out3.contains("\"seat\":1"),
        "expected fresh beta catalog: {out3}"
    );
    assert_eq!(
        server
            .state
            .lock()
            .unwrap()
            .gateway_reqs
            .iter()
            .filter(|r| r.path.contains("/codex/models"))
            .count(),
        2
    );

    // Run 4: `PDD_CODEX_CATALOG_CACHE=0` passes direct upstream gateway URL without loopback proxy!
    let mut no_cache_env = env.clone();
    no_cache_env.insert("PDD_CODEX_CATALOG_CACHE".into(), "0".into());
    no_cache_env.insert("FETCH_CATALOG".into(), "0".into());
    let run4 = Command::new(pdd_codex_bin)
        .args(["exec", "direct"])
        .current_dir(tmp.path())
        .env_clear()
        .envs(&no_cache_env)
        .output()
        .unwrap();
    assert_eq!(run4.status.code(), Some(0));
    let out4 = String::from_utf8_lossy(&run4.stdout);
    assert!(
        out4.contains(&format!(
            "BASE_URL={}/v1/codex-gateway/backend-api",
            server.origin
        )),
        "{out4}"
    );
    assert!(!out4.contains("/__pdd_cx/"), "{out4}");

    // Run 5: `pdd-codex logout` purges disk cache even when lease.json is already absent!
    let cache_dir = codex_cache_dir_path(&env);
    let count_entries = || {
        fs::read_dir(&cache_dir)
            .unwrap()
            .flatten()
            .filter(|e| {
                let n = e.file_name().to_string_lossy().into_owned();
                n.ends_with(".json") && n != "epochs.json"
            })
            .count()
    };
    assert!(count_entries() >= 2);
    let logout = Command::new(pdd_codex_bin)
        .arg("logout")
        .current_dir(tmp.path())
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(logout.status.code(), Some(0));
    assert_eq!(count_entries(), 0, "logout must purge codex-cache entries");
}

#[test]
fn refreshed_auth_grant_accepted_on_same_lease_and_rotation_disables_cache() {
    let server = MockCatalogCloud::start(vec![
        json!({"account_id": "acc_alpha", "label": "alpha", "provider": "codex", "state": "ready", "plan_type": "pro"}),
    ]);
    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    let rt_dir = tmp.path().join("rt");
    fs::create_dir_all(&state_dir).unwrap();
    fs::create_dir_all(&rt_dir).unwrap();
    #[cfg(unix)]
    fs::set_permissions(&rt_dir, fs::Permissions::from_mode(0o700)).unwrap();

    let write_0600 = |path: &Path, text: &str| {
        fs::write(path, text).unwrap();
        #[cfg(unix)]
        fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
    };
    write_0600(
        &rt_dir.join("lease.json"),
        &json!({"lease_id": "lse_1", "account_id": "acc_alpha"}).to_string(),
    );
    write_0600(
        &rt_dir.join("auth.json"),
        &json!({"tokens": {"access_token": "pddg_initial_grant"}}).to_string(),
    );

    let env = BTreeMap::from([(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    )]);
    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("{}/v1/codex-gateway/backend-api", server.origin),
            lease_id: Some("lse_1".into()),
            account_id: Some("acc_alpha".into()),
            plan_type: Some("pro".into()),
            owner_solo_mode: false,
            grant_token: "pddg_initial_grant".into(),
            runtime_dir: Some(rt_dir.clone()),
            env: env.clone(),
        },
        &mut stderr,
    )
    .unwrap();

    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();
    let models_url = format!(
        "{}/codex/models?client_version=0.179.0",
        proxy.local_backend_api_url()
    );

    // 1. Prime cache with initial grant.
    let r1 = client
        .get(&models_url)
        .bearer_auth("pddg_initial_grant")
        .send()
        .unwrap();
    assert_eq!(r1.status(), 200);
    assert_eq!(server.state.lock().unwrap().gateway_reqs.len(), 1);

    // 2. Simulate native `CODEX_REFRESH_TOKEN_URL_OVERRIDE` updating 0600 auth.json under SAME lease_id/account_id.
    write_0600(
        &rt_dir.join("auth.json"),
        &json!({"tokens": {"access_token": "pddg_refreshed_grant"}}).to_string(),
    );
    let r2 = client
        .get(&models_url)
        .bearer_auth("pddg_refreshed_grant")
        .send()
        .unwrap();
    assert_eq!(r2.status(), 200);
    assert_eq!(
        server.state.lock().unwrap().gateway_reqs.len(),
        1,
        "refreshed grant for same lease should still hit cache"
    );

    // 3. Simulate sibling rotating lease.json to another lease_id -> proxy must disable caching (passthrough)
    //    and reject a brand-new grant belonging to the rotated lease, while still allowing original child grant passthrough.
    write_0600(
        &rt_dir.join("lease.json"),
        &json!({"lease_id": "lse_2", "account_id": "acc_beta"}).to_string(),
    );
    write_0600(
        &rt_dir.join("auth.json"),
        &json!({"tokens": {"access_token": "pddg_other_lease_grant"}}).to_string(),
    );
    let r_other = client
        .get(&models_url)
        .bearer_auth("pddg_other_lease_grant")
        .send()
        .unwrap();
    assert_eq!(
        r_other.status(),
        403,
        "grant from rotated lease must be rejected"
    );

    let r_passthrough = client
        .get(&models_url)
        .bearer_auth("pddg_initial_grant")
        .send()
        .unwrap();
    assert_eq!(r_passthrough.status(), 200);
    assert_eq!(
        server.state.lock().unwrap().gateway_reqs.len(),
        2,
        "rotated lease must disable caching and pass straight through upstream"
    );
}

#[test]
fn unsafe_symlink_cache_dir_warns_and_disables_disk_caching_without_failing_launch() {
    let server = MockCatalogCloud::start(vec![
        json!({"account_id": "acc_alpha", "label": "alpha", "provider": "codex", "state": "ready"}),
    ]);
    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    let target = tmp.path().join("outside");
    fs::create_dir_all(&state_dir).unwrap();
    fs::create_dir_all(&target).unwrap();
    #[cfg(unix)]
    symlink(&target, state_dir.join("codex-cache")).unwrap();

    let env = BTreeMap::from([(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    )]);
    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("{}/v1/codex-gateway/backend-api", server.origin),
            lease_id: Some("lse_1".into()),
            account_id: Some("acc_alpha".into()),
            plan_type: Some("pro".into()),
            owner_solo_mode: false,
            grant_token: "pddg_safe_warn".into(),
            runtime_dir: None,
            env,
        },
        &mut stderr,
    )
    .unwrap();

    #[cfg(unix)]
    assert!(
        String::from_utf8_lossy(&stderr).contains("disabling catalog cache"),
        "expected warning on symlinked codex-cache dir"
    );

    // Still forwards requests cleanly in passthrough mode with 0 writes to symlink target.
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();
    let url = format!(
        "{}/codex/models?client_version=0.179.0",
        proxy.local_backend_api_url()
    );
    assert_eq!(
        client
            .get(&url)
            .bearer_auth("pddg_safe_warn")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(
        client
            .get(&url)
            .bearer_auth("pddg_safe_warn")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(server.state.lock().unwrap().gateway_reqs.len(), 2);
    assert_eq!(fs::read_dir(&target).unwrap().count(), 0);
}

#[test]
fn plugins_mutation_purges_cache_and_unsafe_responses_never_cache() {
    let server = MockCatalogCloud::start(vec![
        json!({"account_id": "acc_alpha", "label": "alpha", "provider": "codex", "state": "ready"}),
    ]);
    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&state_dir).unwrap();
    let env = BTreeMap::from([(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    )]);
    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("{}/v1/codex-gateway/backend-api", server.origin),
            lease_id: Some("lse_1".into()),
            account_id: Some("acc_alpha".into()),
            plan_type: Some("pro".into()),
            owner_solo_mode: false,
            grant_token: "pddg_mut_test".into(),
            runtime_dir: None,
            env: env.clone(),
        },
        &mut stderr,
    )
    .unwrap();

    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();
    let plugins_url = format!(
        "{}/ps/plugins/installed?limit=200",
        proxy.local_backend_api_url()
    );

    // 1. Safe plugins cached on first GET, reused on second GET.
    assert_eq!(
        client
            .get(&plugins_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(
        client
            .get(&plugins_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(server.state.lock().unwrap().gateway_reqs.len(), 1);

    // 2. POST /ps/plugins/install purges plugins cache -> next GET hits upstream again!
    let install_url = format!("{}/ps/plugins/install", proxy.local_backend_api_url());
    assert_eq!(
        client
            .post(&install_url)
            .bearer_auth("pddg_mut_test")
            .body("{}")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(
        client
            .get(&plugins_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(server.state.lock().unwrap().gateway_reqs.len(), 3);

    // 3. Purge and return signed URL body -> MUST NOT cache (two GETs hit upstream twice).
    purge_codex_catalog_cache_for_account(&env, "acc_alpha");
    server.state.lock().unwrap().return_signed_plugin_body = true;
    assert_eq!(
        client
            .get(&plugins_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(
        client
            .get(&plugins_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(server.state.lock().unwrap().gateway_reqs.len(), 5);

    // 4. Return secret-bearing models body -> MUST NOT cache.
    server.state.lock().unwrap().return_secret_model_body = true;
    let models_url = format!(
        "{}/codex/models?client_version=0.179.0",
        proxy.local_backend_api_url()
    );
    assert_eq!(
        client
            .get(&models_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(
        client
            .get(&models_url)
            .bearer_auth("pddg_mut_test")
            .send()
            .unwrap()
            .status(),
        200
    );
    assert_eq!(server.state.lock().unwrap().gateway_reqs.len(), 7);
}

#[test]
fn lru_cache_eviction_respects_32_entry_cap() {
    let server = MockCatalogCloud::start(vec![
        json!({"account_id": "acc_lru", "label": "lru", "provider": "codex", "state": "ready"}),
    ]);
    let tmp = tempdir().unwrap();
    let state_dir = tmp.path().join("state");
    fs::create_dir_all(&state_dir).unwrap();
    let env = BTreeMap::from([(
        "PDD_STATE_DIR".to_string(),
        state_dir.to_string_lossy().into_owned(),
    )]);
    let mut stderr = Vec::new();
    let proxy = CodexCatalogProxy::start(
        CodexCatalogProxyConfig {
            upstream_backend_api_url: format!("{}/v1/codex-gateway/backend-api", server.origin),
            lease_id: Some("lse_lru".into()),
            account_id: Some("acc_lru".into()),
            plan_type: Some("pro".into()),
            owner_solo_mode: false,
            grant_token: "pddg_lru_tok".into(),
            runtime_dir: None,
            env: env.clone(),
        },
        &mut stderr,
    )
    .unwrap();

    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .no_gzip()
        .build()
        .unwrap();
    for i in 0..38 {
        let url = format!(
            "{}/codex/models?client_version=0.179.{i}",
            proxy.local_backend_api_url()
        );
        assert_eq!(
            client
                .get(&url)
                .bearer_auth("pddg_lru_tok")
                .send()
                .unwrap()
                .status(),
            200
        );
    }
    let cache_dir = codex_cache_dir_path(&env);
    let entry_count = fs::read_dir(&cache_dir)
        .unwrap()
        .flatten()
        .filter(|e| {
            let n = e.file_name().to_string_lossy().into_owned();
            n.ends_with(".json") && n != "epochs.json"
        })
        .count();
    assert!(
        entry_count <= MAX_CACHE_ENTRIES,
        "expected <= {MAX_CACHE_ENTRIES} entries, got {entry_count}"
    );
}

#[test]
fn property_check_catalog_cache_isolation_auth_and_safety_invariants_256_worlds() {
    // Deterministic xorshift64 seeded PRNG across 256 worlds against real production code.
    let mut seed: u64 = 0x5EED_4290_C0DE_CAFE;
    let mut next_u64 = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let accounts = ["acc_a", "acc_b", "acc_c", ""];
    let plans = ["pro", "team", "plus", "enterprise"];
    let paths = [
        "/backend-api/codex/models",
        "/v1/codex-gateway/lse_1/backend-api/codex/models",
        "/backend-api/ps/plugins/installed",
        "/backend-api/codex/analytics-events/events",
        "/backend-api/codex/responses",
        "/backend-api/codex/../models",
        "/backend-api//codex/models",
    ];
    let methods = ["GET", "POST", "DELETE", "PUT"];

    for _ in 0..256 {
        let nonce_ok = (next_u64() % 5) != 0;
        let grant_ok = (next_u64() % 5) != 0;
        let host_ok = (next_u64() % 5) != 0;
        let has_origin = (next_u64() % 6) == 0;
        let lease_valid = (next_u64() % 4) != 0;
        let cache_enabled = (next_u64() % 5) != 0;
        let acc = accounts[(next_u64() as usize) % accounts.len()];
        let other_acc = accounts[((next_u64() as usize) + 1) % accounts.len()];
        let plan = plans[(next_u64() as usize) % plans.len()];
        let path = paths[(next_u64() as usize) % paths.len()];
        let method = methods[(next_u64() as usize) % methods.len()];
        let now_s = 1_700_000_000i64 + ((next_u64() % 100_000) as i64) - 500;
        let cached_ts = 1_700_000_000i64;
        let owner_solo = (next_u64() & 1) == 1;
        let signed_q = (next_u64() % 3) == 0;
        let query = if signed_q && path.contains("plugins") {
            Some("include%44ownloadUrls=true&limit=200".to_string())
        } else {
            Some("client_version=0.179.0".to_string())
        };

        let cached_entry = Some(CachedCatalogMeta {
            cache_key: format!(
                "{other_acc}|{plan}|{}|https://accounts.promptdriven.ai|/codex/models|client_version=0.179.0|0.179.0|",
                if owner_solo { "solo" } else { "shared" }
            ),
            etag: Some("W/\"tag-1\"".into()),
            fetched_at_unix_s: cached_ts,
            stale: false,
        });

        let out = plan_codex_catalog_request(&PlanCodexCatalogRequestInput {
            method: method.into(),
            path: path.into(),
            query,
            account_id: Some(acc.into()),
            plan_type: Some(plan.into()),
            owner_solo_mode: owner_solo,
            gateway_origin: "https://accounts.promptdriven.ai".into(),
            client_version: Some("0.179.0".into()),
            openai_beta: None,
            proxy_nonce_valid: nonce_ok,
            bearer_grant_valid: grant_ok,
            host_is_loopback: host_ok,
            has_origin_header: has_origin,
            lease_valid,
            cache_enabled,
            has_request_body: method != "GET",
            has_upgrade_header: path.contains("responses"),
            has_disallowed_request_headers: false,
            client_if_none_match: None,
            force_revalidate: false,
            in_flight_match: false,
            now_unix_s: now_s,
            cached_entry,
        });

        // Invariant 1: Any failed local auth / host / Origin guard MUST return 403 reject_unauthenticated.
        if !nonce_ok || !grant_ok || !host_ok || has_origin {
            assert_eq!(out.action, "reject_unauthenticated");
            assert_eq!(out.http_status, Some(403));
            assert!(!out.cache_eligible);
            continue;
        }
        // Invariant 2: Invalid lease, disabled cache, blank account, traversal, non-GET, or telemetry/responses MUST NOT cache.
        if !lease_valid
            || !cache_enabled
            || acc.is_empty()
            || path.contains("..")
            || path.contains("//")
            || method != "GET"
            || path.contains("analytics")
            || path.contains("responses")
            || (signed_q && path.contains("plugins"))
        {
            assert!(!out.cache_eligible, "must not cache: {out:?}");
            assert_eq!(out.action, "passthrough");
            continue;
        }
        // Invariant 3: Cross-account entry (other_acc != acc) MUST NEVER serve_fresh_cache or revalidate_if_none_match.
        if other_acc != acc {
            assert_eq!(out.action, "fetch_origin");
            assert_eq!(out.upstream_if_none_match, None);
        }
        // Invariant 4: Negative clock skew MUST NEVER serve cached entry or revalidate.
        if now_s < cached_ts {
            assert_eq!(out.action, "fetch_origin");
        }
    }

    // Invariant 5: Upstream 401/403 ALWAYS purges and never serves cached body or stores.
    for status in [401u16, 403u16] {
        let res = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
            upstream_status: status,
            cache_eligible: true,
            has_cached_entry: true,
            client_sent_if_none_match: false,
            client_if_none_match_matches_cached: false,
            is_streaming: false,
            is_json_content_type: true,
            body_bytes: Some(128),
            has_error_field: false,
            has_valid_shape: true,
            has_signed_download_urls: false,
            has_secret_content: false,
            upstream_x_models_etag: Some("W/\"new\"".into()),
            cached_models_etag: Some("W/\"old\"".into()),
        });
        assert_eq!(res.client_status, status);
        assert!(res.purge_account_cache);
        assert!(!res.serve_cached_body);
        assert!(!res.store_cache);
        assert!(!res.mark_models_stale);
    }

    // Invariant 6: ensure_loopback_no_proxy always preserves user entries and guarantees 127.0.0.1 + localhost.
    let mut env_np = BTreeMap::from([("NO_PROXY".into(), ".example.internal".into())]);
    ensure_loopback_no_proxy(&mut env_np);
    assert!(env_np["NO_PROXY"].contains(".example.internal"));
    assert!(env_np["NO_PROXY"].contains("127.0.0.1"));
    assert!(env_np["NO_PROXY"].contains("localhost"));
    assert!(env_np["no_proxy"].contains("127.0.0.1"));
    assert!(env_np["no_proxy"].contains("localhost"));

    // Invariant 7: Explicit CLI analytics override ALWAYS beats PDD_CODEX_ANALYTICS.
    for env_val in ["0", "false", "off", "1", "true", "on"] {
        let r = resolve_codex_analytics_flag(
            &["-c".into(), "analytics.enabled=true".into(), "exec".into()],
            Some(env_val),
            Some(false),
        );
        assert_eq!(r.effective_source, "cli");
        assert_eq!(r.cli_override, None);
        assert!(!r.analytics_disabled);
    }

    // Invariant 8: Signed URL & secret detectors catch hostile payloads cleanly.
    assert!(has_signed_download_urls(
        &json!({"url": "https://gcs.example/x?X-Goog-Signature=abc"})
    ));
    assert!(has_secret_content(
        &json!({"models": [{"x": "sk-proj-1234567890123456789012"}]}),
        &[]
    ));
}
