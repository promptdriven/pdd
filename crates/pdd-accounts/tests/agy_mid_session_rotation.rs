#![cfg(unix)]

//! End-to-end tests for live mid-session auto-rotation in `pdd agy` (`pdd-agy`),
//! per-model-group cooling isolation (`gemini` vs `claude_gpt`), proxy-triggered
//! rotation, non-interactive `-p`/`--print` rotation, `--account` pin protection,
//! and bounded rotation caps.

use pdd_accounts::core::pty::PtyHandle;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[derive(Default)]
struct MockCloudState {
    pool: Vec<Value>,
    lease_requests: Vec<Value>,
    leased_accounts: Vec<String>,
    releases: Vec<String>,
    usage_reports: Vec<(String, Value)>,
    gateway_responses: Vec<(u16, String, String)>,
    gateway_requests: Vec<(String, String)>,
    next_lease_seq: usize,
}

struct MockAgyCloud {
    origin: String,
    state: Arc<Mutex<MockCloudState>>,
}

impl MockAgyCloud {
    fn start(pool: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(MockCloudState {
            pool,
            ..Default::default()
        }));
        let th_origin = origin.clone();
        let th_state = Arc::clone(&state);
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let origin = th_origin.clone();
                let state = Arc::clone(&th_state);
                thread::spawn(move || handle_mock_http(stream, &origin, &state));
            }
        });
        Self { origin, state }
    }

    fn env(&self, dir: &Path) -> BTreeMap<String, String> {
        let home = dir.join("home");
        fs::create_dir_all(&home).unwrap();
        BTreeMap::from([
            ("HOME".into(), home.to_string_lossy().into_owned()),
            (
                "PDD_STATE_DIR".into(),
                dir.join("state").to_string_lossy().into_owned(),
            ),
            ("PDD_ACCOUNTS_URL".into(), self.origin.clone()),
            ("PDD_TOKEN".into(), "fake-pdd-rotation-token".into()),
            (
                "PATH".into(),
                std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into()),
            ),
        ])
    }
}

fn grouped_seat(
    id: &str,
    label: &str,
    email: &str,
    gem: (f64, f64, &str),
    claude: (f64, f64, &str),
) -> Value {
    json!({
        "account_id": id,
        "provider": "agy",
        "label": label,
        "email": email,
        "state": "ready",
        "is_owner": true,
        "agy_quota_groups": [
            {
                "name": "Gemini Models",
                "buckets": [
                    { "window": "5h", "remaining_percent": gem.0 },
                    { "window": "weekly", "remaining_percent": gem.1, "reset_time": gem.2 }
                ]
            },
            {
                "name": "Claude and GPT models",
                "buckets": [
                    { "window": "5h", "remaining_percent": claude.0 },
                    { "window": "weekly", "remaining_percent": claude.1, "reset_time": claude.2 }
                ]
            }
        ]
    })
}

fn handle_mock_http(mut socket: TcpStream, origin: &str, state: &Mutex<MockCloudState>) {
    let _ = socket.set_read_timeout(Some(Duration::from_secs(5)));
    let mut reader = BufReader::new(socket.try_clone().unwrap());
    let mut request_line = String::new();
    if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
        return;
    }
    let parts: Vec<&str> = request_line.split_whitespace().collect();
    if parts.len() < 2 {
        return;
    }
    let method = parts[0];
    let path = parts[1];
    let mut content_length = 0usize;
    loop {
        let mut header = String::new();
        let n = reader.read_line(&mut header).unwrap_or(0);
        if n == 0 || header == "\r\n" {
            break;
        }
        if let Some((k, v)) = header.split_once(':') {
            if k.eq_ignore_ascii_case("content-length") {
                content_length = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = vec![0u8; content_length];
    if content_length > 0 && reader.read_exact(&mut body).is_err() {
        return;
    }

    if path.contains("/v1/agy-gateway/") {
        let body_str = String::from_utf8_lossy(&body).into_owned();
        let next_resp = {
            let mut st = state.lock().unwrap();
            st.gateway_requests.push((path.to_string(), body_str));
            if st.gateway_responses.is_empty() {
                (200, "application/json".to_string(), "{}".to_string())
            } else {
                st.gateway_responses.remove(0)
            }
        };
        let (status, content_type, payload) = next_resp;
        let resp = format!(
            "HTTP/1.1 {status} fixture\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{payload}",
            payload.len()
        );
        let _ = socket.write_all(resp.as_bytes());
        return;
    }

    if method == "POST" && path == "/v1/accounts/lease" {
        let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
        let reply = {
            let mut st = state.lock().unwrap();
            st.lease_requests.push(req.clone());
            let skip_ids: Vec<&str> = req["skip_account_ids"]
                .as_array()
                .map(|a| a.iter().filter_map(Value::as_str).collect())
                .unwrap_or_default();
            let current_id = req["current_account_id"].as_str();
            let preferred_label = req["preferred_label"].as_str();

            let picked = if let Some(label) = preferred_label {
                st.pool.iter().find(|a| a["label"].as_str() == Some(label))
            } else {
                let eligible = |a: &&Value| {
                    a["state"] == "ready"
                        && a["limit_reached"] != true
                        && !a["account_id"]
                            .as_str()
                            .is_some_and(|id| skip_ids.contains(&id))
                };
                current_id
                    .and_then(|cid| {
                        st.pool
                            .iter()
                            .find(|a| a["account_id"].as_str() == Some(cid) && eligible(a))
                    })
                    .or_else(|| st.pool.iter().find(eligible))
            }
            .cloned();

            if let Some(acc) = picked {
                st.next_lease_seq += 1;
                let lid = format!("lse_rot_{}", st.next_lease_seq);
                let grant = format!("pddg_rot_grant_{}", st.next_lease_seq);
                let acc_id = acc["account_id"].as_str().unwrap_or("").to_string();
                st.leased_accounts.push(acc_id);
                json!({
                    "state": "leased",
                    "account": acc,
                    "lease": {
                        "lease_id": lid,
                        "gateway_bearer_token": grant,
                        "delivery_mode": "gateway_grant",
                        "agy_gateway_url": format!("{origin}/v1/agy-gateway/{lid}"),
                        "expires_at": "2099-01-01T00:00:00Z"
                    }
                })
            } else {
                json!({
                    "state": "all_cooling",
                    "wake_at": "2030-01-01T12:00:00Z"
                })
            }
        };
        send_json(socket, 200, &reply);
        return;
    }

    if method == "POST" && path.starts_with("/v1/accounts/leases/") && path.ends_with("/release") {
        let lid = path
            .trim_start_matches("/v1/accounts/leases/")
            .trim_end_matches("/release")
            .to_string();
        state.lock().unwrap().releases.push(lid);
        send_json(socket, 200, &json!({ "revoked": true }));
        return;
    }

    if method == "POST" && path.starts_with("/v1/accounts/leases/") && path.ends_with("/heartbeat")
    {
        let lid = path
            .trim_start_matches("/v1/accounts/leases/")
            .trim_end_matches("/heartbeat")
            .to_string();
        send_json(
            socket,
            200,
            &json!({ "lease_id": lid, "expires_at": "2099-01-01T00:00:00Z" }),
        );
        return;
    }

    if method == "POST" && path.starts_with("/v1/accounts/") && path.ends_with("/usage-report") {
        let acc_id = path
            .trim_start_matches("/v1/accounts/")
            .trim_end_matches("/usage-report")
            .to_string();
        let payload: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
        state.lock().unwrap().usage_reports.push((acc_id, payload));
        send_json(socket, 200, &json!({ "ok": true }));
        return;
    }

    if method == "GET" && path.starts_with("/v1/accounts") {
        let pool = state.lock().unwrap().pool.clone();
        send_json(socket, 200, &json!({ "accounts": pool }));
        return;
    }

    send_json(socket, 404, &json!({ "detail": "not found" }));
}

fn send_json(mut socket: TcpStream, status: u16, value: &Value) {
    let data = value.to_string();
    let _ = write!(
        socket,
        "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{data}",
        data.len()
    );
}

fn write_fake_agy(dir: &Path, name: &str, script: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\nset -eu\n{script}\n")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    path
}

fn read_pty_until(pty: &PtyHandle, needle: &str, timeout_ms: u64) -> String {
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut acc = String::new();
    while Instant::now() < deadline {
        if let Ok(bytes) = pty.read_available(40) {
            if !bytes.is_empty() {
                acc.push_str(&String::from_utf8_lossy(&bytes));
                if acc.contains(needle) {
                    return acc;
                }
            }
        }
    }
    acc
}

fn session_dirs(env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    fs::read_dir(Path::new(&env["PDD_STATE_DIR"]).join("agy-runtime"))
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().starts_with("session-"))
        .map(|e| e.path())
        .collect()
}

#[test]
fn interactive_pty_rotates_on_individual_quota_reached_resumes_conversation_and_preserves_claude_group(
) {
    let tmp = tempdir().unwrap();
    let cloud = MockAgyCloud::start(vec![
        grouped_seat(
            "acc_a",
            "seat-a",
            "seat-a@example.invalid",
            (80.0, 40.0, "2026-12-14T00:00:00Z"),
            (90.0, 65.0, "2026-12-14T00:00:00Z"),
        ),
        grouped_seat(
            "acc_b",
            "seat-b",
            "seat-b@example.invalid",
            (85.0, 55.0, "2026-12-15T00:00:00Z"),
            (90.0, 20.0, "2026-12-15T00:00:00Z"),
        ),
        grouped_seat(
            "acc_c",
            "seat-c",
            "seat-c@example.invalid",
            (0.0, 0.0, "2026-12-12T00:00:00Z"),
            (100.0, 80.0, "2026-12-12T00:00:00Z"),
        ),
    ]);
    let mut env = cloud.env(tmp.path());
    let work_dir = tmp.path().join("workspace");
    fs::create_dir_all(&work_dir).unwrap();
    let turn_log = tmp.path().join("turns.log");

    let fake_agy = write_fake_agy(
        tmp.path(),
        "fake-agy-pty",
        r#"token_file="$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
email="$(sed -n 's/.*"id_token_email":"\([^"]*\)".*/\1/p' "$token_file")"
printf '%s|%s\n' "$email" "$*" >> "$AGY_TEST_LOG"
cache_dir="$HOME/.gemini/antigravity-cli/cache"
mkdir -p "$cache_dir"
if [ "$email" = "seat-a@example.invalid" ]; then
    printf '{"%s":"conv-live-123"}\n' "$(pwd)" > "$cache_dir/last_conversations.json"
    printf 'TURN1_READY:%s\n' "$email"
    IFS= read -r _line || true
    printf 'Error: Individual quota reached\n'
    # Real agy stalls at prompt after Individual quota reached instead of exiting.
    sleep 30
    exit 0
fi
printf 'TURN2_READY:%s|ARGS:%s\n' "$email" "$*"
IFS= read -r user_msg || true
printf 'TURN2_REPLY:%s\n' "$user_msg"
exit 0"#,
    );
    env.insert(
        "PDD_AGY_BIN".into(),
        fake_agy.to_string_lossy().into_owned(),
    );
    env.insert(
        "AGY_TEST_LOG".into(),
        turn_log.to_string_lossy().into_owned(),
    );

    let mut pty = PtyHandle::spawn(
        env!("CARGO_BIN_EXE_pdd-agy"),
        &["--model".into(), "gemini-2.5-pro".into()],
        &work_dir,
        &env,
        24,
        100,
    )
    .unwrap();

    let out1 = read_pty_until(&pty, "TURN1_READY:seat-a@example.invalid", 8_000);
    assert!(
        out1.contains("TURN1_READY:seat-a@example.invalid"),
        "expected turn 1 on seat-a, got: {out1}"
    );
    pty.write_all(b"hello\n").unwrap();

    let out2 = read_pty_until(&pty, "TURN2_READY:seat-b@example.invalid", 10_000);
    assert!(
        out2.contains("Individual quota reached"),
        "expected quota banner in PTY output: {out2}"
    );
    assert!(
        out2.contains(
            "pdd-agy: Quota reached on \"seat-a\" (Gemini); rotating to \"seat-b\" and resuming."
        ),
        "expected rotation notice in PTY output: {out2}"
    );
    assert!(
        out2.contains("TURN2_READY:seat-b@example.invalid|ARGS:--model gemini-2.5-pro --conversation conv-live-123"),
        "expected resumed conversation on seat-b, got: {out2}"
    );

    pty.write_all(b"continue\n").unwrap();
    let out3 = read_pty_until(&pty, "TURN2_REPLY:continue", 5_000);
    assert!(out3.contains("TURN2_REPLY:continue"), "got: {out3}");
    assert_eq!(pty.wait_exit().unwrap(), 0);
    assert!(session_dirs(&env).is_empty());

    // Verify per-model-group cooling persisted ONLY Gemini for acc_a, NOT Claude/GPT,
    // and did NOT send an account-wide usage-report that would wipe acc_a's Claude quota.
    let cooling_path = Path::new(&env["PDD_STATE_DIR"]).join("agy-runtime/group-cooling.json");
    assert!(cooling_path.is_file());
    let cooling_mode = fs::metadata(&cooling_path).unwrap().permissions().mode() & 0o777;
    assert_eq!(cooling_mode, 0o600);
    let cooling: Value = serde_json::from_slice(&fs::read(&cooling_path).unwrap()).unwrap();
    let entries = cooling["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["account_id"], "acc_a");
    assert_eq!(entries[0]["model_group"], "gemini");

    {
        let st = cloud.state.lock().unwrap();
        assert_eq!(st.leased_accounts, ["acc_a", "acc_b"]);
        assert_eq!(st.releases, ["lse_rot_1", "lse_rot_2"]);
        assert!(
            st.usage_reports.is_empty(),
            "must not wipe seat-a Claude/GPT on Cloud via account-wide usage-report: {:?}",
            st.usage_reports
        );
    }

    // Verify subsequent Claude/GPT launch STILL sees seat-a as healthy (and prefers seat-c then seat-a,
    // NEVER blocked by seat-a's Gemini cooldown). Remove seat-c to prove seat-a beats seat-b for Claude!
    cloud
        .state
        .lock()
        .unwrap()
        .pool
        .retain(|a| a["account_id"] != "acc_c");
    let claude_probe = write_fake_agy(
        tmp.path(),
        "fake-agy-claude-check",
        r#"token_file="$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
sed -n 's/.*"id_token_email":"\([^"]*\)".*/\1/p' "$token_file""#,
    );
    let claude_out = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &claude_probe)
        .args(["--model", "claude-opus-4-6", "-p", "check claude"])
        .output()
        .unwrap();
    assert!(claude_out.status.success(), "{claude_out:?}");
    assert_eq!(
        String::from_utf8_lossy(&claude_out.stdout).trim(),
        "seat-a@example.invalid",
        "seat-a must remain usable (and preferred!) for Claude/GPT while its Gemini group is cooling"
    );

    // Meanwhile a subsequent Gemini launch MUST skip cooling seat-a and pick seat-b.
    let gem_out = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &claude_probe)
        .args(["--model", "gemini-2.5-pro", "-p", "check gemini"])
        .output()
        .unwrap();
    assert!(gem_out.status.success(), "{gem_out:?}");
    assert_eq!(
        String::from_utf8_lossy(&gem_out.stdout).trim(),
        "seat-b@example.invalid",
        "subsequent Gemini launch must skip cooling seat-a"
    );
}

#[test]
fn proxy_quota_child() {
    let Ok(model) = std::env::var("AGY_PROXY_TEST_MODEL") else {
        return;
    };
    let proxy = std::env::var("HTTPS_PROXY").unwrap();
    let ca = fs::read(std::env::var_os("AGY_CA_CERT").unwrap()).unwrap();
    let client = reqwest::blocking::Client::builder()
        .proxy(reqwest::Proxy::https(proxy).unwrap())
        .add_root_certificate(reqwest::Certificate::from_pem(&ca).unwrap())
        .timeout(Duration::from_secs(8))
        .build()
        .unwrap();
    let resp = client
        .post("https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent?alt=sse")
        .header("content-type", "application/json")
        .body(format!(r#"{{"model":"{model}","contents":[]}}"#))
        .send()
        .unwrap();
    let _ = resp.text().unwrap();
}

#[test]
fn interactive_pty_rotates_on_proxy_stream_quota_and_respects_request_model_group() {
    let tmp = tempdir().unwrap();
    let cloud = MockAgyCloud::start(vec![
        grouped_seat(
            "acc_a",
            "seat-a",
            "seat-a@example.invalid",
            (80.0, 50.0, "2026-12-14T00:00:00Z"),
            (80.0, 50.0, "2026-12-14T00:00:00Z"),
        ),
        grouped_seat(
            "acc_b",
            "seat-b",
            "seat-b@example.invalid",
            (0.0, 0.0, "2026-12-12T00:00:00Z"),
            (100.0, 80.0, "2026-12-12T00:00:00Z"),
        ),
        grouped_seat(
            "acc_c",
            "seat-c",
            "seat-c@example.invalid",
            (90.0, 70.0, "2026-12-15T00:00:00Z"),
            (0.0, 0.0, "2026-12-15T00:00:00Z"),
        ),
    ]);
    // First gateway response returns HTTP 200 SSE carrying "Individual quota reached".
    cloud.state.lock().unwrap().gateway_responses.push((
        200,
        "text/event-stream".into(),
        "data: {\"error\":\"Individual quota reached\"}\n\n".into(),
    ));
    let mut env = cloud.env(tmp.path());
    let work_dir = tmp.path().join("workspace");
    fs::create_dir_all(&work_dir).unwrap();

    // Fake agy starts on seat-a (plain launch -> Gemini-first), makes a Claude request through the proxy,
    // does NOT print any quota text itself (proving proxy detection works independently!), and stalls.
    let fake_agy = write_fake_agy(
        tmp.path(),
        "fake-agy-proxy-pty",
        r#"token_file="$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
email="$(sed -n 's/.*"id_token_email":"\([^"]*\)".*/\1/p' "$token_file")"
if [ "$email" = "seat-a@example.invalid" ]; then
    printf 'PROXY_TURN1:%s\n' "$email"
    AGY_PROXY_TEST_MODEL=claude-opus-4-6 "$AGY_TEST_EXE" --exact proxy_quota_child --nocapture >/dev/null 2>&1
    sleep 30
    exit 0
fi
printf 'PROXY_TURN2:%s\n' "$email"
exit 0"#,
    );
    env.insert(
        "PDD_AGY_BIN".into(),
        fake_agy.to_string_lossy().into_owned(),
    );
    env.insert(
        "AGY_TEST_EXE".into(),
        std::env::current_exe()
            .unwrap()
            .to_string_lossy()
            .into_owned(),
    );

    let mut pty =
        PtyHandle::spawn(env!("CARGO_BIN_EXE_pdd-agy"), &[], &work_dir, &env, 24, 100).unwrap();

    let out = read_pty_until(&pty, "PROXY_TURN2:seat-b@example.invalid", 10_000);
    assert!(
        out.contains("PROXY_TURN1:seat-a@example.invalid"),
        "expected turn 1 on seat-a: {out}"
    );
    assert!(
        out.contains("pdd-agy: Quota reached on \"seat-a\" (Claude/GPT); rotating to \"seat-b\" and resuming."),
        "expected Claude/GPT rotation to seat-b (not 0%-Claude seat-c): {out}"
    );
    assert!(
        out.contains("PROXY_TURN2:seat-b@example.invalid"),
        "expected turn 2 on seat-b: {out}"
    );
    assert_eq!(pty.wait_exit().unwrap(), 0);

    let cooling_path = Path::new(&env["PDD_STATE_DIR"]).join("agy-runtime/group-cooling.json");
    let cooling: Value = serde_json::from_slice(&fs::read(&cooling_path).unwrap()).unwrap();
    assert_eq!(cooling["entries"][0]["account_id"], "acc_a");
    assert_eq!(cooling["entries"][0]["model_group"], "claude_gpt");
    assert_eq!(
        cloud.state.lock().unwrap().leased_accounts,
        ["acc_a", "acc_b"]
    );

    // Now test HTTP 429 from the proxy on a Gemini request: seat-a still has healthy Gemini
    // (because only Claude/GPT was cooled!), hits HTTP 429 on Gemini, marks (acc_a, gemini) cooling,
    // and rotates to seat-c (Gemini-healthy, 0% Claude) — never seat-b (0% Gemini)!
    cloud.state.lock().unwrap().gateway_responses.push((
        429,
        "application/json".into(),
        r#"{"error":{"code":429,"status":"RESOURCE_EXHAUSTED","message":"Individual quota reached"}}"#
            .into(),
    ));
    let fake_agy_429 = write_fake_agy(
        tmp.path(),
        "fake-agy-proxy-429",
        r#"token_file="$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
email="$(sed -n 's/.*"id_token_email":"\([^"]*\)".*/\1/p' "$token_file")"
if [ "$email" = "seat-a@example.invalid" ]; then
    printf 'PROXY429_TURN1:%s\n' "$email"
    AGY_PROXY_TEST_MODEL=gemini-2.5-pro "$AGY_TEST_EXE" --exact proxy_quota_child --nocapture >/dev/null 2>&1
    sleep 30
    exit 0
fi
printf 'PROXY429_TURN2:%s\n' "$email"
exit 0"#,
    );
    let mut env_429 = env.clone();
    env_429.insert(
        "PDD_AGY_BIN".into(),
        fake_agy_429.to_string_lossy().into_owned(),
    );
    let mut pty429 = PtyHandle::spawn(
        env!("CARGO_BIN_EXE_pdd-agy"),
        &["--model".into(), "gemini-2.5-pro".into()],
        &work_dir,
        &env_429,
        24,
        100,
    )
    .unwrap();
    let out429 = read_pty_until(&pty429, "PROXY429_TURN2:seat-c@example.invalid", 10_000);
    assert!(
        out429.contains("PROXY429_TURN1:seat-a@example.invalid"),
        "expected seat-a Gemini still usable before 429: {out429}"
    );
    assert!(
        out429.contains(
            "pdd-agy: Quota reached on \"seat-a\" (Gemini); rotating to \"seat-c\" and resuming."
        ),
        "expected Gemini 429 rotation to seat-c: {out429}"
    );
    assert_eq!(pty429.wait_exit().unwrap(), 0);
    assert_eq!(
        cloud.state.lock().unwrap().leased_accounts,
        ["acc_a", "acc_b", "acc_a", "acc_c"]
    );
    // Now BOTH groups on acc_a are cooling, so account-wide usage-report WAS sent for acc_a!
    assert_eq!(cloud.state.lock().unwrap().usage_reports.len(), 1);
    assert_eq!(cloud.state.lock().unwrap().usage_reports[0].0, "acc_a");
}

#[test]
fn non_interactive_print_mode_rotates_within_model_group_reports_when_fully_depleted_and_bounds_exhaustion(
) {
    let tmp = tempdir().unwrap();
    let cloud = MockAgyCloud::start(vec![
        grouped_seat(
            "acc_gem_1",
            "gem-1",
            "gem-1@example.invalid",
            (80.0, 30.0, "2026-12-14T00:00:00Z"),
            (0.0, 0.0, "2026-12-14T00:00:00Z"),
        ),
        grouped_seat(
            "acc_both",
            "both-1",
            "both-1@example.invalid",
            (80.0, 60.0, "2026-12-15T00:00:00Z"),
            (80.0, 40.0, "2026-12-15T00:00:00Z"),
        ),
        grouped_seat(
            "acc_claude_only",
            "claude-only",
            "claude-only@example.invalid",
            (0.0, 0.0, "2026-12-12T00:00:00Z"),
            (100.0, 50.0, "2026-12-12T00:00:00Z"),
        ),
    ]);
    let env = cloud.env(tmp.path());

    // Case A: `-p` on Gemini hits quota on gem-1 (which also has 0% Claude -> sends usage-report),
    // rotates to both-1, retries exact `-p` args, and succeeds!
    let fake_gemini = write_fake_agy(
        tmp.path(),
        "fake-agy-print-gem",
        r#"token_file="$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
email="$(sed -n 's/.*"id_token_email":"\([^"]*\)".*/\1/p' "$token_file")"
if [ "$email" = "gem-1@example.invalid" ]; then
    echo "Individual quota reached" >&2
    exit 1
fi
printf 'ANSWER_FROM:%s|ARGS:%s\n' "$email" "$*""#,
    );
    let out_gem = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fake_gemini)
        .args(["--model", "gemini-2.5-pro", "-p", "Summarize repo"])
        .output()
        .unwrap();
    assert!(out_gem.status.success(), "{out_gem:?}");
    let stdout_gem = String::from_utf8_lossy(&out_gem.stdout);
    let stderr_gem = String::from_utf8_lossy(&out_gem.stderr);
    assert!(stdout_gem.contains(
        "ANSWER_FROM:both-1@example.invalid|ARGS:--model gemini-2.5-pro -p Summarize repo"
    ));
    assert!(stderr_gem.contains(
        "pdd-agy: Quota reached on \"gem-1\" (Gemini); rotating to \"both-1\" and retrying."
    ));
    {
        let st = cloud.state.lock().unwrap();
        assert_eq!(st.leased_accounts, ["acc_gem_1", "acc_both"]);
        assert_eq!(st.usage_reports.len(), 1);
        assert_eq!(st.usage_reports[0].0, "acc_gem_1");
        assert_eq!(st.usage_reports[0].1["limit_reached"], true);
    }

    // Case B: `--print` on Claude/GPT exhausts claude-only -> rotates to both-1 -> exhausts both-1 ->
    // MUST stop cleanly WITHOUT leasing acc_gem_1 (0% Claude)!
    let fake_claude_fail = write_fake_agy(
        tmp.path(),
        "fake-agy-print-claude-fail",
        r#"echo "Individual quota reached" >&2
exit 1"#,
    );
    let out_claude = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fake_claude_fail)
        .args(["--model", "claude-sonnet-4-6", "--print", "Explain"])
        .output()
        .unwrap();
    assert!(!out_claude.status.success());
    let stderr_claude = String::from_utf8_lossy(&out_claude.stderr);
    assert!(
        stderr_claude.contains("pdd-agy: Quota reached on \"claude-only\" (Claude/GPT); rotating to \"both-1\" and retrying."),
        "got stderr: {stderr_claude}"
    );
    assert!(
        stderr_claude.contains("pdd-agy: Quota reached on \"both-1\" (Claude/GPT); no other ready Antigravity seat has Claude/GPT quota available."),
        "got stderr: {stderr_claude}"
    );
    assert_eq!(
        cloud.state.lock().unwrap().leased_accounts,
        ["acc_gem_1", "acc_both", "acc_claude_only", "acc_both"]
    );

    // Case C: Non-quota error in `-p` does NOT rotate and preserves exact exit code.
    let fake_err = write_fake_agy(
        tmp.path(),
        "fake-agy-non-quota",
        r#"echo "unexpected flag" >&2
exit 7"#,
    );
    let prev_leases = cloud.state.lock().unwrap().lease_requests.len();
    let out_err = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fake_err)
        .args(["--model", "gemini-2.5-pro", "-p", "bad"])
        .output()
        .unwrap();
    assert_eq!(out_err.status.code(), Some(7));
    assert_eq!(
        cloud.state.lock().unwrap().lease_requests.len(),
        prev_leases + 1
    );
    assert!(session_dirs(&env).is_empty());
}

#[test]
fn explicit_account_pin_never_silently_rotates_in_print_or_pty_mode() {
    let tmp = tempdir().unwrap();
    let cloud = MockAgyCloud::start(vec![
        grouped_seat(
            "acc_a",
            "seat-a",
            "seat-a@example.invalid",
            (80.0, 40.0, "2026-12-14T00:00:00Z"),
            (80.0, 40.0, "2026-12-14T00:00:00Z"),
        ),
        grouped_seat(
            "acc_b",
            "seat-b",
            "seat-b@example.invalid",
            (90.0, 70.0, "2026-12-15T00:00:00Z"),
            (90.0, 70.0, "2026-12-15T00:00:00Z"),
        ),
    ]);
    let mut env = cloud.env(tmp.path());
    let fake_agy = write_fake_agy(
        tmp.path(),
        "fake-agy-pinned",
        r#"echo "Individual quota reached" >&2
exit 3"#,
    );
    env.insert(
        "PDD_AGY_BIN".into(),
        fake_agy.to_string_lossy().into_owned(),
    );

    // 1. Non-interactive `-p` with `--account seat-a`
    let print_out = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .args(["--account", "seat-a", "-p", "pinned prompt"])
        .output()
        .unwrap();
    assert_eq!(print_out.status.code(), Some(3));
    assert!(!String::from_utf8_lossy(&print_out.stderr).contains("rotating to"));

    // 2. Interactive PTY with `--account seat-a`
    let mut pty = PtyHandle::spawn(
        env!("CARGO_BIN_EXE_pdd-agy"),
        &["--account".into(), "seat-a".into()],
        tmp.path(),
        &env,
        24,
        80,
    )
    .unwrap();
    let pty_out = read_pty_until(&pty, "Individual quota reached", 5_000);
    assert!(pty_out.contains("Individual quota reached"));
    assert!(!pty_out.contains("rotating to"));
    assert_eq!(pty.wait_exit().unwrap(), 3);

    let st = cloud.state.lock().unwrap();
    assert_eq!(st.leased_accounts, ["acc_a", "acc_a"]);
    assert_eq!(st.lease_requests.len(), 2);
    assert_eq!(st.lease_requests[0]["auto_rotate"], false);
    assert_eq!(st.lease_requests[1]["auto_rotate"], false);
    assert!(st.usage_reports.is_empty());
    assert!(!Path::new(&env["PDD_STATE_DIR"])
        .join("agy-runtime/group-cooling.json")
        .exists());
}

#[test]
fn rotation_cap_prevents_infinite_loops_and_cleans_up_all_leases() {
    let tmp = tempdir().unwrap();
    let pool: Vec<Value> = (1..=12)
        .map(|i| {
            grouped_seat(
                &format!("acc_{i}"),
                &format!("seat-{i}"),
                &format!("seat-{i}@example.invalid"),
                (80.0, 50.0, "2026-12-15T00:00:00Z"),
                (80.0, 50.0, "2026-12-15T00:00:00Z"),
            )
        })
        .collect();
    let cloud = MockAgyCloud::start(pool);
    let env = cloud.env(tmp.path());
    let fake_agy = write_fake_agy(
        tmp.path(),
        "fake-agy-always-quota",
        r#"echo "Individual quota reached" >&2
exit 1"#,
    );
    let out = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .envs(&env)
        .env("PDD_AGY_BIN", &fake_agy)
        .stdin(Stdio::null())
        .args(["-p", "always hits quota"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("Reached maximum automatic Antigravity account rotations (8)"),
        "expected bounded cap notice, got: {stderr}"
    );
    let st = cloud.state.lock().unwrap();
    // Initial turn (0) + 8 rotations = 9 distinct seats leased and all 9 released cleanly.
    assert_eq!(st.leased_accounts.len(), 9);
    assert_eq!(st.releases.len(), 9);
    assert!(session_dirs(&env).is_empty());
}
