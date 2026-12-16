use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::state::pdd_managed_codex_home;
use pdd_accounts::config::codex_gateway::materialize_local_codex_auth;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;
use uuid::Uuid;

const AGY_GRANT: &str = "pddg_fake_agy_grant";
const CODEX_GRANT: &str = "pddg_lse_codex1_secret";
const AGY_LEASE_ID: &str = "lse_agy_01";
const CODEX_LEASE_ID: &str = "lse_codex1";
const AGY_TOKEN_REL: &str = ".gemini/antigravity-cli/antigravity-oauth-token";

#[derive(Default)]
struct MockCloudState {
    accounts: Vec<Value>,
    enrollments: Vec<Value>,
    leases: Vec<Value>,
    paused_ids: Vec<String>,
    removed_ids: Vec<String>,
}

struct MockCloud {
    origin: String,
    state: Arc<Mutex<MockCloudState>>,
}

impl MockCloud {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(MockCloudState {
            accounts,
            ..Default::default()
        }));
        let thread_origin = origin.clone();
        let thread_state = state.clone();
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let st = thread_state.clone();
                let orig = thread_origin.clone();
                thread::spawn(move || handle_request(stream, &orig, &st));
            }
        });
        Self { origin, state }
    }
}

fn respond_json(mut socket: TcpStream, status: u16, body: Value) {
    let payload = serde_json::to_vec(&body).unwrap();
    let reason = if status == 200 { "OK" } else { "Error" };
    let header = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        payload.len()
    );
    let _ = socket.write_all(header.as_bytes());
    let _ = socket.write_all(&payload);
}

fn handle_request(socket: TcpStream, origin: &str, state: &Mutex<MockCloudState>) {
    let _ = socket.set_read_timeout(Some(Duration::from_secs(5)));
    let mut reader = BufReader::new(socket.try_clone().unwrap());
    let mut line = String::new();
    if reader.read_line(&mut line).unwrap_or(0) == 0 {
        return;
    }
    let mut parts = line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let mut content_length = 0usize;
    loop {
        line.clear();
        let count = reader.read_line(&mut line).unwrap_or(0);
        if count == 0 || line == "\r\n" {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                content_length = value.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = vec![0u8; content_length];
    if content_length > 0 && reader.read_exact(&mut body).is_err() {
        return;
    }

    if method == "POST" && path == "/v1/accounts/lease" {
        let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
        let provider = req["provider"].as_str().unwrap_or("codex");
        let preferred = req["preferred_label"].as_str();
        let exclude = req["exclude_account_ids"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        let mut st = state.lock().unwrap();
        st.leases.push(req.clone());
        let picked = st
            .accounts
            .iter()
            .find(|acc| {
                acc["provider"] == provider
                    && acc["state"] == "ready"
                    && preferred.is_none_or(|lbl| acc["label"] == lbl)
                    && !exclude.iter().any(|ex| ex == &acc["account_id"])
            })
            .cloned();
        let Some(acc) = picked else {
            respond_json(socket, 200, json!({"state": "no_ready_account"}));
            return;
        };
        if provider == "agy" {
            respond_json(
                socket,
                200,
                json!({
                    "state": "leased",
                    "account": acc,
                    "lease": {
                        "lease_id": AGY_LEASE_ID,
                        "gateway_bearer_token": AGY_GRANT,
                        "delivery_mode": "gateway_grant",
                        "agy_gateway_url": format!("{origin}/v1/agy-gateway/{AGY_LEASE_ID}"),
                        "expires_at": "2099-01-01T00:00:00Z",
                    }
                }),
            );
        } else {
            respond_json(
                socket,
                200,
                json!({
                    "state": "leased",
                    "account": acc,
                    "lease": {
                        "lease_id": CODEX_LEASE_ID,
                        "codex_gateway_token": CODEX_GRANT,
                        "gateway_bearer_token": CODEX_GRANT,
                        "delivery_mode": "gateway_grant",
                        "codex_gateway_url": format!("{origin}/v1/codex-gateway/{CODEX_LEASE_ID}"),
                        "codex_backend_api_url": format!("{origin}/v1/codex-gateway/backend-api"),
                        "expires_at": "2099-01-01T00:00:00Z",
                    }
                }),
            );
        }
    } else if method == "GET" && path == "/v1/accounts/upload-public-key" {
        respond_json(socket, 200, json!({ "enabled": false }));
    } else if method == "GET" && (path == "/v1/accounts" || path.starts_with("/v1/accounts?")) {
        let accounts = state.lock().unwrap().accounts.clone();
        respond_json(socket, 200, json!({ "accounts": accounts }));
    } else if method == "POST" && path == "/v1/accounts" {
        let req: Value = serde_json::from_slice(&body).unwrap_or_else(|_| json!({}));
        let provider = req["provider"].as_str().unwrap_or("codex").to_string();
        let label = req["label"]
            .as_str()
            .filter(|s| !s.is_empty())
            .unwrap_or("imported")
            .to_string();
        let account_id = format!("acc_imported_{provider}");
        let acc = json!({
            "account_id": account_id,
            "provider": provider,
            "label": label,
            "state": "ready",
            "is_owner": true,
            "five_hour_used_percent": 5,
            "weekly_used_percent": 10,
        });
        let mut st = state.lock().unwrap();
        st.enrollments.push(req);
        st.accounts.push(acc.clone());
        respond_json(socket, 200, json!({ "account": acc }));
    } else if method == "POST" && path.ends_with("/pause") {
        let id = path
            .strip_prefix("/v1/accounts/")
            .and_then(|s| s.strip_suffix("/pause"))
            .unwrap_or("")
            .to_string();
        let mut st = state.lock().unwrap();
        st.paused_ids.push(id.clone());
        for acc in &mut st.accounts {
            if acc["account_id"] == id {
                acc["state"] = json!("paused");
            }
        }
        respond_json(socket, 200, json!({ "ok": true, "state": "paused" }));
    } else if method == "DELETE" && path.starts_with("/v1/accounts/") {
        let id = path.strip_prefix("/v1/accounts/").unwrap_or("").to_string();
        let mut st = state.lock().unwrap();
        st.removed_ids.push(id.clone());
        st.accounts.retain(|acc| acc["account_id"] != id);
        respond_json(socket, 200, json!({ "ok": true, "removed": true }));
    } else if method == "POST" && path.ends_with("/release") {
        respond_json(socket, 200, json!({ "revoked": true }));
    } else if method == "POST" && path.ends_with("/heartbeat") {
        respond_json(socket, 200, json!({ "expires_at": "2099-01-01T00:00:00Z" }));
    } else {
        respond_json(socket, 404, json!({ "error": "not_found" }));
    }
}

fn write_exec_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\nset -eu\n{body}\n")).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    path
}

fn wait_for_file(path: &Path, timeout: Duration) -> String {
    let deadline = Instant::now() + timeout;
    while Instant::now() < deadline {
        if let Ok(content) = fs::read_to_string(path) {
            if !content.is_empty() {
                return content;
            }
        }
        thread::sleep(Duration::from_millis(20));
    }
    panic!("timed out waiting for marker file");
}

struct LiveAgySession {
    child: Child,
    release_file: PathBuf,
    session_home: PathBuf,
    xdg_state_home: PathBuf,
}

impl LiveAgySession {
    fn start(
        real_home: &Path,
        cloud_origin: &str,
        script_dir: &Path,
        extra_env: &[(&str, &str)],
    ) -> Self {
        let ready_file = script_dir.join(format!("ready-{}", Uuid::new_v4()));
        let release_file = script_dir.join(format!("release-{}", Uuid::new_v4()));
        let script = write_exec_script(
            script_dir,
            &format!("hold-agy-{}.sh", Uuid::new_v4()),
            &format!(
                r#"printf '%s\n%s\n' "$HOME" "${{XDG_STATE_HOME:-}}" > "{ready}.tmp"
mv "{ready}.tmp" "{ready}"
while [ ! -f "{release}" ]; do
  sleep 0.02
done"#,
                ready = ready_file.display(),
                release = release_file.display(),
            ),
        );
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd-agy"));
        cmd.env_clear()
            .env("HOME", real_home)
            .env("PDD_ACCOUNTS_URL", cloud_origin)
            .env("PDD_TOKEN", "fake-pdd-token")
            .env("PDD_AGY_BIN", &script)
            .env("PATH", "/usr/bin:/bin")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        for (k, v) in extra_env {
            cmd.env(k, v);
        }
        let child = cmd.spawn().unwrap();
        let info = wait_for_file(&ready_file, Duration::from_secs(10));
        let mut lines = info.lines();
        let session_home = PathBuf::from(lines.next().unwrap().trim());
        let xdg_state_home = PathBuf::from(lines.next().unwrap().trim());
        Self {
            child,
            release_file,
            session_home,
            xdg_state_home,
        }
    }

    fn stop(mut self) {
        let _ = fs::write(&self.release_file, b"done");
        let status = self.child.wait().unwrap();
        assert!(status.success());
    }
}

fn default_accounts() -> Vec<Value> {
    vec![
        json!({
            "account_id": "acc_agy_1",
            "provider": "agy",
            "label": "agy-primary",
            "email": "agy@example.test",
            "state": "ready",
            "is_owner": true,
        }),
        json!({
            "account_id": "acc_codex_1",
            "provider": "codex",
            "label": "codex-alpha",
            "state": "ready",
            "is_owner": true,
            "five_hour_used_percent": 10,
            "weekly_used_percent": 20,
        }),
        json!({
            "account_id": "acc_codex_2",
            "provider": "codex",
            "label": "codex-beta",
            "state": "ready",
            "is_owner": true,
            "five_hour_used_percent": 15,
            "weekly_used_percent": 25,
        }),
    ]
}

#[test]
fn pdd_agy_stages_session_metadata_and_sets_xdg_state_home_when_unset() {
    let tmp = tempdir().unwrap();
    let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
    fs::create_dir_all(&real_home).unwrap();
    let cloud = MockCloud::start(default_accounts());

    let probe = write_exec_script(
        tmp.path(),
        "probe-env.sh",
        r#"printf '%s\n%s\n' "$HOME" "${XDG_STATE_HOME:-}" > "$OUT_FILE"
stat_mode=$(stat -c '%a' "$HOME/../session.json" 2>/dev/null || stat -f '%Lp' "$HOME/../session.json")
printf '%s\n' "$stat_mode" >> "$OUT_FILE"
cat "$HOME/../session.json" > "$META_COPY""#,
    );

    // Case 1: XDG_STATE_HOME unset -> child gets <real_home>/.local/state
    let out_file = tmp.path().join("out1.txt");
    let meta_copy = tmp.path().join("meta1.json");
    let status = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .env("HOME", &real_home)
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env("PDD_TOKEN", "fake-pdd-token")
        .env("PDD_AGY_BIN", &probe)
        .env("OUT_FILE", &out_file)
        .env("META_COPY", &meta_copy)
        .env("PATH", "/usr/bin:/bin")
        .status()
        .unwrap();
    assert!(status.success());

    let out = fs::read_to_string(&out_file).unwrap();
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 3);
    assert!(lines[0].contains("/agy-runtime/session-"));
    assert!(lines[0].ends_with("/home"));
    assert_eq!(
        PathBuf::from(lines[1]),
        real_home.join(".local").join("state")
    );
    assert_eq!(lines[2], "600");

    let meta: Value = serde_json::from_str(&fs::read_to_string(&meta_copy).unwrap()).unwrap();
    assert_eq!(
        meta["personal_home"].as_str(),
        Some(real_home.to_string_lossy().as_ref())
    );
    assert!(meta["pid"].as_u64().unwrap_or(0) > 0);

    // Case 2: XDG_STATE_HOME explicitly set -> preserved verbatim
    let custom_xdg = tmp.path().join("custom-xdg-state");
    let out_file2 = tmp.path().join("out2.txt");
    let meta_copy2 = tmp.path().join("meta2.json");
    let status2 = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .env("HOME", &real_home)
        .env("XDG_STATE_HOME", &custom_xdg)
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env("PDD_TOKEN", "fake-pdd-token")
        .env("PDD_AGY_BIN", &probe)
        .env("OUT_FILE", &out_file2)
        .env("META_COPY", &meta_copy2)
        .env("PATH", "/usr/bin:/bin")
        .status()
        .unwrap();
    assert!(status2.success());
    let out2 = fs::read_to_string(&out_file2).unwrap();
    let lines2: Vec<&str> = out2.lines().collect();
    assert_eq!(PathBuf::from(lines2[1]), custom_xdg);
}

#[test]
fn pdd_accounts_commands_succeed_inside_live_agy_session_home() {
    let tmp = tempdir().unwrap();
    let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
    fs::create_dir_all(real_home.join(".codex")).unwrap();
    fs::write(real_home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();
    fs::write(
        real_home.join(".codex/auth.json"),
        serde_json::to_string_pretty(&json!({
            "OPENAI_API_KEY": null,
            "tokens": {
                "access_token": "eyJhbGciOiJub25lIn0.eyJleHAiOjQxMDI0NDQ4MDB9.sig",
                "id_token": "eyJhbGciOiJub25lIn0.eyJlbWFpbCI6InRlc3RAZXhhbXBsZS50ZXN0In0.sig",
                "refresh_token": "rt_real_codex_refresh",
                "account_id": "acct_local_codex",
            }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::create_dir_all(real_home.join(".gemini/antigravity-cli")).unwrap();
    fs::write(
        real_home.join(AGY_TOKEN_REL),
        serde_json::to_string(&json!({
            "auth_method": "consumer",
            "id_token_email": "real-user@example.test",
            "token": {
                "access_token": "ya29.real_personal_access",
                "refresh_token": "1//real_personal_refresh",
                "token_type": "Bearer",
                "expiry": "2099-01-01T00:00:00Z",
            }
        }))
        .unwrap(),
    )
    .unwrap();

    let cloud = MockCloud::start(default_accounts());
    let session = LiveAgySession::start(&real_home, &cloud.origin, tmp.path(), &[]);

    // Verify .codex inside session HOME really is a symlink (reproducing the #4014 precondition)
    assert!(fs::symlink_metadata(session.session_home.join(".codex"))
        .unwrap()
        .file_type()
        .is_symlink());
    // Verify session HOME has the synthetic placeholder token with empty refresh_token
    let placeholder_raw = fs::read_to_string(session.session_home.join(AGY_TOKEN_REL)).unwrap();
    let placeholder_json: Value = serde_json::from_str(&placeholder_raw).unwrap();
    assert_eq!(placeholder_json["token"]["refresh_token"], "");

    // Build child env matching inside pdd agy (HOME = session_home, XDG_STATE_HOME = real state)
    let child_env = BTreeMap::from([
        (
            "HOME".into(),
            session.session_home.to_string_lossy().into_owned(),
        ),
        (
            "XDG_STATE_HOME".into(),
            session.xdg_state_home.to_string_lossy().into_owned(),
        ),
        ("PDD_ACCOUNTS_URL".into(), cloud.origin.clone()),
        ("PDD_TOKEN".into(), "fake-pdd-token".into()),
        ("PATH".into(), "/usr/bin:/bin".into()),
    ]);

    let run_cli =
        |command_id: &str, operands: &[&str], opts: BTreeMap<String, AccountsOptionValue>| -> i32 {
            let owned_ops: Vec<String> = operands.iter().map(|s| (*s).to_string()).collect();
            let res = run_accounts_cli(&AccountsCliInput {
                command_id,
                operands: &owned_ops,
                options: &opts,
                cwd: tmp.path(),
                env: &child_env,
                stdin_is_tty: false,
                stdout_is_tty: false,
                stdin_text: None,
            });
            res.exit_code()
        };

    // 1. pdd accounts use codex-alpha --provider codex
    let mut opts = BTreeMap::new();
    opts.insert(
        "--provider".into(),
        AccountsOptionValue::Text("codex".into()),
    );
    assert_eq!(run_cli("accounts.use", &["codex-alpha"], opts.clone()), 0);
    assert!(pdd_managed_codex_home(&child_env)
        .join("auth.json")
        .is_file());

    // 2. pdd accounts next --provider codex
    assert_eq!(run_cli("accounts.next", &[], opts.clone()), 0);

    // 3. pdd accounts sync --provider codex
    assert_eq!(run_cli("accounts.sync", &[], opts.clone()), 0);

    // 4. pdd accounts pause codex-beta --provider codex
    assert_eq!(run_cli("accounts.pause", &["codex-beta"], opts.clone()), 0);
    assert!(cloud
        .state
        .lock()
        .unwrap()
        .paused_ids
        .contains(&"acc_codex_2".to_string()));

    // 5. pdd accounts remove codex-beta --provider codex
    assert_eq!(run_cli("accounts.remove", &["codex-beta"], opts.clone()), 0);
    assert!(cloud
        .state
        .lock()
        .unwrap()
        .removed_ids
        .contains(&"acc_codex_2".to_string()));

    // 6. pdd accounts import --provider codex is blocked (exit 2) and leaves real ~/.codex/auth.json untouched
    let mut import_codex_opts = BTreeMap::new();
    import_codex_opts.insert(
        "--provider".into(),
        AccountsOptionValue::Text("codex".into()),
    );
    import_codex_opts.insert(
        "--label".into(),
        AccountsOptionValue::Text("codex-imported".into()),
    );
    assert_eq!(run_cli("accounts.import", &[], import_codex_opts), 2);
    let untouched_codex: Value =
        serde_json::from_str(&fs::read_to_string(real_home.join(".codex/auth.json")).unwrap())
            .unwrap();
    assert_eq!(
        untouched_codex["tokens"]["refresh_token"],
        "rt_real_codex_refresh"
    );

    // 7. pdd accounts import --provider agy (reads real personal token, NOT placeholder)
    let mut import_agy_opts = BTreeMap::new();
    import_agy_opts.insert("--provider".into(), AccountsOptionValue::Text("agy".into()));
    import_agy_opts.insert(
        "--label".into(),
        AccountsOptionValue::Text("agy-imported".into()),
    );
    assert_eq!(run_cli("accounts.import", &[], import_agy_opts), 0);
    let enrolled_agy = cloud
        .state
        .lock()
        .unwrap()
        .enrollments
        .iter()
        .find(|e| e["provider"] == "agy")
        .cloned()
        .expect("agy enrollment must be uploaded");
    assert_eq!(
        enrolled_agy["bundle"]["id_token_email"],
        "real-user@example.test"
    );
    assert_eq!(
        enrolled_agy["bundle"]["token"]["refresh_token"],
        "1//real_personal_refresh"
    );

    session.stop();
}

#[test]
fn pdd_codex_inside_live_agy_session_avoids_ephemeral_symlinks_and_normalizes_writeback() {
    let tmp = tempdir().unwrap();
    let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
    let real_codex = real_home.join(".codex");
    fs::create_dir_all(real_codex.join("skills")).unwrap();
    fs::write(real_codex.join("skills/demo.md"), b"demo").unwrap();
    fs::write(real_codex.join("config.toml"), "model = \"gpt-5\"\n").unwrap();

    let cloud = MockCloud::start(default_accounts());
    let session = LiveAgySession::start(&real_home, &cloud.origin, tmp.path(), &[]);

    let args_dump = tmp.path().join("codex-args.txt");
    let links_dump = tmp.path().join("codex-links.txt");
    let fake_codex = write_exec_script(
        tmp.path(),
        "fake-codex.sh",
        &format!(
            r#"if [ "${{1:-}}" = "app-server" ]; then
  exit 0
fi
printf '%s\n' "$@" > "{args}"
for entry in "$CODEX_HOME"/*; do
  if [ -L "$entry" ]; then
    printf '%s -> %s\n' "$(basename "$entry")" "$(readlink "$entry")" >> "{links}"
  fi
done
# Simulate codex writing a runtime-prefixed marketplace path back through config.toml symlink
printf '\n[marketplaces.demo]\nsource = "%s/plugins/demo"\n' "$CODEX_HOME" >> "$CODEX_HOME/config.toml""#,
            args = args_dump.display(),
            links = links_dump.display(),
        ),
    );

    let status = Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
        .arg("exec")
        .arg("hello")
        .env_clear()
        .env("HOME", &session.session_home)
        .env("XDG_STATE_HOME", &session.xdg_state_home)
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env("PDD_TOKEN", "fake-pdd-token")
        .env("PDD_CODEX_BIN", &fake_codex)
        .env("PATH", "/usr/bin:/bin")
        .status()
        .unwrap();
    assert!(status.success());

    // 1. Verify sqlite_home points to <real_home>/.codex, NOT agy-runtime/session-*
    let args_text = fs::read_to_string(&args_dump).unwrap();
    let expected_sqlite = format!(
        "sqlite_home={}",
        serde_json::to_string(&real_codex.to_string_lossy()).unwrap()
    );
    assert!(args_text.contains(&expected_sqlite));
    assert!(!args_text.contains("agy-runtime/session-"));

    // 2. Verify ZERO symlinks inside codex-runtime point into agy-runtime/session-*
    let links_text = fs::read_to_string(&links_dump).unwrap();
    assert!(links_text.contains("skills -> "));
    assert!(links_text.contains("config.toml -> "));
    assert!(!links_text.contains("agy-runtime/session-"));
    for line in links_text.lines() {
        if let Some((_name, target)) = line.split_once(" -> ") {
            assert!(target.starts_with(real_codex.to_string_lossy().as_ref()));
        }
    }

    // 3. Verify normalize_codex_config_writeback rewrote runtime path back to <real_home>/.codex
    let final_cfg = fs::read_to_string(real_codex.join("config.toml")).unwrap();
    assert!(final_cfg.contains(&format!("{}/plugins/demo", real_codex.display())));
    assert!(!final_cfg.contains("codex-runtime"));

    session.stop();
}

#[test]
fn nested_pdd_agy_resolves_real_home_with_zero_chained_symlinks() {
    let tmp = tempdir().unwrap();
    let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
    fs::create_dir_all(real_home.join(".codex")).unwrap();
    fs::create_dir_all(real_home.join(".aws")).unwrap();
    fs::create_dir_all(real_home.join(".gemini/antigravity-cli/cache")).unwrap();
    fs::write(real_home.join(".codex/config.toml"), "model = \"gpt-5\"\n").unwrap();
    fs::write(real_home.join("note.txt"), b"initial-note").unwrap();
    fs::write(
        real_home.join(".gemini/antigravity-cli/cache/last_conversations.json"),
        r#"{"ws":"conv-old"}"#,
    )
    .unwrap();

    let cloud = MockCloud::start(default_accounts());
    let inner_report = tmp.path().join("inner-report.txt");
    let inner_meta_copy = tmp.path().join("inner-session.json");

    let inner_agy = write_exec_script(
        tmp.path(),
        "inner-agy.sh",
        &format!(
            r#"printf 'INNER_HOME=%s\n' "$HOME" > "{report}"
printf 'CODEX_LINK=%s\n' "$(readlink "$HOME/.codex")" >> "{report}"
printf 'AWS_LINK=%s\n' "$(readlink "$HOME/.aws")" >> "{report}"
printf 'CONV_LINK=%s\n' "$(readlink "$HOME/.gemini/antigravity-cli/conversations")" >> "{report}"
cat "$HOME/../session.json" > "{meta_copy}"
printf 'updated-from-nested' > "$HOME/note.tmp"
mv -f "$HOME/note.tmp" "$HOME/note.txt"
printf '{{"ws":"conv-nested"}}' > "$HOME/.gemini/antigravity-cli/cache/last_conversations.json.tmp"
mv -f "$HOME/.gemini/antigravity-cli/cache/last_conversations.json.tmp" "$HOME/.gemini/antigravity-cli/cache/last_conversations.json""#,
            report = inner_report.display(),
            meta_copy = inner_meta_copy.display(),
        ),
    );

    let pdd_agy_bin = env!("CARGO_BIN_EXE_pdd-agy");
    let outer_home_file = tmp.path().join("outer-home.txt");
    let outer_agy = write_exec_script(
        tmp.path(),
        "outer-agy.sh",
        &format!(
            r#"printf '%s\n' "$HOME" > "{outer_home}"
PDD_ACCOUNTS_URL="{origin}" PDD_TOKEN="fake-pdd-token" PDD_AGY_BIN="{inner}" "{bin}""#,
            outer_home = outer_home_file.display(),
            origin = cloud.origin,
            inner = inner_agy.display(),
            bin = pdd_agy_bin,
        ),
    );

    let status = Command::new(pdd_agy_bin)
        .env_clear()
        .env("HOME", &real_home)
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env("PDD_TOKEN", "fake-pdd-token")
        .env("PDD_AGY_BIN", &outer_agy)
        .env("PATH", "/usr/bin:/bin")
        .status()
        .unwrap();
    assert!(status.success());

    let outer_home = fs::read_to_string(&outer_home_file)
        .unwrap()
        .trim()
        .to_string();
    let report = fs::read_to_string(&inner_report).unwrap();
    let mut fields = BTreeMap::new();
    for line in report.lines() {
        if let Some((k, v)) = line.split_once('=') {
            fields.insert(k.to_string(), v.to_string());
        }
    }
    let inner_home = fields.get("INNER_HOME").unwrap();
    assert_ne!(inner_home, &outer_home);
    assert!(inner_home.contains("/agy-runtime/session-"));

    // Zero symlinks in nested session point into outer session-A/home
    assert_eq!(
        PathBuf::from(fields.get("CODEX_LINK").unwrap()),
        real_home.join(".codex")
    );
    assert_eq!(
        PathBuf::from(fields.get("AWS_LINK").unwrap()),
        real_home.join(".aws")
    );
    assert_eq!(
        PathBuf::from(fields.get("CONV_LINK").unwrap()),
        real_home.join(".gemini/antigravity-cli/conversations")
    );
    assert!(!report.contains(&outer_home));

    // Nested session.json records real_home, NOT outer session home
    let inner_meta: Value =
        serde_json::from_str(&fs::read_to_string(&inner_meta_copy).unwrap()).unwrap();
    assert_eq!(
        inner_meta["personal_home"].as_str(),
        Some(real_home.to_string_lossy().as_ref())
    );

    // Write-backs from nested session landed directly in real_home
    assert_eq!(
        fs::read(real_home.join("note.txt")).unwrap(),
        b"updated-from-nested"
    );
    let resume: Value = serde_json::from_str(
        &fs::read_to_string(
            real_home.join(".gemini/antigravity-cli/cache/last_conversations.json"),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(resume["ws"], "conv-nested");
}

#[test]
fn symlink_traversal_defenses_fail_closed_with_symlink_refused() {
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let sample_lease = json!({
        "delivery_mode": "gateway_grant",
        "codex_gateway_token": CODEX_GRANT,
        "codex_gateway_url": "http://127.0.0.1:9999/v1/codex-gateway/lse_codex1",
        "codex_backend_api_url": "http://127.0.0.1:9999/v1/codex-gateway/backend-api",
        "plan_type": "pro",
    });

    // 1. Arbitrary symlink at <real_home>/.codex still fails closed with symlink_refused
    // even when invoked inside a valid pdd agy session!
    let real_home_1 = root.join("home-sym-codex");
    let external_codex = root.join("external-codex");
    fs::create_dir_all(&real_home_1).unwrap();
    fs::create_dir_all(&external_codex).unwrap();
    symlink(&external_codex, real_home_1.join(".codex")).unwrap();

    let cloud = MockCloud::start(default_accounts());
    let session = LiveAgySession::start(&real_home_1, &cloud.origin, tmp.path(), &[]);
    let env_inside_agy = BTreeMap::from([
        (
            "HOME".into(),
            session.session_home.to_string_lossy().into_owned(),
        ),
        (
            "XDG_STATE_HOME".into(),
            session.xdg_state_home.to_string_lossy().into_owned(),
        ),
    ]);
    let err1 = materialize_local_codex_auth(&sample_lease, &env_inside_agy, false, None, None)
        .unwrap_err();
    assert_eq!(err1.code(), "symlink_refused");
    session.stop();

    // 2. Forged HOME outside 0700 user-owned agy-runtime still fails closed with symlink_refused
    let real_home_2 = root.join("home-real-2");
    fs::create_dir_all(real_home_2.join(".codex")).unwrap();
    let forged_home = root
        .join("forged-root/agy-runtime")
        .join(format!("session-{}", Uuid::new_v4()))
        .join("home");
    fs::create_dir_all(&forged_home).unwrap();
    symlink(real_home_2.join(".codex"), forged_home.join(".codex")).unwrap();
    let real_state_2 = root.join("state-2");
    fs::create_dir_all(&real_state_2).unwrap();
    let env_forged = BTreeMap::from([
        ("HOME".into(), forged_home.to_string_lossy().into_owned()),
        (
            "PDD_STATE_DIR".into(),
            real_state_2.to_string_lossy().into_owned(),
        ),
    ]);
    let err2 =
        materialize_local_codex_auth(&sample_lease, &env_forged, false, None, None).unwrap_err();
    assert_eq!(err2.code(), "symlink_refused");

    // 3. Symlinked config.toml targeting pdd_managed_codex_home still fails closed with symlink_refused
    let real_home_3 = root.join("home-real-3");
    let state_3 = root.join("state-3");
    fs::create_dir_all(real_home_3.join(".codex")).unwrap();
    let env_3 = BTreeMap::from([
        ("HOME".into(), real_home_3.to_string_lossy().into_owned()),
        (
            "PDD_STATE_DIR".into(),
            state_3.to_string_lossy().into_owned(),
        ),
    ]);
    let managed_home_3 = pdd_managed_codex_home(&env_3);
    fs::create_dir_all(&managed_home_3).unwrap();
    fs::write(managed_home_3.join("config.toml"), "model = \"gpt-5\"\n").unwrap();
    symlink(
        managed_home_3.join("config.toml"),
        real_home_3.join(".codex/config.toml"),
    )
    .unwrap();
    let err3 = materialize_local_codex_auth(&sample_lease, &env_3, false, None, None).unwrap_err();
    assert_eq!(err3.code(), "symlink_refused");

    // 4. Symlinked auth.json targeting pdd_managed_codex_home fails closed with symlink_refused on import
    fs::write(managed_home_3.join("auth.json"), "{}").unwrap();
    symlink(
        managed_home_3.join("auth.json"),
        real_home_3.join(".codex/auth.json"),
    )
    .unwrap();
    let import_err = pdd_accounts::cli::import_auth::assert_non_symlink_import_file(
        &real_home_3.join(".codex/auth.json"),
        &env_3,
    )
    .unwrap_err();
    assert_eq!(import_err.code(), "symlink_refused");
}

#[test]
fn pdd_agy_startup_gc_sweeps_dead_sessions_and_leases_live() {
    let tmp = tempdir().unwrap();
    let real_home = fs::canonicalize(tmp.path()).unwrap().join("personal");
    fs::create_dir_all(&real_home).unwrap();
    let state_dir = fs::canonicalize(tmp.path()).unwrap().join("state");
    let runtime = state_dir.join("agy-runtime");
    fs::create_dir_all(&runtime).unwrap();
    fs::set_permissions(&runtime, fs::Permissions::from_mode(0o700)).unwrap();

    // Obtain a guaranteed-dead PID by spawning and reaping a trivial process
    let mut short = Command::new("/bin/sh")
        .arg("-c")
        .arg("exit 0")
        .spawn()
        .unwrap();
    let dead_pid = short.id();
    let _ = short.wait();
    let live_pid = std::process::id();

    // 1. Dead session with session.json
    let dead_s1 = runtime.join(format!("session-{}", Uuid::new_v4()));
    fs::create_dir_all(&dead_s1).unwrap();
    fs::set_permissions(&dead_s1, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        dead_s1.join("session.json"),
        serde_json::to_vec(&json!({
            "personal_home": real_home.to_string_lossy(),
            "pid": dead_pid,
        }))
        .unwrap(),
    )
    .unwrap();

    // 2. Dead legacy session with membership.json only
    let dead_s2 = runtime.join(format!("session-{}", Uuid::new_v4()));
    fs::create_dir_all(&dead_s2).unwrap();
    fs::set_permissions(&dead_s2, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        dead_s2.join("membership.json"),
        serde_json::to_vec(&json!({
            "group": Uuid::new_v4(),
            "lease_id": "lse_dead_legacy",
            "pid": dead_pid,
        }))
        .unwrap(),
    )
    .unwrap();

    // 3. Live session (must survive)
    let live_s = runtime.join(format!("session-{}", Uuid::new_v4()));
    fs::create_dir_all(&live_s).unwrap();
    fs::set_permissions(&live_s, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        live_s.join("session.json"),
        serde_json::to_vec(&json!({
            "personal_home": real_home.to_string_lossy(),
            "pid": live_pid,
        }))
        .unwrap(),
    )
    .unwrap();

    // 4. Dead lease pointed to by shared.json
    let dead_group = Uuid::new_v4();
    let dead_lease = runtime.join(format!("lease-{dead_group}"));
    fs::create_dir_all(dead_lease.join("pids")).unwrap();
    fs::set_permissions(&dead_lease, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        dead_lease.join("pids").join(dead_pid.to_string()),
        format!(r#"{{"pid":{dead_pid}}}"#),
    )
    .unwrap();
    fs::write(
        runtime.join("shared.json"),
        serde_json::to_vec(&json!({ "group": dead_group })).unwrap(),
    )
    .unwrap();

    // 5. Live lease (must survive)
    let live_group = Uuid::new_v4();
    let live_lease = runtime.join(format!("lease-{live_group}"));
    fs::create_dir_all(live_lease.join("pids")).unwrap();
    fs::set_permissions(&live_lease, fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(
        live_lease.join("pids").join(live_pid.to_string()),
        format!(r#"{{"pid":{live_pid}}}"#),
    )
    .unwrap();

    // 6. Symlink session pointing outside agy-runtime (must not be followed or deleted)
    let sentinel = tmp.path().join("external-sentinel");
    fs::create_dir_all(&sentinel).unwrap();
    fs::write(sentinel.join("keep"), b"ok").unwrap();
    let sym_session = runtime.join(format!("session-{}", Uuid::new_v4()));
    symlink(&sentinel, &sym_session).unwrap();

    let cloud = MockCloud::start(default_accounts());
    let noop_agy = write_exec_script(tmp.path(), "noop-agy.sh", "exit 0");
    let status = Command::new(env!("CARGO_BIN_EXE_pdd-agy"))
        .env_clear()
        .env("HOME", &real_home)
        .env("PDD_STATE_DIR", &state_dir)
        .env("PDD_ACCOUNTS_URL", &cloud.origin)
        .env("PDD_TOKEN", "fake-pdd-token")
        .env("PDD_AGY_BIN", &noop_agy)
        .env("PATH", "/usr/bin:/bin")
        .status()
        .unwrap();
    assert!(status.success());

    assert!(!dead_s1.exists());
    assert!(!dead_s2.exists());
    assert!(!dead_lease.exists());
    if let Ok(shared_raw) = fs::read_to_string(runtime.join("shared.json")) {
        let shared: Value = serde_json::from_str(&shared_raw).unwrap();
        assert_ne!(
            shared["group"].as_str(),
            Some(dead_group.to_string().as_str())
        );
    }
    assert!(live_s.exists());
    assert!(live_lease.exists());
    assert!(fs::symlink_metadata(&sym_session).is_ok());
    assert!(sentinel.join("keep").exists());
}
