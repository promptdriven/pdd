//! Integration regressions for Issue #4157: Codex shared runtime lease
//! invalidation across account mutations, stale-lease refresh with live
//! siblings, lease-aware release, and heartbeat invalidation safety.

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::state::mark_local_account_reauth_required;
use pdd_accounts::wrappers::codex::{
    acquire_shared_codex_session, release_shared_codex_session, run_pdd_codex_cli_with_tty,
    shared_codex_runtime_dir_path,
};
use pdd_accounts::wrappers::live_seats::live_session_seats;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::{tempdir, TempDir};

#[derive(Debug, Clone)]
struct RecordedReq {
    method: String,
    path: String,
    body: Value,
}

#[derive(Default)]
struct CodexCloudState {
    accounts: Vec<Value>,
    requests: Vec<RecordedReq>,
    next_lease: usize,
    paid: bool,
    accept_provider: Option<String>,
    replacement_error: Option<(u16, Value)>,
    enrollment_error: Option<(u16, Value)>,
}

#[derive(Clone)]
struct CodexFakeCloud {
    origin: String,
    state: Arc<Mutex<CodexCloudState>>,
}

impl CodexFakeCloud {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(CodexCloudState {
            accounts,
            ..CodexCloudState::default()
        }));
        let cloud = Self { origin, state };
        let srv = cloud.clone();
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let srv = srv.clone();
                thread::spawn(move || srv.serve(stream));
            }
        });
        cloud
    }

    fn serve(&self, mut stream: TcpStream) {
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let mut reader = BufReader::new(stream.try_clone().unwrap());
        let mut line = String::new();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            return;
        }
        let mut parts = line.split_whitespace();
        let method = parts.next().unwrap_or("").to_string();
        let path = parts.next().unwrap_or("").to_string();
        let mut len = 0usize;
        loop {
            let mut header = String::new();
            if reader.read_line(&mut header).unwrap_or(0) == 0 || header.trim().is_empty() {
                break;
            }
            if let Some((k, v)) = header.split_once(':') {
                if k.trim().eq_ignore_ascii_case("content-length") {
                    len = v.trim().parse().unwrap_or(0);
                }
            }
        }
        let mut buf = vec![0u8; len];
        let _ = reader.read_exact(&mut buf);
        let req = RecordedReq {
            method,
            path,
            body: serde_json::from_slice(&buf).unwrap_or(Value::Null),
        };
        let (status, payload) = self.route(&req);
        let text = payload.to_string();
        let _ = write!(
            stream,
            "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
            text.len()
        );
    }

    fn route(&self, req: &RecordedReq) -> (u16, Value) {
        let mut st = self.state.lock().unwrap();
        st.requests.push(req.clone());
        let path = req.path.split('?').next().unwrap_or("");
        let segs: Vec<&str> = path.trim_start_matches("/v1/accounts").split('/').collect();
        match (req.method.as_str(), segs.as_slice()) {
            ("GET", [""]) => (
                200,
                json!({ "accounts": st.accounts, "pending_invites": [] }),
            ),
            ("POST", [""]) => {
                if let Some(err) = st.enrollment_error.clone() {
                    return err;
                }
                let label = req.body["label"]
                    .as_str()
                    .unwrap_or("fixture-created")
                    .to_string();
                let created = codex_seat(&label);
                st.accounts.push(created.clone());
                (201, json!({ "account": created }))
            }
            ("POST", ["", id, "credentials"]) => {
                if let Some(err) = st.replacement_error.clone() {
                    return err;
                }
                let Some(acc) = st
                    .accounts
                    .iter_mut()
                    .find(|a| a["account_id"].as_str() == Some(*id))
                else {
                    return (404, json!({ "detail": { "code": "account_not_found" } }));
                };
                acc["state"] = json!("ready");
                acc["status"] = json!("ready");
                (200, json!({ "account": acc.clone(), "replaced": true }))
            }
            ("POST", ["", id, "pause"]) => {
                if let Some(acc) = st
                    .accounts
                    .iter_mut()
                    .find(|a| a["account_id"].as_str() == Some(*id))
                {
                    acc["state"] = json!("paused");
                    acc["status"] = json!("paused");
                }
                (200, json!({}))
            }
            ("POST", ["", id, "unpause"]) => {
                if let Some(acc) = st
                    .accounts
                    .iter_mut()
                    .find(|a| a["account_id"].as_str() == Some(*id))
                {
                    acc["state"] = json!("ready");
                    acc["status"] = json!("ready");
                }
                (200, json!({}))
            }
            ("POST", ["", id, "leave"]) | ("DELETE", ["", id]) => {
                st.accounts
                    .retain(|a| a["account_id"].as_str() != Some(*id));
                (200, json!({}))
            }
            ("PATCH", ["", id, "policy"]) => {
                let acc = st
                    .accounts
                    .iter()
                    .find(|a| a["account_id"].as_str() == Some(*id))
                    .cloned()
                    .unwrap_or_else(|| json!({ "account_id": id }));
                (200, json!({ "account": acc, "policy": req.body }))
            }
            ("POST", ["", id, "reset"]) => {
                let mut updated = codex_seat(id);
                if let Some(acc) = st
                    .accounts
                    .iter_mut()
                    .find(|a| a["account_id"].as_str() == Some(*id))
                {
                    acc["state"] = json!("ready");
                    acc["status"] = json!("ready");
                    updated = acc.clone();
                }
                (
                    200,
                    json!({
                        "account": updated,
                        "remaining_credits": 1
                    }),
                )
            }
            ("POST", ["", "invites", _invite_id, "accept"]) => {
                if let Some(ref prov) = st.accept_provider {
                    let mut seat = codex_seat("fixture-accepted");
                    seat["provider"] = json!(prov);
                    seat["is_owner"] = json!(false);
                    if !st
                        .accounts
                        .iter()
                        .any(|a| a["account_id"] == seat["account_id"])
                    {
                        st.accounts.push(seat.clone());
                    }
                    (200, json!({ "account": seat }))
                } else {
                    (200, json!({ "ok": true }))
                }
            }
            ("POST", ["", "lease"]) => {
                let skip: Vec<&str> = req.body["skip_account_ids"]
                    .as_array()
                    .map(|arr| arr.iter().filter_map(Value::as_str).collect())
                    .unwrap_or_default();
                let preferred_label = req.body["preferred_label"].as_str();
                let current_id = req.body["current_account_id"].as_str();
                let allow_cooling = req.body["allow_cooling"].as_bool() == Some(true);
                let eligible = |a: &&Value| {
                    let aid = a["account_id"].as_str().unwrap_or("");
                    let state = a["state"].as_str().unwrap_or("ready");
                    a["provider"].as_str() == Some("codex")
                        && !skip.contains(&aid)
                        && (state == "ready" || (allow_cooling && state == "cooling"))
                };
                let picked = preferred_label
                    .and_then(|lbl| {
                        st.accounts
                            .iter()
                            .find(|a| a["label"].as_str() == Some(lbl) && eligible(a))
                    })
                    .or_else(|| {
                        current_id.and_then(|cid| {
                            st.accounts
                                .iter()
                                .find(|a| a["account_id"].as_str() == Some(cid) && eligible(a))
                        })
                    })
                    .or_else(|| st.accounts.iter().find(eligible))
                    .cloned();
                let Some(acc) = picked else {
                    return (
                        200,
                        json!({ "state": "all_cooling", "wake_at": "2030-01-01T01:00:00Z" }),
                    );
                };
                st.next_lease += 1;
                let lid = format!("fixture-codex-lease-{}", st.next_lease);
                let paid = st.paid && req.body["allow_paid_credits"].as_bool() != Some(false);
                let billing = if paid { "paid_credits" } else { "included" };
                let grant = format!("pddg_{lid}_synthetic");
                let mut reply = json!({
                    "state": "leased",
                    "account": acc,
                    "lease": {
                        "lease_id": lid,
                        "delivery_mode": "gateway_grant",
                        "codex_gateway_token": grant,
                        "codex_gateway_url": format!("{}/v1/accounts/codex-gateway/{lid}", self.origin),
                        "codex_backend_api_url": format!("{}/v1/accounts/codex-gateway/backend-api", self.origin),
                        "expires_at": "2030-01-01T00:30:00Z",
                        "auto_rotate": req.body["auto_rotate"].as_bool().unwrap_or(true),
                        "plan_type": "team",
                        "billing_mode": billing,
                    }
                });
                if paid {
                    reply["billing_mode"] = json!("paid_credits");
                }
                (200, reply)
            }
            ("POST", ["", "leases", _lid, "release"]) => (200, json!({ "ok": true })),
            ("POST", ["", "leases", _lid, "heartbeat"]) => {
                (200, json!({ "expires_at": "2030-01-01T00:40:00Z" }))
            }
            _ => (404, json!({ "detail": "Not Found" })),
        }
    }

    fn requests(&self) -> Vec<RecordedReq> {
        self.state.lock().unwrap().requests.clone()
    }

    fn posts_to(&self, path: &str) -> Vec<Value> {
        self.requests()
            .into_iter()
            .filter(|r| r.method == "POST" && r.path == path)
            .map(|r| r.body)
            .collect()
    }
}

fn codex_seat(name: &str) -> Value {
    json!({
        "account_id": name,
        "label": name,
        "provider": "codex",
        "state": "ready",
        "status": "ready",
        "is_owner": true,
        "interpreter_enabled": true,
        "reset_credits_available": 2
    })
}

struct ChildGuard(Option<Child>);

impl ChildGuard {
    fn new(child: Child) -> Self {
        Self(Some(child))
    }

    fn id(&self) -> u32 {
        self.0.as_ref().expect("active child").id()
    }

    fn wait(&mut self) -> std::io::Result<ExitStatus> {
        self.0.take().expect("active child").wait()
    }
}

impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn spawn_isolated_sleeper() -> ChildGuard {
    ChildGuard::new(
        Command::new("sleep")
            .arg("20")
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    )
}

struct CodexSandbox {
    _dir: TempDir,
    root: PathBuf,
    home: PathBuf,
    env: BTreeMap<String, String>,
}

impl CodexSandbox {
    fn new(cloud: &CodexFakeCloud) -> Self {
        let dir = tempdir().unwrap();
        let root = dir.path().to_path_buf();
        let home = root.join("home");
        let state = root.join("state");
        let rt_root = root.join("codex-runtime");
        fs::create_dir_all(home.join(".codex")).unwrap();
        fs::create_dir_all(&state).unwrap();
        fs::create_dir_all(&rt_root).unwrap();
        #[cfg(unix)]
        {
            fs::set_permissions(&state, fs::Permissions::from_mode(0o700)).unwrap();
            fs::set_permissions(&rt_root, fs::Permissions::from_mode(0o700)).unwrap();
        }
        fs::write(
            home.join(".codex/auth.json"),
            r#"{"tokens":{"access_token":"personal-codex-token","refresh_token":"personal-refresh"}}"#,
        )
        .unwrap();
        let stub_codex = root.join("bin/codex");
        fs::create_dir_all(stub_codex.parent().unwrap()).unwrap();
        fs::write(&stub_codex, "#!/bin/sh\nexit 0\n").unwrap();
        #[cfg(unix)]
        fs::set_permissions(&stub_codex, fs::Permissions::from_mode(0o755)).unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".into(), home.display().to_string());
        env.insert("PDD_STATE_DIR".into(), state.display().to_string());
        env.insert(
            "PDD_CODEX_RUNTIME_ROOT".into(),
            rt_root.display().to_string(),
        );
        env.insert("PDD_CODEX_BIN".into(), stub_codex.display().to_string());
        env.insert("PDD_ACCOUNTS_URL".into(), cloud.origin.clone());
        env.insert("PDD_TOKEN".into(), "synthetic-gh-token".into());
        env.insert(
            "PATH".into(),
            format!("{}:/usr/bin:/bin", root.join("bin").display()),
        );
        Self {
            _dir: dir,
            root,
            home,
            env,
        }
    }

    fn bin(&self, name: &str, script: &str) -> PathBuf {
        let p = self.root.join("bin").join(name);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, script).unwrap();
        #[cfg(unix)]
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        p
    }

    fn cli(&self, cmd: &str, operands: &[&str], flags: &[(&str, &str)]) -> (i32, String) {
        let operands: Vec<String> = operands.iter().map(|s| (*s).to_string()).collect();
        let mut options = BTreeMap::new();
        for (k, v) in flags {
            let val = if v.is_empty() {
                AccountsOptionValue::Flag(true)
            } else {
                AccountsOptionValue::Text((*v).to_string())
            };
            options.insert((*k).to_string(), val);
        }
        let res = run_accounts_cli(&AccountsCliInput {
            command_id: cmd,
            operands: &operands,
            options: &options,
            cwd: &self.root,
            env: &self.env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stdin_text: None,
        });
        (res.exit_code(), res.message().to_string())
    }
}

fn seed_shared_lease(
    env: &BTreeMap<String, String>,
    origin: &str,
    lease_id: &str,
    account_id: &str,
    selected_account_id: Option<&str>,
    live_pid: Option<(u32, Option<&str>)>,
    billing_mode: &str,
) -> PathBuf {
    let shared = shared_codex_runtime_dir_path(env, None, None);
    let pids = shared.join("pids");
    fs::create_dir_all(&pids).unwrap();
    #[cfg(unix)]
    {
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();
        fs::set_permissions(&pids, fs::Permissions::from_mode(0o700)).unwrap();
    }
    if let Some((pid, holder_lease)) = live_pid {
        let mut rec = json!({ "pid": pid, "started_at": "2030-01-01T00:00:00Z" });
        if let Some(lid) = holder_lease {
            rec["lease_id"] = json!(lid);
        }
        fs::write(pids.join(pid.to_string()), rec.to_string()).unwrap();
    }
    fs::write(
        shared.join("auth.json"),
        json!({ "tokens": { "access_token": format!("pddg_{lease_id}_tok"), "refresh_token": "" } })
            .to_string(),
    )
    .unwrap();
    let mut meta = json!({
        "lease_id": lease_id,
        "account_id": account_id,
        "label": account_id,
        "backend_api_url": format!("{origin}/v1/accounts/codex-gateway/backend-api"),
        "native_backend_api": true,
        "expires_at": "2030-01-01T00:30:00Z",
        "delivery_mode": "gateway_grant",
        "auto_rotate": true,
        "obtained_at": "2030-01-01T00:00:00Z",
        "last_heartbeat_at": "2030-01-01T00:00:00Z",
        "billing_mode": billing_mode,
    });
    if let Some(sel) = selected_account_id {
        meta["selected_account_id"] = json!(sel);
    }
    fs::write(shared.join("lease.json"), meta.to_string()).unwrap();
    shared
}

#[test]
fn codex_seat_mutations_invalidate_shared_lease_and_preserve_live_sibling_auth() {
    let personal_before =
        r#"{"tokens":{"access_token":"personal-codex-token","refresh_token":"personal-refresh"}}"#;
    struct MutationCase<'a> {
        cmd: &'a str,
        operands: &'a [&'a str],
        flags: &'a [(&'a str, &'a str)],
        accept_prov: Option<&'a str>,
    }
    let cases = [
        MutationCase {
            cmd: "pause",
            operands: &["fixture-a"],
            flags: &[("--provider", "codex")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "unpause",
            operands: &["fixture-a"],
            flags: &[("--provider", "codex")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "leave",
            operands: &["fixture-a"],
            flags: &[("--provider", "codex")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "remove",
            operands: &["fixture-a"],
            flags: &[("--provider", "codex")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "use",
            operands: &["fixture-b"],
            flags: &[("--provider", "codex")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "next",
            operands: &[],
            flags: &[("--provider", "codex")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "accept",
            operands: &["inv_codex_1"],
            flags: &[],
            accept_prov: Some("codex"),
        },
        MutationCase {
            cmd: "accept",
            operands: &["inv_unknown_1"],
            flags: &[],
            accept_prov: None,
        },
        MutationCase {
            cmd: "policy",
            operands: &["fixture-a"],
            flags: &[("--provider", "codex"), ("--extra-credits", "off")],
            accept_prov: None,
        },
        MutationCase {
            cmd: "reset",
            operands: &["fixture-a"],
            flags: &[("--provider", "codex"), ("--yes", "")],
            accept_prov: None,
        },
    ];

    for MutationCase {
        cmd,
        operands,
        flags,
        accept_prov,
    } in &cases
    {
        let mut first = codex_seat("fixture-a");
        if *cmd == "leave" {
            first["is_owner"] = json!(false);
        }
        let cloud = CodexFakeCloud::start(vec![first, codex_seat("fixture-b")]);
        cloud.state.lock().unwrap().accept_provider = accept_prov.map(str::to_string);
        let sb = CodexSandbox::new(&cloud);
        let (use_code, use_msg) =
            sb.cli("accounts.use", &["fixture-a"], &[("--provider", "codex")]);
        assert_eq!(use_code, 0, "{cmd} setup use: {use_msg}");

        let sibling = spawn_isolated_sleeper();
        let shared = seed_shared_lease(
            &sb.env,
            &cloud.origin,
            "lease-old",
            "fixture-a",
            Some("fixture-a"),
            Some((sibling.id(), Some("lease-old"))),
            "included",
        );
        let pin_dir = PathBuf::from(&sb.env["PDD_CODEX_RUNTIME_ROOT"]).join("pdd-codex-pin-keep");
        fs::create_dir_all(&pin_dir).unwrap();
        fs::write(pin_dir.join("lease.json"), r#"{"lease_id":"pin-keep"}"#).unwrap();

        let (code, msg) = sb.cli(&format!("accounts.{cmd}"), operands, flags);
        assert_eq!(code, 0, "{cmd}: {msg}");
        assert!(
            !shared.join("lease.json").exists(),
            "{cmd} must unlink shared codex lease.json"
        );
        assert!(
            shared.join("auth.json").exists(),
            "{cmd} must preserve auth.json while a live sibling pdd-codex process runs"
        );
        assert!(
            pin_dir.join("lease.json").exists(),
            "{cmd} must never touch pinned codex leases"
        );
        assert_eq!(
            fs::read_to_string(sb.home.join(".codex/auth.json")).unwrap(),
            personal_before,
            "{cmd} must never touch personal ~/.codex/auth.json"
        );

        if matches!(*cmd, "pause" | "leave" | "remove" | "use" | "next") {
            let next = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
            assert!(!next.reused(), "{cmd}: expected fresh lease");
            assert_eq!(next.label(), Some("fixture-b"), "{cmd}");
            release_shared_codex_session(
                next.runtime_dir(),
                std::process::id(),
                &sb.root,
                &sb.env,
                None,
            );
        }

        drop(sibling);
    }
}

#[test]
fn codex_import_replace_and_legacy_delete_clear_shared_codex_cache() {
    let cloud = CodexFakeCloud::start(vec![codex_seat("fixture-a")]);
    let sb = CodexSandbox::new(&cloud);
    let src_auth = sb.root.join("import-auth.json");
    fs::write(
        &src_auth,
        json!({
            "tokens": {
                "access_token": "synthetic-access",
                "refresh_token": "synthetic-refresh",
                "id_token": "synthetic-id",
                "account_id": "acct-sub"
            }
        })
        .to_string(),
    )
    .unwrap();
    let shared = seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-old",
        "fixture-a",
        Some("fixture-a"),
        None,
        "included",
    );
    let (code, msg) = sb.cli(
        "accounts.import",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "fixture-a"),
            ("--replace", ""),
            ("--from", &src_auth.display().to_string()),
        ],
    );
    assert_eq!(code, 0, "import --replace: {msg}");
    assert!(!shared.join("lease.json").exists());
    assert!(!shared.join("auth.json").exists());

    // Legacy 405 -> DELETE -> 409 recreation failure still clears the shared Codex cache.
    {
        let mut st = cloud.state.lock().unwrap();
        st.replacement_error = Some((405, json!({ "detail": "Method Not Allowed" })));
        st.enrollment_error = Some((409, json!({ "detail": "Duplicate label" })));
    }
    fs::write(
        &src_auth,
        json!({
            "tokens": {
                "access_token": "synthetic-access-2",
                "refresh_token": "synthetic-refresh-2",
                "id_token": "synthetic-id-2",
                "account_id": "acct-sub"
            }
        })
        .to_string(),
    )
    .unwrap();
    let shared2 = seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-old-2",
        "fixture-a",
        Some("fixture-a"),
        None,
        "included",
    );
    let (code2, msg2) = sb.cli(
        "accounts.import",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "fixture-a"),
            ("--replace", ""),
            ("--from", &src_auth.display().to_string()),
        ],
    );
    assert_eq!(code2, 1, "{msg2}");
    assert!(msg2.contains("was removed"), "{msg2}");
    assert!(!shared2.join("lease.json").exists());
    assert!(!shared2.join("auth.json").exists());
}

#[test]
fn codex_old_holder_exit_releases_its_own_lease_and_keeps_replacement_shareable() {
    let cloud = CodexFakeCloud::start(vec![codex_seat("fixture-a"), codex_seat("fixture-b")]);
    let mut sb = CodexSandbox::new(&cloud);
    let ready1 = sb.root.join("ready-1");
    let stop1 = sb.root.join("stop-1");
    let ready2 = sb.root.join("ready-2");
    let stop2 = sb.root.join("stop-2");
    let fake_codex = sb.bin(
        "codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ] && [ "$2" = "daemon" ] && [ "$3" = "stop" ]; then
  exit 0
fi
if [ -n "$FIXTURE_READY" ]; then
  touch "$FIXTURE_READY"
fi
if [ -n "$FIXTURE_STOP" ]; then
  while [ ! -e "$FIXTURE_STOP" ]; do sleep 0.05; done
fi
exit 0
"#,
    );
    sb.env
        .insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());
    sb.env
        .insert("PDD_CODEX_WARM_LEASE_GRACE_SECONDS".into(), "0".into());

    let (code, msg) = sb.cli("accounts.use", &["fixture-a"], &[("--provider", "codex")]);
    assert_eq!(code, 0, "{msg}");

    // Launch Window 1 on fixture-a.
    let mut env1 = sb.env.clone();
    env1.insert("FIXTURE_READY".into(), ready1.display().to_string());
    env1.insert("FIXTURE_STOP".into(), stop1.display().to_string());
    let mut win1 = ChildGuard::new(
        Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
            .env_clear()
            .envs(&env1)
            .current_dir(&sb.root)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let deadline = Instant::now() + Duration::from_secs(8);
    while !ready1.exists() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(20));
    }
    assert!(ready1.exists(), "Window 1 did not start");
    let shared = shared_codex_runtime_dir_path(&sb.env, None, None);
    let lease1: Value =
        serde_json::from_slice(&fs::read(shared.join("lease.json")).unwrap()).unwrap();
    let lease1_id = lease1["lease_id"].as_str().unwrap().to_string();
    assert_eq!(lease1["account_id"], "fixture-a");

    // Pause fixture-a while Window 1 is still open.
    let (pcode, pmsg) = sb.cli("accounts.pause", &["fixture-a"], &[("--provider", "codex")]);
    assert_eq!(pcode, 0, "{pmsg}");
    assert!(!shared.join("lease.json").exists());
    assert!(shared.join("auth.json").exists());

    // Launch Window 2 -> acquires fresh lease on fixture-b.
    let mut env2 = sb.env.clone();
    env2.insert("FIXTURE_READY".into(), ready2.display().to_string());
    env2.insert("FIXTURE_STOP".into(), stop2.display().to_string());
    let mut win2 = ChildGuard::new(
        Command::new(env!("CARGO_BIN_EXE_pdd-codex"))
            .env_clear()
            .envs(&env2)
            .current_dir(&sb.root)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let deadline2 = Instant::now() + Duration::from_secs(8);
    while !ready2.exists() && Instant::now() < deadline2 {
        thread::sleep(Duration::from_millis(20));
    }
    assert!(ready2.exists(), "Window 2 did not start");
    let lease2: Value =
        serde_json::from_slice(&fs::read(shared.join("lease.json")).unwrap()).unwrap();
    let lease2_id = lease2["lease_id"].as_str().unwrap().to_string();
    assert_eq!(lease2["account_id"], "fixture-b");
    assert_ne!(lease2_id, lease1_id);

    // Stop Window 1: Cloud must release lease1_id while lease2_id remains cached and shareable.
    fs::write(&stop1, "").unwrap();
    assert!(win1.wait().unwrap().success());
    let releases: Vec<String> = cloud
        .requests()
        .into_iter()
        .filter(|r| r.path.ends_with("/release"))
        .map(|r| r.path)
        .collect();
    assert_eq!(
        releases,
        vec![format!("/v1/accounts/leases/{lease1_id}/release")]
    );
    let after_win1: Value =
        serde_json::from_slice(&fs::read(shared.join("lease.json")).unwrap()).unwrap();
    assert_eq!(after_win1["lease_id"], lease2_id);

    // Window 3 reuses lease2_id with zero extra POST /v1/accounts/lease requests.
    let lease_count_before = cloud.posts_to("/v1/accounts/lease").len();
    let win3 = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
    assert!(win3.reused());
    assert_eq!(win3.lease_id(), Some(lease2_id.as_str()));
    assert_eq!(
        cloud.posts_to("/v1/accounts/lease").len(),
        lease_count_before
    );
    assert_eq!(
        release_shared_codex_session(
            win3.runtime_dir(),
            std::process::id(),
            &sb.root,
            &sb.env,
            None
        ),
        None
    );

    // Stop Window 2: last holder of lease2_id cleans up and releases lease2_id.
    fs::write(&stop2, "").unwrap();
    assert!(win2.wait().unwrap().success());
    assert!(!shared.join("lease.json").exists());
    assert!(!shared.join("auth.json").exists());
    let final_releases: Vec<String> = cloud
        .requests()
        .into_iter()
        .filter(|r| r.path.ends_with("/release"))
        .map(|r| r.path)
        .collect();
    assert_eq!(
        final_releases,
        vec![
            format!("/v1/accounts/leases/{lease1_id}/release"),
            format!("/v1/accounts/leases/{lease2_id}/release"),
        ]
    );
}

#[test]
fn codex_stale_local_state_orphan_fallback_and_credit_veto() {
    let mut cooling_a = codex_seat("fixture-a");
    cooling_a["state"] = json!("cooling");
    let cloud = CodexFakeCloud::start(vec![
        cooling_a,
        codex_seat("fixture-b"),
        codex_seat("fixture-c"),
    ]);
    let sb = CodexSandbox::new(&cloud);

    // 1. Orphaned lease with 20+ minutes left (no live PID) refreshes cleanly.
    let shared = seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-orphan",
        "fixture-b",
        Some("fixture-b"),
        None,
        "included",
    );
    let fresh = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
    assert!(!fresh.reused());
    assert_ne!(fresh.lease_id(), Some("lease-orphan"));
    release_shared_codex_session(&shared, std::process::id(), &sb.root, &sb.env, None);

    // 2. Legitimate fallback (selected=fixture-a cooling, leased=fixture-b) IS reused while sibling is live.
    let (ucode, umsg) = sb.cli("accounts.use", &["fixture-b"], &[("--provider", "codex")]);
    assert_eq!(ucode, 0, "{umsg}");
    let sibling = spawn_isolated_sleeper();
    seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-fallback",
        "fixture-c",
        Some("fixture-b"),
        Some((sibling.id(), Some("lease-fallback"))),
        "included",
    );
    let count_before = cloud.posts_to("/v1/accounts/lease").len();
    let reused = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
    assert!(reused.reused());
    assert_eq!(reused.lease_id(), Some("lease-fallback"));
    assert_eq!(cloud.posts_to("/v1/accounts/lease").len(), count_before);
    release_shared_codex_session(&shared, std::process::id(), &sb.root, &sb.env, None);

    // 3. Selection changed in accounts-state.json while sibling is live -> unlinks stale lease and refreshes!
    let (ucode2, umsg2) = sb.cli("accounts.use", &["fixture-c"], &[("--provider", "codex")]);
    assert_eq!(ucode2, 0, "{umsg2}");
    // Re-seed as if cache invalidation had not run yet (still says selected_account_id: fixture-b).
    seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-old-sel",
        "fixture-b",
        Some("fixture-b"),
        Some((sibling.id(), Some("lease-old-sel"))),
        "included",
    );
    let switched = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
    assert!(!switched.reused());
    assert_eq!(switched.label(), Some("fixture-c"));
    release_shared_codex_session(&shared, std::process::id(), &sb.root, &sb.env, None);

    // 4. Local reauth mark invalidates reuse even while sibling is live.
    seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-reauth",
        "fixture-c",
        Some("fixture-c"),
        Some((sibling.id(), Some("lease-reauth"))),
        "included",
    );
    mark_local_account_reauth_required("fixture-c", &sb.env, None).unwrap();
    let after_reauth = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
    assert!(!after_reauth.reused());
    assert_ne!(after_reauth.lease_id(), Some("lease-reauth"));
    release_shared_codex_session(&shared, std::process::id(), &sb.root, &sb.env, None);

    // 5. Orphaned replacement lease-b while only an older sibling holding lease-a is alive:
    // live_session_seats must NOT attribute lease-b to lease-a's holder, and acquire refreshes.
    seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-orphan-b",
        "fixture-b",
        Some("fixture-b"),
        Some((sibling.id(), Some("lease-older-a"))),
        "included",
    );
    assert!(!live_session_seats(&sb.env, 1_800_000_000_000).contains_key("codex"));
    let replaced_orphan = acquire_shared_codex_session(&sb.root, &sb.env, None).unwrap();
    assert!(!replaced_orphan.reused());
    assert_ne!(replaced_orphan.lease_id(), Some("lease-orphan-b"));
    release_shared_codex_session(&shared, std::process::id(), &sb.root, &sb.env, None);

    // 6. Paid-credits cache veto via --no-credits + pinned --account leaves shared cache untouched.
    cloud.state.lock().unwrap().paid = true;
    seed_shared_lease(
        &sb.env,
        &cloud.origin,
        "lease-paid",
        "fixture-b",
        Some("fixture-c"),
        Some((sibling.id(), Some("lease-paid"))),
        "paid_credits",
    );
    // Align selected_account_id so only paid_credits triggers veto.
    let mut lease_val: Value =
        serde_json::from_slice(&fs::read(shared.join("lease.json")).unwrap()).unwrap();
    lease_val["selected_account_id"] = json!("fixture-c");
    fs::write(shared.join("lease.json"), lease_val.to_string()).unwrap();
    let orig_bytes = fs::read(shared.join("lease.json")).unwrap();

    let mut stderr = Vec::new();
    let pin_code = run_pdd_codex_cli_with_tty(
        &["--account".into(), "fixture-b".into()],
        &sb.root,
        &sb.env,
        &mut Vec::new(),
        &mut stderr,
        false,
    );
    assert_eq!(pin_code, 0, "{}", String::from_utf8_lossy(&stderr));
    assert_eq!(fs::read(shared.join("lease.json")).unwrap(), orig_bytes);

    let mut stderr2 = Vec::new();
    let no_cred_code = run_pdd_codex_cli_with_tty(
        &["--no-credits".into()],
        &sb.root,
        &sb.env,
        &mut Vec::new(),
        &mut stderr2,
        false,
    );
    assert_eq!(no_cred_code, 0, "{}", String::from_utf8_lossy(&stderr2));
    let last_lease_req = cloud.posts_to("/v1/accounts/lease").pop().unwrap();
    assert_eq!(last_lease_req["allow_paid_credits"], false);

    drop(sibling);
}
