//! Loopback Cloud and sandbox for the account integration tests.

use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::{tempdir, TempDir};

// ---------------------------------------------------------------------------
// Fake PDD Cloud with a small in-memory account list
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct Req {
    pub method: String,
    pub path: String,
    pub body: Value,
}

#[derive(Default)]
pub struct CloudState {
    pub accounts: Vec<Value>,
    requests: Vec<Req>,
    next_id: usize,
    pub replacement_error: Option<(u16, Value)>,
    pub enrollment_error: Option<(u16, Value)>,
    pub paid: bool,
}

#[derive(Clone)]
pub struct FakeCloud {
    origin: String,
    pub state: Arc<Mutex<CloudState>>,
}

impl FakeCloud {
    pub fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(CloudState {
            accounts,
            ..CloudState::default()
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
            let mut h = String::new();
            if reader.read_line(&mut h).unwrap_or(0) == 0 || h.trim().is_empty() {
                break;
            }
            if let Some((k, v)) = h.split_once(':') {
                if k.trim().eq_ignore_ascii_case("content-length") {
                    len = v.trim().parse().unwrap_or(0);
                }
            }
        }
        let mut buf = vec![0u8; len];
        let _ = reader.read_exact(&mut buf);
        let req = Req {
            method,
            path,
            body: serde_json::from_slice(&buf).unwrap_or(Value::Null),
        };
        let (status, payload) = self.route(&req);
        let (text, content_type) = match payload.as_str() {
            Some(text) => (text.to_string(), "text/plain"),
            None => (payload.to_string(), "application/json"),
        };
        let _ = write!(
            stream,
            "HTTP/1.1 {status} X\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
            text.len()
        );
    }

    fn route(&self, req: &Req) -> (u16, Value) {
        let mut st = self.state.lock().unwrap();
        st.requests.push(req.clone());
        let path = req.path.split('?').next().unwrap_or("");
        let segs: Vec<&str> = path.trim_start_matches("/v1/accounts").split('/').collect();
        match (req.method.as_str(), segs.as_slice()) {
            ("GET", ["", "upload-public-key"]) => (200, json!({ "enabled": false })),
            ("GET", [""]) => (
                200,
                json!({ "accounts": st.accounts, "pending_invites": [] }),
            ),
            ("POST", [""]) => {
                if let Some(error) = st.enrollment_error.clone() {
                    return error;
                }
                let (provider, label) = (&req.body["provider"], &req.body["label"]);
                let taken = st
                    .accounts
                    .iter()
                    .any(|a| &a["provider"] == provider && &a["label"] == label);
                if taken {
                    return (
                        409,
                        json!({ "detail": { "code": "duplicate_label", "message": "label already exists" } }),
                    );
                }
                st.next_id += 1;
                let acc = json!({
                    "account_id": format!("acc_{}", st.next_id), "label": label, "provider": provider,
                    "state": "ready", "is_owner": true, "bundle": req.body["bundle"],
                });
                st.accounts.push(acc.clone());
                (201, json!({ "account": acc }))
            }
            ("POST", ["", "lease"]) => {
                let skip: Vec<Value> = req.body["skip_account_ids"]
                    .as_array()
                    .cloned()
                    .unwrap_or_default();
                let ready = st.accounts.iter().filter(|a| {
                    a["provider"] == req.body["provider"]
                        && a["state"] == "ready"
                        && !skip.contains(&a["account_id"])
                });
                let pick = ready
                    .clone()
                    .find(|a| {
                        a["label"] == req.body["preferred_label"]
                            || a["account_id"] == req.body["current_account_id"]
                    })
                    .or_else(|| ready.into_iter().next());
                let origin = &self.origin;
                match pick {
                    Some(acc) => {
                        let id = format!(
                            "lse_{}_{}",
                            acc["account_id"].as_str().unwrap(),
                            st.requests.len()
                        );
                        let billing = if st.paid && req.body["allow_paid_credits"] != false {
                            "paid_credits"
                        } else {
                            "included"
                        };
                        (
                            200,
                            json!({
                                "state": "leased", "account": acc, "billing_mode": billing,
                                "lease": {
                                    "lease_id": id, "expires_at": "2099-01-01T00:00:00Z",
                                    "delivery_mode": "gateway_grant", "gateway_bearer_token": "pddg_synthetic_fixture",
                                    "codex_gateway_url": format!("{origin}/v1/codex-gateway"),
                                    "anthropic_base_url": format!("{origin}/v1/claude-gateway/{id}"),
                                    "agy_gateway_url": format!("{origin}/v1/agy-gateway/{id}"),
                                },
                            }),
                        )
                    }
                    None => (404, json!({ "detail": "no_ready_account" })),
                }
            }
            ("DELETE", ["", id]) => {
                st.accounts.retain(|a| a["account_id"] != *id);
                (200, json!({ "deleted": true }))
            }
            ("POST", ["", id, "credentials"]) => {
                if let Some(error) = st.replacement_error.clone() {
                    return error;
                }
                let acc = st
                    .accounts
                    .iter_mut()
                    .find(|a| a["account_id"] == *id)
                    .unwrap();
                acc["bundle"] = req.body["bundle"].clone();
                if let Some(enabled) = req.body.get("interpreter_enabled") {
                    acc["interpreter_enabled"] = enabled.clone();
                }
                acc["state"] = json!("ready");
                (200, json!({ "account": acc, "replaced": true }))
            }
            ("POST", ["", id, "leave"]) => {
                st.accounts.retain(|a| a["account_id"] != *id);
                (200, json!({ "left": true }))
            }
            ("POST", ["", "invites", "inv_fixture", "accept"]) => {
                (200, json!({ "account": st.accounts[0] }))
            }
            ("POST", ["", "invites", "inv_unknown", "accept"]) => (200, json!({})),
            ("POST", ["", id, action @ ("pause" | "unpause")]) => {
                let new_state = if *action == "pause" {
                    "paused"
                } else {
                    "ready"
                };
                let acc = st.accounts.iter_mut().find(|a| a["account_id"] == *id);
                match acc {
                    Some(a) => {
                        a["state"] = json!(new_state);
                        (200, json!({ "account": a.clone() }))
                    }
                    None => (404, json!({ "detail": "not_found" })),
                }
            }
            ("GET", ["", _, "log"]) => (200, json!({ "entries": [] })),
            _ => (200, json!({ "ok": true })),
        }
    }

    pub fn requests(&self) -> Vec<Req> {
        self.state.lock().unwrap().requests.clone()
    }

    pub fn accounts(&self) -> Vec<Value> {
        self.state.lock().unwrap().accounts.clone()
    }

    pub fn posts_to(&self, path: &str) -> Vec<Value> {
        self.requests()
            .into_iter()
            .filter(|r| r.method == "POST" && r.path == path)
            .map(|r| r.body)
            .collect()
    }
}

pub struct Sandbox {
    _tmp: TempDir,
    pub root: PathBuf,
    pub home: PathBuf,
    pub env: BTreeMap<String, String>,
}

impl Sandbox {
    pub fn new(cloud: &FakeCloud) -> Self {
        let tmp = tempdir().unwrap();
        let root = tmp.path().to_path_buf();
        let (home, state, bin) = (root.join("home"), root.join("state"), root.join("bin"));
        for d in [&home, &state, &bin] {
            fs::create_dir_all(d).unwrap();
        }
        let path = format!(
            "{}:{}",
            bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let env = [
            ("HOME", home.display().to_string()),
            ("PDD_STATE_DIR", state.display().to_string()),
            ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
            ("PDD_TOKEN", "ghp_fake_cloud_bearer_0000".to_string()),
            ("PATH", path),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
        Self {
            _tmp: tmp,
            root,
            home,
            env,
        }
    }

    pub fn bin(&self, name: &str, body: &str) -> PathBuf {
        let p = self.root.join("bin").join(name);
        fs::write(&p, body).unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        p
    }

    pub fn cli(&self, cmd: &str, operands: &[&str], opts: &[(&str, &str)]) -> (i32, String) {
        self.cli_tty(cmd, operands, opts, false, Some(""))
    }

    pub fn cli_tty(
        &self,
        cmd: &str,
        operands: &[&str],
        opts: &[(&str, &str)],
        tty: bool,
        stdin_text: Option<&str>,
    ) -> (i32, String) {
        let ops: Vec<String> = operands.iter().map(|s| (*s).to_string()).collect();
        let options: BTreeMap<String, AccountsOptionValue> = opts
            .iter()
            .map(|(k, v)| {
                let val = if v.is_empty() {
                    AccountsOptionValue::Flag(true)
                } else {
                    AccountsOptionValue::Text((*v).to_string())
                };
                ((*k).to_string(), val)
            })
            .collect();
        let res = run_accounts_cli(&AccountsCliInput {
            command_id: cmd,
            operands: &ops,
            options: &options,
            cwd: &self.root,
            env: &self.env,
            stdin_is_tty: tty,
            stdout_is_tty: tty,
            stdin_text,
        });
        (res.exit_code(), res.message().to_string())
    }
}

pub fn write_json(path: &Path, value: &Value) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, value.to_string()).unwrap();
}

pub fn claude_seat(id: &str) -> Value {
    json!({ "account_id": id, "label": id, "provider": "claude", "state": "ready", "is_owner": true })
}
