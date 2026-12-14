//! Ports of JS accounts tests whose behavior had no Rust test yet:
//! `test/cloud-tool-subcommands.test.mjs` (legacy wrappers), `test/accounts-claude-import.test.mjs`,
//! `test/accounts-cli-ux-and-security.test.mjs` (#3494/#3495), `test/cloud-accounts.test.mjs`,
//! `test/login-pool.test.mjs`, `test/pdd-claude.test.mjs` and `test/pdd-codex.test.mjs`.
//! Everything runs against a loopback fake PDD Cloud and fake tool scripts.

use pdd_accounts::cli::enroll::extract_isolated_claude_setup_token;
use pdd_accounts::cli::format::{derive_email_base_label, next_disambiguated_label};
use pdd_accounts::cli::import_auth::{detect_import_provider, read_claude_token_from_path};
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::classify::{
    classify_lease_failure_text, classify_rate_limit_failure, is_reauth_required_account,
    is_reauth_required_error, is_reauth_required_text, LeaseFailureKind,
};
use pdd_accounts::cloud::state::{
    mark_local_account_reauth_required, read_cloud_accounts_state, write_cloud_accounts_state,
    StateUpdate,
};
use pdd_accounts::config::codex_gateway::{
    build_codex_gateway_cli_args, resolve_effective_sqlite_home, sync_managed_codex_home_links,
    CodexGatewayCliArgsInput,
};
use pdd_accounts::config::codex_mirror::build_codex_home_mirror_cli_args;
use pdd_accounts::config::local_pool::{load_login_pool, resolve_pool_path};
use pdd_accounts::core::types::{base64url_encode, CloudAccountsError};
use pdd_accounts::leases::{exhaust_cloud_pool_login, ExhaustCloudPoolOptions};
use pdd_accounts::wrappers::claude::{
    acquire_shared_claude_session, release_shared_claude_session, run_pdd_claude_cli,
    shared_claude_runtime_dir,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::{tempdir, TempDir};

// ---------------------------------------------------------------------------
// Fake PDD Cloud with a small in-memory account list
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct Req {
    method: String,
    path: String,
    body: Value,
}

#[derive(Default)]
struct CloudState {
    accounts: Vec<Value>,
    requests: Vec<Req>,
    next_id: usize,
    replacement_error: Option<(u16, Value)>,
    enrollment_error: Option<(u16, Value)>,
    paid: bool,
}

#[derive(Clone)]
struct FakeCloud {
    origin: String,
    state: Arc<Mutex<CloudState>>,
}

impl FakeCloud {
    fn start(accounts: Vec<Value>) -> Self {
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

    fn requests(&self) -> Vec<Req> {
        self.state.lock().unwrap().requests.clone()
    }

    fn accounts(&self) -> Vec<Value> {
        self.state.lock().unwrap().accounts.clone()
    }

    fn posts_to(&self, path: &str) -> Vec<Value> {
        self.requests()
            .into_iter()
            .filter(|r| r.method == "POST" && r.path == path)
            .map(|r| r.body)
            .collect()
    }
}

struct Sandbox {
    _tmp: TempDir,
    root: PathBuf,
    home: PathBuf,
    env: BTreeMap<String, String>,
}

impl Sandbox {
    fn new(cloud: &FakeCloud) -> Self {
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

    fn bin(&self, name: &str, body: &str) -> PathBuf {
        let p = self.root.join("bin").join(name);
        fs::write(&p, body).unwrap();
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        p
    }

    fn cli(&self, cmd: &str, operands: &[&str], opts: &[(&str, &str)]) -> (i32, String) {
        self.cli_tty(cmd, operands, opts, false, Some(""))
    }

    fn cli_tty(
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

fn jwt(payload: Value) -> String {
    let head = base64url_encode(br#"{"alg":"none","typ":"JWT"}"#);
    let body = base64url_encode(payload.to_string().as_bytes());
    format!("{head}.{body}.sig")
}

fn codex_auth(account_id: &str, email: Option<&str>) -> Value {
    let mut claims = json!({ "https://api.openai.com/auth": { "chatgpt_plan_type": "pro" }, "exp": 4_102_444_800i64 });
    if let Some(e) = email {
        claims["email"] = json!(e);
    }
    json!({
        "auth_mode": "chatgpt", "OPENAI_API_KEY": null,
        "tokens": {
            "access_token": jwt(claims.clone()), "refresh_token": format!("rt_{account_id}_secret"),
            "id_token": jwt(claims), "account_id": account_id,
        },
    })
}

// ---------------------------------------------------------------------------
// test/cloud-tool-subcommands.test.mjs: the pdd-codex / pdd-claude / pdd-agy wrappers
// ---------------------------------------------------------------------------

/// Fake tool: prints each of the last FAKE_ARG_COUNT arguments as `[arg]` and exits 37.
const FAKE_TOOL: &str = r#"#!/bin/sh
if [ -n "$FAKE_ARG_COUNT" ] && [ "$FAKE_ARG_COUNT" -gt 0 ]; then shift $(($# - FAKE_ARG_COUNT)); fi
for a in "$@"; do printf '[%s]\n' "$a"; done
exit 37
"#;

#[test]
fn legacy_wrappers_pin_the_account_and_pass_the_prompt_verbatim() {
    let cloud = FakeCloud::start(
        ["codex", "claude", "agy"]
            .iter()
            .map(|p| json!({ "account_id": format!("team-{p}"), "label": "team", "provider": p, "state": "ready", "is_owner": true }))
            .collect(),
    );
    let sb = Sandbox::new(&cloud);
    let fake = sb.bin("fake-tool", FAKE_TOOL).display().to_string();
    for (bin, tool) in [
        (env!("CARGO_BIN_EXE_pdd-codex"), "codex"),
        (env!("CARGO_BIN_EXE_pdd-claude"), "claude"),
        (env!("CARGO_BIN_EXE_pdd-agy"), "agy"),
    ] {
        let out = Command::new(bin)
            .args(["--account=team", "--", "literal prompt"])
            .current_dir(&sb.root)
            .env_clear()
            .envs(&sb.env)
            .envs([
                ("PDD_CODEX_BIN", &fake),
                ("PDD_CLAUDE_BIN", &fake),
                ("PDD_AGY_BIN", &fake),
            ])
            .env("FAKE_ARG_COUNT", "1")
            .env("PDD_NO_UPDATE_CHECK", "1")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(37),
            "{tool}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(stdout.trim(), "[literal prompt]", "{tool}");
        let lease = cloud.posts_to("/v1/accounts/lease").pop().unwrap();
        assert_eq!(lease["provider"], tool);
        assert_eq!(lease["preferred_label"], "team");
        assert_eq!(lease["auto_rotate"], false);
    }
}

// ---------------------------------------------------------------------------
// test/accounts-claude-import.test.mjs
// ---------------------------------------------------------------------------

const NOW_MS: i64 = 1_794_902_400_000; // 2026-11-17T08:00:00Z

fn write_json(path: &Path, value: &Value) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, value.to_string()).unwrap();
}

fn creds(token: &str, expires_at: Value) -> Value {
    json!({ "claudeAiOauth": { "accessToken": token, "refreshToken": "sk-ant-ort01-fakeRefresh00000", "expiresAt": expires_at } })
}

#[test]
fn claude_import_falls_back_to_credentials_json() {
    let cloud = FakeCloud::start(Vec::new());
    let sb = Sandbox::new(&cloud);
    let in_hour = json!(4_102_444_800_000i64);

    // --from DIR: settings.json without a token, and a DIR with no settings.json at all.
    let with_settings = sb.root.join("profile-1");
    write_json(
        &with_settings.join("settings.json"),
        &json!({ "theme": "dark", "env": { "UNRELATED_FLAG": "1" } }),
    );
    write_json(
        &with_settings.join(".credentials.json"),
        &creds("sk-ant-oat01-fakeFromCredsDir11111", in_hour.clone()),
    );
    let no_settings = sb.root.join("profile-2");
    write_json(
        &no_settings.join(".credentials.json"),
        &creds("synthetic_no_settings_access_121212", in_hour.clone()),
    );
    // Default ~/.claude with an ISO expiry and a settings.json that has no token.
    write_json(
        &sb.home.join(".claude/settings.json"),
        &json!({ "theme": "light" }),
    );
    write_json(
        &sb.home.join(".claude/.credentials.json"),
        &creds(
            "sk-ant-oat01-fakeLocalIsoAccess22222",
            json!("2099-01-01T00:00:00Z"),
        ),
    );

    for (label, from, token) in [
        (
            "from-creds-dir",
            Some(&with_settings),
            "sk-ant-oat01-fakeFromCredsDir11111",
        ),
        (
            "no-settings-dir",
            Some(&no_settings),
            "synthetic_no_settings_access_121212",
        ),
        ("local-creds", None, "sk-ant-oat01-fakeLocalIsoAccess22222"),
    ] {
        let from_s = from.map(|p| p.display().to_string()).unwrap_or_default();
        let mut opts = vec![("--provider", "claude"), ("--label", label)];
        if from.is_some() {
            opts.push(("--from", &from_s));
        }
        let (code, msg) = sb.cli("accounts.import", &[], &opts);
        assert_eq!(code, 0, "import Claude account {label}");
        assert!(
            msg.contains(&format!("Enrolled Claude account \"{label}\"")),
            "expected enrollment confirmation for Claude account {label}"
        );
        assert!(!msg.contains(token) && !msg.contains("fakeRefresh"));
        let upload = cloud
            .posts_to("/v1/accounts")
            .into_iter()
            .find(|b| b["label"] == label)
            .unwrap();
        assert_eq!(upload["bundle"]["oauth_token"], token, "{label}");
    }

    // Expiry shapes that still count as valid, a bare token file, and a long-lived settings token
    // that wins over a stale .credentials.json.
    let dir = sb.root.join("variants");
    for (name, expires, token) in [
        (
            "num-str.json",
            json!((4_102_444_800_000i64).to_string()),
            "synthetic_numstr_tok_232323",
        ),
        ("null-exp.json", Value::Null, "synthetic_nullexp_tok_242424"),
    ] {
        write_json(&dir.join(name), &creds(token, expires));
        assert_eq!(
            read_claude_token_from_path(&dir.join(name), Some(NOW_MS)).unwrap(),
            token
        );
    }
    write_json(
        &dir.join("undef-exp.json"),
        &json!({ "claudeAiOauth": { "accessToken": "synthetic_undefexp_tok_252525" } }),
    );
    assert_eq!(
        read_claude_token_from_path(&dir.join("undef-exp.json"), Some(NOW_MS)).unwrap(),
        "synthetic_undefexp_tok_252525"
    );
    fs::write(dir.join("bare.txt"), "synthetic_bare_file_token_262626\n").unwrap();
    assert_eq!(
        read_claude_token_from_path(&dir.join("bare.txt"), Some(NOW_MS)).unwrap(),
        "synthetic_bare_file_token_262626"
    );
    let wins = sb.root.join("setup-token-wins");
    write_json(
        &wins.join("settings.json"),
        &json!({ "env": { "CLAUDE_CODE_OAUTH_TOKEN": "sk-ant-oat01-fakeLongLived33333" } }),
    );
    write_json(
        &wins.join(".credentials.json"),
        &creds("sk-ant-oat01-fakeStale33333", json!(NOW_MS - 60_000)),
    );
    assert_eq!(
        read_claude_token_from_path(&wins, Some(NOW_MS)).unwrap(),
        "sk-ant-oat01-fakeLongLived33333"
    );

    // Provider detection from a Claude folder or a .credentials.json file.
    for from in [no_settings.clone(), no_settings.join(".credentials.json")] {
        let from_s = from.display().to_string();
        assert_eq!(
            detect_import_provider(&sb.root, &sb.env, Some(&from_s), Some(NOW_MS)).unwrap(),
            "claude",
            "{from_s}"
        );
    }
}

// ---------------------------------------------------------------------------
// test/accounts-cli-ux-and-security.test.mjs #3495: `claude setup-token` enrollment
// ---------------------------------------------------------------------------

const FAKE_CLAUDE_SETUP: &str = r#"#!/bin/sh
[ "$1" = "setup-token" ] || exit 9
{ echo "dir=$CLAUDE_CONFIG_DIR"; echo "columns=$COLUMNS"; echo "ambient=${CLAUDE_CODE_OAUTH_TOKEN-unset}"; ls -ld "$CLAUDE_CONFIG_DIR"; } > "$FAKE_ENV_OUT"
printf '\033[36mBrowser did not open? Use the url below to sign in\033[0m\n'
printf '\033[1mPaste code here if prompted > \033[0m\n'
if [ -n "$FAKE_TOKEN_A" ]; then
  printf '\n\033[32mYour OAuth token:\033[0m\n  \033[1m%s\033[0m\n  \033[1m%s\033[0m\n\nStore this token safely.\n' "$FAKE_TOKEN_A" "$FAKE_TOKEN_B"
else
  echo "Setup cancelled before token generation."
fi
exit 0
"#;

#[test]
fn claude_add_isolates_setup_token_and_unwraps_wrapped_output() {
    let cloud = FakeCloud::start(Vec::new());
    let mut sb = Sandbox::new(&cloud);
    let stale = "sk-ant-oat01-PREEXISTING_LOCAL_TOKEN_MUST_NEVER_BE_UPLOADED_999999";
    write_json(
        &sb.home.join(".claude/settings.json"),
        &json!({ "env": { "CLAUDE_CODE_OAUTH_TOKEN": stale } }),
    );
    write_json(
        &sb.home.join(".claude/.credentials.json"),
        &creds(stale, json!(4_102_444_800_000i64)),
    );
    let fake = sb.bin("claude", FAKE_CLAUDE_SETUP);
    let env_out = sb.root.join("setup-env.txt");
    sb.env
        .insert("PDD_CLAUDE_BIN".into(), fake.display().to_string());
    sb.env
        .insert("FAKE_ENV_OUT".into(), env_out.display().to_string());
    sb.env
        .insert("CLAUDE_CODE_OAUTH_TOKEN".into(), stale.into());

    // Without a terminal, `add` stops at once and points at import.
    let (code, msg) = sb.cli(
        "accounts.add",
        &[],
        &[("--provider", "claude"), ("--label", "non-tty")],
    );
    assert_eq!(code, 1, "add Claude account without a terminal");
    assert!(
        msg.contains("interactive terminal") && msg.contains("import --provider claude"),
        "expected terminal requirement and Claude import hint"
    );
    assert!(cloud.posts_to("/v1/accounts").is_empty());

    // On a terminal: the 108-char token is split over two ANSI-coloured lines and must be joined.
    let token = format!("sk-ant-oat01-{}Zz9988", "A1b2C3d4_E5f6-G7h8".repeat(5));
    sb.env
        .insert("FAKE_TOKEN_A".into(), token[..68].to_string());
    sb.env
        .insert("FAKE_TOKEN_B".into(), token[68..].to_string());
    let (code, _) = sb.cli_tty(
        "accounts.add",
        &[],
        &[("--provider", "claude"), ("--label", "glt")],
        true,
        None,
    );
    assert_eq!(code, 0, "add Claude account with a setup token");
    let seen = fs::read_to_string(&env_out).unwrap();
    let dir = seen
        .lines()
        .next()
        .unwrap()
        .trim_start_matches("dir=")
        .to_string();
    assert!(!dir.is_empty() && !dir.starts_with(&sb.home.join(".claude").display().to_string()));
    assert!(seen.contains("columns=500"), "{seen}");
    assert!(
        seen.contains("ambient=unset"),
        "ambient token must not reach setup-token: {seen}"
    );
    assert!(
        seen.contains("drwx------"),
        "private 0700 config dir: {seen}"
    );
    assert!(
        !Path::new(&dir).exists(),
        "temp CLAUDE_CONFIG_DIR removed after enrollment"
    );
    let upload = cloud.posts_to("/v1/accounts").pop().unwrap();
    assert_eq!(upload["label"], "glt");
    assert_eq!(upload["bundle"]["oauth_token"], token.as_str());

    // setup-token exits 0 without a token: fail, and never fall back to ~/.claude.
    sb.env.remove("FAKE_TOKEN_A");
    let (code, msg) = sb.cli_tty(
        "accounts.add",
        &[],
        &[("--provider", "claude"), ("--label", "glt-empty")],
        true,
        None,
    );
    assert_eq!(code, 1, "add Claude account with no setup token");
    assert!(
        msg.contains("No Claude OAuth token found"),
        "expected missing Claude OAuth token message"
    );
    assert!(cloud
        .posts_to("/v1/accounts")
        .iter()
        .all(|b| b["bundle"]["oauth_token"] != stale));

    // The same unwrap rule as a library call, with CRLF and colour codes.
    let wrapped = format!(
        "\x1b[1m{}\x1b[0m\r\n\x1b[1m{}\x1b[0m\n",
        &token[..68],
        &token[68..]
    );
    assert_eq!(
        extract_isolated_claude_setup_token(None, &wrapped, NOW_MS).unwrap(),
        token
    );
}

// ---------------------------------------------------------------------------
// #3494 / #3427 (accounts-cli-ux-and-security, cloud-accounts): Codex add labels,
// --device-auth, --replace, --loop guard, provider disambiguation, sharing, `+` labels
// ---------------------------------------------------------------------------

/// Fake `codex login`: records its arguments and writes the next prepared auth.json into CODEX_HOME.
const FAKE_CODEX_LOGIN: &str = r#"#!/bin/sh
[ "$1" = "login" ] || exit 0
echo "$*" >> "$FAKE_LOGIN_LOG"
n=$(wc -l < "$FAKE_LOGIN_LOG" | tr -d ' ')
cp "$FAKE_AUTH_DIR/$n.json" "$CODEX_HOME/auth.json"
exit 0
"#;

#[test]
fn codex_add_labels_device_auth_replace_and_loop_guard() {
    let cloud = FakeCloud::start(Vec::new());
    let mut sb = Sandbox::new(&cloud);
    let auth_dir = sb.root.join("auths");
    let logins = [
        ("acct_glt_1", Some("glt@promptdriven.ai")),
        ("acct_glt_oai2", Some("glt+oai2@promptdriven.ai")),
        ("acct_glt_seat2", Some("glt@secondary.org")),
        ("acct_device", Some("device@promptdriven.ai")),
    ];
    for (i, (id, email)) in logins.iter().enumerate() {
        write_json(
            &auth_dir.join(format!("{}.json", i + 1)),
            &codex_auth(id, *email),
        );
    }
    let fake = sb.bin("codex", FAKE_CODEX_LOGIN);
    let login_log = sb.root.join("logins.txt");
    sb.env
        .insert("PDD_CODEX_BIN".into(), fake.display().to_string());
    sb.env
        .insert("FAKE_LOGIN_LOG".into(), login_log.display().to_string());
    sb.env
        .insert("FAKE_AUTH_DIR".into(), auth_dir.display().to_string());

    // Labels come from the signed-in email; `+` becomes `-`; a taken label gets `-2`.
    for want in ["glt", "glt-oai2", "glt-2"] {
        let (code, msg) = sb.cli("accounts.add", &[], &[("--provider", "codex")]);
        assert_eq!(code, 0, "add Codex account with derived label {want}");
        assert!(
            msg.contains(&format!("\"{want}\"")),
            "expected derived label {want} in enrollment message"
        );
    }
    let (code, _) = sb.cli(
        "accounts.add",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "dev"),
            ("--device-auth", ""),
        ],
    );
    assert_eq!(code, 0, "add Codex account with --device-auth");
    let log = fs::read_to_string(&login_log).unwrap();
    assert_eq!(
        log.lines().filter(|l| l.contains("--device-auth")).count(),
        1,
        "{log}"
    );
    let (code, msg) = sb.cli(
        "accounts.add",
        &[],
        &[("--provider", "claude"), ("--device-auth", "")],
    );
    assert_eq!(
        (code, msg.contains("--device-auth")),
        (2, true),
        "expected Claude to reject and name --device-auth"
    );
    let (code, msg) = sb.cli(
        "accounts.add",
        &[],
        &[("--provider", "codex"), ("--loop", "")],
    );
    assert_eq!(code, 2, "add Codex account with --loop and no terminal");
    assert!(
        msg.contains("--loop requires an interactive terminal"),
        "expected --loop terminal requirement"
    );

    // Pure label rules behind the above.
    assert_eq!(
        derive_email_base_label(&codex_auth("x", Some("glt+oai2@promptdriven.ai"))),
        "glt-oai2"
    );
    assert_eq!(derive_email_base_label(&codex_auth("x", None)), "");
    let used: BTreeSet<String> = ["glt", "glt-2"].map(String::from).into();
    assert_eq!(next_disambiguated_label("glt", &used, 2), "glt-3");
    assert_eq!(next_disambiguated_label("new", &used, 2), "new");

    // --replace refreshes the owned row in place.
    let replacement = sb.root.join("replacement.json");
    write_json(
        &replacement,
        &codex_auth("acct_glt_replaced_999", Some("glt-new@promptdriven.ai")),
    );
    let old_id = cloud
        .accounts()
        .iter()
        .find(|a| a["label"] == "glt")
        .unwrap()["account_id"]
        .clone();
    let rep = replacement.display().to_string();
    mark_local_account_reauth_required(old_id.as_str().unwrap(), &sb.env, None).unwrap();
    let before = cloud.requests().len();
    let (code, _) = sb.cli(
        "accounts.import",
        &[],
        &[
            ("--provider", "codex"),
            ("--from", &rep),
            ("--label", "glt"),
            ("--replace", ""),
            ("--no-interpreter", ""),
        ],
    );
    assert_eq!(code, 0, "replace Codex account glt with accounts.import");
    let glt: Vec<Value> = cloud
        .accounts()
        .into_iter()
        .filter(|a| a["provider"] == "codex" && a["label"] == "glt")
        .collect();
    assert_eq!(glt.len(), 1);
    assert_eq!(glt[0]["account_id"], old_id);
    assert_eq!(
        glt[0]["bundle"]["auth_json"]["tokens"]["account_id"],
        "acct_glt_replaced_999"
    );
    let requests = cloud.requests();
    let replacement_requests = &requests[before..];
    let update = replacement_requests
        .iter()
        .find(|req| req.path.ends_with("/credentials"))
        .unwrap();
    assert_eq!(update.body["interpreter_enabled"], false);
    assert!(!replacement_requests
        .iter()
        .any(|req| req.method == "DELETE"));
    assert!(!read_cloud_accounts_state(&sb.env)
        .reauth()
        .contains_key(old_id.as_str().unwrap()));
}

#[test]
fn shared_labels_need_a_provider_and_share_skips_existing_targets() {
    let seat = |id: &str, label: &str, provider: &str, extra: Value| {
        let mut a = json!({ "account_id": id, "label": label, "provider": provider, "state": "ready", "is_owner": true });
        for (k, v) in extra.as_object().unwrap() {
            a[k] = v.clone();
        }
        a
    };
    let cloud = FakeCloud::start(vec![
        seat(
            "acc_cx",
            "glt",
            "codex",
            json!({ "org_shares": ["promptdriven"] }),
        ),
        seat("acc_cl", "glt", "claude", json!({})),
        seat("acc_plus", "glt-oai2", "codex", json!({})),
        seat(
            "acc_borrowed",
            "theirs",
            "codex",
            json!({ "is_owner": false }),
        ),
    ]);
    let sb = Sandbox::new(&cloud);

    // A label used by two providers needs --provider; the message names both flags.
    for (cmd, extra) in [
        ("accounts.pause", vec![]),
        ("accounts.log", vec![]),
        ("accounts.remove", vec![]),
        ("accounts.share", vec![("--with", "@promptdriven")]),
    ] {
        let (code, msg) = sb.cli(cmd, &["glt"], &extra);
        assert_eq!(code, 2, "{cmd} with an ambiguous account label");
        assert!(
            msg.contains("multiple providers")
                && msg.contains("--provider codex")
                && msg.contains("--provider claude"),
            "expected {cmd} to report an ambiguous label and name both provider flags"
        );
    }
    let (code, _) = sb.cli("accounts.pause", &["glt"], &[("--provider", "claude")]);
    assert_eq!(code, 0, "pause Claude account glt by provider");
    let state_of = |id: &str| {
        cloud
            .accounts()
            .iter()
            .find(|a| a["account_id"] == id)
            .unwrap()["state"]
            .clone()
    };
    assert_eq!(
        (state_of("acc_cl"), state_of("acc_cx")),
        (json!("paused"), json!("ready"))
    );

    // `+` in a typed label finds the stored `-` label.
    let (code, _) = sb.cli("accounts.pause", &["glt+oai2"], &[]);
    assert_eq!(code, 0, "pause Codex account by the typed label glt+oai2");
    assert_eq!(state_of("acc_plus"), "paused");

    // An org that already has access is skipped; --all shares every owned seat of the provider.
    let before = cloud
        .requests()
        .iter()
        .filter(|r| r.path.ends_with("/share"))
        .count();
    let (code, msg) = sb.cli(
        "accounts.share",
        &["glt"],
        &[("--provider", "codex"), ("--with", "@promptdriven")],
    );
    assert_eq!(code, 0, "share Codex account glt with an existing target");
    assert!(
        msg.contains("already shared"),
        "expected the share message to say the account was already shared"
    );
    assert_eq!(
        cloud
            .requests()
            .iter()
            .filter(|r| r.path.ends_with("/share"))
            .count(),
        before
    );
    let (code, _) = sb.cli(
        "accounts.share",
        &[],
        &[
            ("--all", ""),
            ("--provider", "codex"),
            ("--with", "@newteam"),
        ],
    );
    assert_eq!(code, 0, "share all owned Codex accounts with @newteam");
    let mut shared: Vec<String> = cloud
        .requests()
        .into_iter()
        .filter(|r| r.method == "POST" && r.path.ends_with("/share") && r.body["org"] == "newteam")
        .map(|r| r.path)
        .collect();
    shared.sort();
    assert_eq!(
        shared,
        ["/v1/accounts/acc_cx/share", "/v1/accounts/acc_plus/share"]
    );
}

// ---------------------------------------------------------------------------
// cloud-accounts / login-pool / pdd-claude: failure classification and seat rotation
// ---------------------------------------------------------------------------

#[test]
fn reauth_revocation_and_quota_messages_are_classified() {
    use LeaseFailureKind::*;
    for (text, kind, reauth) in [
        (
            "HTTP 401 token_revoked: refresh token revoked",
            ExplicitReauth,
            true,
        ),
        (
            "invalid_grant: refresh token already used",
            ExplicitReauth,
            true,
        ),
        (
            "API Error: 403 oauth_not_allowed_for_organization",
            ExplicitReauth,
            true,
        ),
        (
            "Your organization has disabled Claude subscription access for Claude Code",
            ExplicitReauth,
            true,
        ),
        (
            r#"HTTP 403 {"error":{"code":"gateway_grant_revoked"}}"#,
            GatewayGrantRevoked,
            false,
        ),
        (
            "HTTP 401 gateway_grant_revoked: Gateway grant was revoked",
            GatewayGrantRevoked,
            false,
        ),
        (
            "note: gateway_grant_revoked seen, real error: oauth_not_allowed_for_organization",
            ExplicitReauth,
            true,
        ),
        ("oauth_org_not_allowed", ExplicitReauth, true),
        ("HTTP 401 Unauthorized", AuthFailure, true),
        ("You are out of credits.", QuotaExhausted, false),
        (
            "429 RESOURCE_EXHAUSTED: Quota has been exhausted",
            QuotaExhausted,
            false,
        ),
        (
            "You have hit your usage limit. Try again at 3pm.",
            QuotaExhausted,
            false,
        ),
        (
            "Error: spend_control reached for this workspace",
            QuotaExhausted,
            false,
        ),
        (
            "AssertionError: expected \"gateway_grant_revoked\" in test/x.spec to fail",
            Other,
            false,
        ),
        (
            "AssertionError: expected \"rate_limit\" in test/quota.spec.mjs to fail",
            Other,
            false,
        ),
        ("502 Bad Gateway", Other, false),
    ] {
        assert_eq!(classify_lease_failure_text(text), kind, "{text}");
        assert_eq!(is_reauth_required_text(text), reauth, "{text}");
    }
    assert_eq!(
        classify_rate_limit_failure("exceeded your current quota", None),
        Some("quota_exhausted")
    );
    assert_eq!(
        classify_rate_limit_failure("429 Too Many Requests", None),
        Some("burst_rate_limit")
    );
    assert_eq!(classify_rate_limit_failure("502 Bad Gateway", None), None);
    assert!(is_reauth_required_account(
        &json!({ "last_refresh_error": "Your organization has disabled Claude subscription access for Claude Code" })
    ));
    assert!(is_reauth_required_account(
        &json!({ "state": "ready", "auth_error": "invalid_grant" })
    ));
    assert!(!is_reauth_required_account(&json!({ "state": "ready" })));
    let org_err = CloudAccountsError::new(
        "Your organization has disabled Claude subscription access for Claude Code",
        "upstream",
    )
    .with_status(403);
    assert!(is_reauth_required_error(&org_err));
    let revoked =
        CloudAccountsError::new("gateway_grant_revoked", "gateway_grant_revoked").with_status(403);
    assert!(!is_reauth_required_error(&revoked));
}

#[test]
fn failed_seats_rotate_and_only_upstream_reauth_marks_the_seat() {
    let cloud = FakeCloud::start(vec![
        json!({ "account_id": "acc_1", "label": "seat-1", "provider": "codex", "state": "ready", "is_owner": false }),
        json!({ "account_id": "acc_2", "label": "seat-2", "provider": "codex", "state": "ready", "is_owner": true }),
    ]);
    let sb = Sandbox::new(&cloud);
    write_json(
        &sb.root.join("state/accounts-state.json"),
        &json!({ "version": 1, "enrolled": true, "providers": ["codex"], "active": {} }),
    );
    for (reason, marked) in [
        (
            "HTTP 403 gateway_grant_revoked: Shared account authorization epoch changed",
            false,
        ),
        ("HTTP 401 token_revoked: refresh token revoked", true),
        ("invalid_grant", true),
    ] {
        let pick = exhaust_cloud_pool_login(&ExhaustCloudPoolOptions {
            cwd: &sb.root,
            env: &sb.env,
            fallback_agent: None,
            login_id: Some("acc_1"),
            account_windows: Some(&json!({ "is_owner": false })),
            reason,
            allowed_kinds: Some(&["codex"]),
            skip_account_ids: &[],
            holder_id: "js-port",
            allow_credits: false,
            now_ms: None,
        });
        let lease = cloud.posts_to("/v1/accounts/lease").pop().unwrap();
        assert!(
            lease["skip_account_ids"]
                .as_array()
                .unwrap()
                .contains(&json!("acc_1")),
            "{reason}"
        );
        assert_eq!(
            pick.account().map(|a| a["account_id"].clone()),
            Some(json!("acc_2")),
            "{reason}"
        );
        let state = read_cloud_accounts_state(&sb.env);
        assert_eq!(state.reauth().contains_key("acc_1"), marked, "{reason}");
    }
}

// ---------------------------------------------------------------------------
// cloud-accounts #3518 and pdd-codex home parity: managed CODEX_HOME mirror
// ---------------------------------------------------------------------------

#[test]
fn managed_codex_home_links_tool_caches_and_keeps_user_sessions() {
    let tmp = tempdir().unwrap();
    let (user, managed) = (tmp.path().join("user-codex"), tmp.path().join("managed"));
    fs::create_dir_all(user.join("plugins/cache/openai-bundled")).unwrap();
    for dir in [
        "browser",
        "computer-use",
        "node_repl",
        "sessions",
        "memories",
    ] {
        fs::create_dir_all(user.join(dir)).unwrap();
    }
    fs::write(
        user.join("chrome-native-hosts-v2.json"),
        "{\"hosts\":[\"com.openai.codex\"]}\n",
    )
    .unwrap();
    let linked = [
        "plugins",
        "browser",
        "chrome-native-hosts-v2.json",
        "computer-use",
        "node_repl",
    ];

    // An older managed home already has real (partial) copies plus user sessions.
    fs::create_dir_all(managed.join("plugins/cache/openai-curated-remote")).unwrap();
    fs::write(
        managed.join("plugins/cache/openai-curated-remote/partial.json"),
        "{}",
    )
    .unwrap();
    fs::create_dir_all(managed.join("browser")).unwrap();
    fs::write(
        managed.join("chrome-native-hosts-v2.json"),
        "{\"stale\":true}\n",
    )
    .unwrap();
    fs::create_dir_all(managed.join("sessions")).unwrap();
    fs::write(managed.join("sessions/keep.jsonl"), "{\"keep\":true}\n").unwrap();

    for round in 0..2 {
        sync_managed_codex_home_links(&user, &managed, &[], &BTreeSet::new());
        for name in linked {
            let link = managed.join(name);
            assert!(
                fs::symlink_metadata(&link)
                    .unwrap()
                    .file_type()
                    .is_symlink(),
                "round {round}: {name}"
            );
            assert_eq!(
                fs::canonicalize(&link).unwrap(),
                fs::canonicalize(user.join(name)).unwrap()
            );
        }
    }
    assert!(managed.join("plugins/cache/openai-bundled").exists());
    assert_eq!(
        fs::read_to_string(managed.join("chrome-native-hosts-v2.json")).unwrap(),
        "{\"hosts\":[\"com.openai.codex\"]}\n"
    );
    assert!(!fs::symlink_metadata(managed.join("sessions"))
        .unwrap()
        .file_type()
        .is_symlink());
    assert_eq!(
        fs::read_to_string(managed.join("sessions/keep.jsonl")).unwrap(),
        "{\"keep\":true}\n"
    );
    assert!(!fs::symlink_metadata(user.join("plugins"))
        .unwrap()
        .file_type()
        .is_symlink());
}

#[test]
fn codex_mirror_args_remap_hook_state_and_keep_explicit_sqlite_home() {
    let tmp = tempdir().unwrap();
    let user = tmp.path().join("user-codex");
    let runtime = tmp.path().join("future-runtime");
    fs::create_dir_all(&user).unwrap();
    let env: BTreeMap<String, String> =
        [("HOME".to_string(), tmp.path().display().to_string())].into();

    // sqlite_home: an explicit config value or CODEX_SQLITE_HOME wins; otherwise the user home.
    let user_s = user.display().to_string();
    assert_eq!(
        resolve_effective_sqlite_home(
            Some(&user),
            Some("sqlite_home = \"/fast-ssd/codex\"\n"),
            None,
            &env
        ),
        None
    );
    let mut env_sqlite = env.clone();
    env_sqlite.insert("CODEX_SQLITE_HOME".into(), "/fast-ssd/env".into());
    assert_eq!(
        resolve_effective_sqlite_home(Some(&user), Some(""), None, &env_sqlite),
        None
    );
    assert_eq!(
        resolve_effective_sqlite_home(Some(&user), Some("model = \"m\"\n"), None, &env),
        Some(user_s.clone())
    );

    let hook_key = format!("{user_s}/hooks.json:session_start:0:0");
    let config = format!(
        "model_provider = \"openrouter\"\nsqlite_home = \"/custom/sqlite\"\n\n[marketplaces.\"team.dotted\"]\nsource_type = \"local\"\nsource = \"{user_s}/.tmp/bundled-marketplaces/team-bundled\"\n\n[hooks.state.{}]\ntrusted_hash = \"sha256:aaa111\"\nextra_tags = [\"a\", \"b\"]\n\n[hooks.state.\"gitkraken-hooks@gitkraken:hooks/hooks.json:session_start:0:0\"]\ntrusted_hash = \"sha256:bbb222\"\n",
        serde_json::to_string(&hook_key).unwrap()
    );
    let args = build_codex_home_mirror_cli_args(Some(&user), Some(&runtime), Some(&config), &env);
    assert!(
        args.contains(&"allow_symlinked_codex_home=true".to_string()),
        "{args:?}"
    );
    let rt = runtime.display().to_string();
    let hooks = args
        .iter()
        .find(|a| a.starts_with("hooks.state={"))
        .expect("hooks.state override");
    assert!(
        hooks.contains(&format!("{rt}/hooks.json:session_start:0:0")),
        "{hooks}"
    );
    assert!(
        hooks.contains("trusted_hash = \"sha256:aaa111\"")
            && hooks.contains("extra_tags = [\"a\", \"b\"]"),
        "{hooks}"
    );
    assert!(
        !hooks.contains("gitkraken-hooks"),
        "plugin hook state stays in the user config"
    );
    assert!(
        args.iter().any(|a| a.starts_with("marketplaces={")
            && a.contains("\"team.dotted\"")
            && a.contains(&format!("{rt}/.tmp/bundled-marketplaces/team-bundled"))),
        "{args:?}"
    );

    let gw = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
        backend_api_url: "https://api.example.invalid/v1/codex-gateway/backend-api",
        user_codex_home: Some(&user),
        runtime_codex_home: Some(&runtime),
        empty_subshell_codex_home: None,
        user_config_text: Some(&config),
        native_backend_api: false,
        codex_args: &[],
        cwd: None,
        env: &env,
    });
    assert!(
        !gw.iter().any(|a| a.starts_with("sqlite_home=")),
        "explicit sqlite_home is kept: {gw:?}"
    );
    let gw_plain = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
        backend_api_url: "https://api.example.invalid/v1/codex-gateway/backend-api",
        user_codex_home: Some(&user),
        runtime_codex_home: Some(&runtime),
        empty_subshell_codex_home: None,
        user_config_text: Some("model = \"m\"\n"),
        native_backend_api: false,
        codex_args: &[],
        cwd: None,
        env: &env,
    });
    assert!(
        gw_plain.contains(&format!(
            "sqlite_home={}",
            serde_json::to_string(&user_s).unwrap()
        )),
        "{gw_plain:?}"
    );
}

// ---------------------------------------------------------------------------
// test/login-pool.test.mjs: local pool discovery and refusals
// ---------------------------------------------------------------------------

#[test]
fn local_pool_discovery_order_and_refusals() {
    let tmp = tempdir().unwrap();
    let (home, cwd) = (tmp.path().join("home"), tmp.path().join("repo"));
    fs::create_dir_all(&cwd).unwrap();
    let env: BTreeMap<String, String> = [("HOME".to_string(), home.display().to_string())].into();
    assert_eq!(resolve_pool_path(&cwd, &env, None).unwrap(), None);

    let pdd_pool = home.join(".pdd/pool.json");
    write_json(
        &pdd_pool,
        &json!({ "logins": [{ "id": "gemini-main", "kind": "gemini" }] }),
    );
    assert_eq!(resolve_pool_path(&cwd, &env, None).unwrap(), Some(pdd_pool));
    let xdg_pool = home.join(".config/pdd/pool.json");
    write_json(
        &xdg_pool,
        &json!({ "logins": [{ "id": "codex-plus", "kind": "codex" }] }),
    );
    assert_eq!(
        resolve_pool_path(&cwd, &env, None).unwrap(),
        Some(xdg_pool.clone()),
        "XDG wins over ~/.pdd"
    );
    assert_eq!(resolve_pool_path(&cwd, &env, Some("off")).unwrap(), None);

    let err_of = |pool: &Path| -> String {
        let p = pool.display().to_string();
        match load_login_pool(&cwd, &env, Some(&p), None) {
            Ok(_) => String::new(),
            Err(e) => e,
        }
    };
    for (i, bad) in [
        json!({ "OPENAI_API_KEY": "sk-synthetic" }),
        json!({ "ANTHROPIC_API_KEY": "sk-ant-synthetic" }),
        json!({ "CUSTOM_TOKEN": "tok" }),
        json!({ "CODEX_HOME": "/tmp/other" }),
    ]
    .iter()
    .enumerate()
    {
        let pool = tmp.path().join(format!("secret-{i}.json"));
        write_json(
            &pool,
            &json!({ "logins": [{ "kind": "codex", "env": bad }] }),
        );
        assert!(
            err_of(&pool).contains("not permitted in pool.json"),
            "{bad}"
        );
    }
    let real = tmp.path().join("real.json");
    write_json(&real, &json!({ "logins": [{ "kind": "codex" }] }));
    let link = tmp.path().join("link.json");
    symlink(&real, &link).unwrap();
    assert!(err_of(&link).contains("not a symlink"));
    assert_eq!(err_of(&real), "");
}

// ---------------------------------------------------------------------------
// pdd-claude SEC-7 / REL-4 and pdd-codex ENOENT
// ---------------------------------------------------------------------------

#[test]
fn claude_session_release_deletes_the_token_file_before_path_checks() {
    let cloud = FakeCloud::start(vec![
        json!({ "account_id": "acc_cl", "label": "cl", "provider": "claude", "state": "ready", "is_owner": true }),
    ]);
    let mut sb = Sandbox::new(&cloud);
    let runtime_root = sb.root.join("claude-runtime");
    sb.env.insert(
        "PDD_CLAUDE_RUNTIME_ROOT".into(),
        runtime_root.display().to_string(),
    );
    let session =
        acquire_shared_claude_session(&sb.root, &sb.env, std::process::id(), None).unwrap();
    let settings_rel = session
        .settings_path()
        .strip_prefix(&runtime_root)
        .unwrap()
        .to_path_buf();
    // The runtime root turns into a symlink before release: the path check must fail,
    // but the 0600 token file is already gone.
    let moved = sb.root.join("claude-runtime-real");
    fs::rename(&runtime_root, &moved).unwrap();
    symlink(&moved, &runtime_root).unwrap();
    assert!(moved.join(&settings_rel).exists());
    assert!(release_shared_claude_session(&session, &sb.root, &sb.env).is_err());
    assert!(
        !moved.join(&settings_rel).exists(),
        "settings token file removed first"
    );
}

#[test]
fn wrappers_exit_127_when_the_tool_is_missing() {
    let cloud = FakeCloud::start(Vec::new());
    let sb = Sandbox::new(&cloud);
    let missing = sb.root.join("no-such-tool").display().to_string();
    for (bin, var) in [
        (env!("CARGO_BIN_EXE_pdd-claude"), "PDD_CLAUDE_BIN"),
        (env!("CARGO_BIN_EXE_pdd-codex"), "PDD_CODEX_BIN"),
    ] {
        let out = Command::new(bin)
            .arg("--version")
            .current_dir(&sb.root)
            .env_clear()
            .envs(&sb.env)
            .env(var, &missing)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(127), "{bin}: {stderr}");
        assert!(stderr.contains("no-such-tool"), "{stderr}");
    }
}

fn claude_seat(id: &str) -> Value {
    json!({ "account_id": id, "label": id, "provider": "claude", "state": "ready", "is_owner": true })
}

fn select_claude(sb: &Sandbox, account_id: &str) {
    let state = read_cloud_accounts_state(&sb.env);
    let mut active = state.active().clone();
    active.insert("claude".into(), claude_seat(account_id));
    write_cloud_accounts_state(
        &StateUpdate {
            enrolled: true,
            providers: vec!["claude".into()],
            active,
            cooling: state.cooling().clone(),
            reauth: Some(state.reauth().clone()),
            managed_claude_token_hashes: Some(state.managed_claude_token_hashes().to_vec()),
        },
        &sb.env,
        None,
    )
    .unwrap();
}

#[test]
fn claude_seat_mutations_invalidate_only_the_shared_lease() {
    for (command, operands) in [
        ("use", &["fixture-b"][..]),
        ("next", &[][..]),
        ("pause", &["fixture-a"][..]),
        ("unpause", &["fixture-a"][..]),
        ("leave", &["fixture-a"][..]),
        ("remove", &["fixture-a"][..]),
        ("accept", &["inv_fixture"][..]),
        ("accept", &["inv_unknown"][..]),
        ("policy", &["fixture-a"][..]),
    ] {
        let mut first = claude_seat("fixture-a");
        if command == "leave" {
            first["is_owner"] = json!(false);
        }
        let cloud = FakeCloud::start(vec![first, claude_seat("fixture-b")]);
        let sb = Sandbox::new(&cloud);
        select_claude(&sb, "fixture-a");
        let session =
            acquire_shared_claude_session(&sb.root, &sb.env, std::process::id(), None).unwrap();
        let lease_path = session.runtime_dir().join("lease.json");
        let agy_settings = sb
            .root
            .join("state/agy-runtime/session-fixture/settings.json");
        write_json(&agy_settings, &json!({"fixture": true}));
        let mut flags = vec![("--provider", "claude")];
        if command == "policy" {
            flags.push(("--extra-credits", "off"));
        }
        let (code, msg) = sb.cli(&format!("accounts.{command}"), operands, &flags);
        assert_eq!(code, 0, "{command}: {msg}");
        assert!(
            !lease_path.exists(),
            "{command} left an obsolete shared lease"
        );
        assert!(
            session.settings_path().exists(),
            "{command} removed live Claude settings"
        );
        assert!(
            agy_settings.exists(),
            "{command} removed another provider's settings"
        );
        if matches!(command, "pause" | "use" | "next" | "remove" | "leave") {
            let next =
                acquire_shared_claude_session(&sb.root, &sb.env, std::process::id(), None).unwrap();
            assert_eq!(next.label(), Some("fixture-b"), "{command}");
            assert!(!next.reused(), "{command}");
        }
    }
}

#[test]
fn claude_orphaned_or_unowned_pid_reference_cannot_reuse_a_lease() {
    let cloud = FakeCloud::start(vec![claude_seat("fixture-a")]);
    let sb = Sandbox::new(&cloud);
    let pid = std::process::id();
    for orphan in [true, false] {
        let old = acquire_shared_claude_session(&sb.root, &sb.env, pid, None).unwrap();
        let reference = old.runtime_dir().join("pids").join(pid.to_string());
        if orphan {
            fs::remove_file(reference).unwrap();
        }
        let last_lease = old.lease_id().unwrap().to_string();
        drop(old);
        let fresh = acquire_shared_claude_session(&sb.root, &sb.env, pid, None).unwrap();
        assert!(!fresh.reused());
        assert_ne!(fresh.lease_id(), Some(last_lease.as_str()));
        release_shared_claude_session(&fresh, &sb.root, &sb.env).unwrap();
    }
    assert_eq!(cloud.posts_to("/v1/accounts/lease").len(), 4);
}

#[test]
fn claude_live_fallback_is_shared_until_preference_or_sign_in_changes() {
    let mut cooling = claude_seat("fixture-a");
    cooling["state"] = json!("cooling");
    let cloud = FakeCloud::start(vec![
        cooling,
        claude_seat("fixture-b"),
        claude_seat("fixture-c"),
    ]);
    let sb = Sandbox::new(&cloud);
    select_claude(&sb, "fixture-a");

    let mut process = Command::new("sleep").arg("15").spawn().unwrap();
    let old = acquire_shared_claude_session(&sb.root, &sb.env, process.id(), None).unwrap();
    let pid = std::process::id();
    let concurrent = acquire_shared_claude_session(&sb.root, &sb.env, pid, None).unwrap();
    assert_eq!(old.label(), Some("fixture-b"));
    assert!(concurrent.reused());
    assert_eq!(old.lease_id(), concurrent.lease_id());
    assert_eq!(cloud.posts_to("/v1/accounts/lease").len(), 1);
    assert_eq!(
        release_shared_claude_session(&concurrent, &sb.root, &sb.env).unwrap(),
        None
    );
    assert!(!cloud
        .requests()
        .iter()
        .any(|req| req.path.ends_with("/release")));

    mark_local_account_reauth_required("fixture-b", &sb.env, None).unwrap();
    let renewed = acquire_shared_claude_session(&sb.root, &sb.env, pid, None).unwrap();
    assert_eq!(renewed.label(), Some("fixture-c"));
    let renewed_id = renewed.lease_id().unwrap().to_string();
    let old_id = old.lease_id().unwrap();
    assert_eq!(
        release_shared_claude_session(&old, &sb.root, &sb.env)
            .unwrap()
            .as_deref(),
        Some(old_id)
    );
    let releases: Vec<_> = cloud
        .requests()
        .into_iter()
        .filter(|req| req.path.ends_with("/release"))
        .map(|req| req.path)
        .collect();
    assert_eq!(
        releases,
        vec![format!("/v1/accounts/leases/{old_id}/release")]
    );
    assert_eq!(
        serde_json::from_slice::<Value>(
            &fs::read(renewed.runtime_dir().join("lease.json")).unwrap()
        )
        .unwrap()["lease_id"],
        renewed_id
    );
    assert!(renewed.settings_path().exists());
    process.kill().unwrap();
    process.wait().unwrap();

    cloud.state.lock().unwrap().accounts[0]["state"] = json!("ready");
    select_claude(&sb, "fixture-a");
    // Change the saved selection while the cached holder is live.
    select_claude(&sb, "fixture-c");
    let changed =
        acquire_shared_claude_session(&sb.root, &sb.env, std::process::id(), None).unwrap();
    assert!(!changed.reused());
    assert_eq!(changed.label(), Some("fixture-c"));
    assert_ne!(changed.lease_id(), Some(renewed_id.as_str()));
    assert_eq!(cloud.posts_to("/v1/accounts/lease").len(), 3);
}

#[test]
fn claude_pin_and_credit_veto_bypass_a_live_paid_cache() {
    let cloud = FakeCloud::start(vec![claude_seat("fixture-a"), claude_seat("fixture-b")]);
    cloud.state.lock().unwrap().paid = true;
    let mut sb = Sandbox::new(&cloud);
    let tool = sb.bin("claude", "#!/bin/sh\nexit 0\n");
    sb.env
        .insert("PDD_CLAUDE_BIN".into(), tool.display().to_string());
    let mut holder = Command::new("sleep").arg("15").spawn().unwrap();
    let paid = acquire_shared_claude_session(&sb.root, &sb.env, holder.id(), None).unwrap();
    assert!(paid.is_paid_credits());
    let shared = paid.runtime_dir().join("lease.json");
    let original = fs::read(&shared).unwrap();
    let run = |args: &[&str]| {
        let args: Vec<String> = args.iter().map(|arg| arg.to_string()).collect();
        let mut stderr = Vec::new();
        let code = run_pdd_claude_cli(&args, &sb.root, &sb.env, &mut Vec::new(), &mut stderr);
        assert_eq!(code, 0, "{}", String::from_utf8_lossy(&stderr));
        stderr
    };
    run(&["--account", "fixture-b"]);
    assert_eq!(fs::read(&shared).unwrap(), original);
    let notices = run(&["--no-credits"]);
    assert!(!String::from_utf8_lossy(&notices).contains("Using extra credits"));
    let leases = cloud.posts_to("/v1/accounts/lease");
    assert_eq!(leases.len(), 3);
    assert_eq!(leases[1]["preferred_label"], "fixture-b");
    assert_eq!(leases[1]["auto_rotate"], false);
    assert_eq!(leases[2]["allow_paid_credits"], false);
    release_shared_claude_session(&paid, &sb.root, &sb.env).unwrap();
    holder.kill().unwrap();
    holder.wait().unwrap();
}

#[test]
fn claude_credential_replacement_and_route_only_legacy_fallback() {
    let oauth = "sk-ant-oat01-syntheticFixtureToken4151";
    for (status, body, fallback) in [
        (200, json!(null), false),
        (405, json!({"detail":"Method Not Allowed"}), true),
        (404, json!({"detail":"Not Found"}), true),
        (404, json!("404 Not Found"), true),
        (404, json!("Not Found"), true),
        (
            404,
            json!({
                "detail": {"error": "not_found", "message": "Not Found"},
                "error": {"code": "not_found", "message": "Not Found"},
                "code": "not_found",
                "message": "Not Found",
            }),
            true,
        ),
        (
            404,
            json!({"detail":{"code":"account_not_found","message":"Not Found"}}),
            false,
        ),
        (
            404,
            json!({"code":"not_found", "message":"Account acc_1 was not found"}),
            false,
        ),
        (404, json!({"code":"not_found"}), false),
        (404, json!({"code":"not_found", "message":""}), false),
        (404, json!({"code":"route_not_found"}), true),
        (
            404,
            json!({"code":"endpoint_not_found", "detail":"Endpoint not found"}),
            true,
        ),
        (
            404,
            json!({
                "detail": "Not Found",
                "code": "not_found",
                "message": "Not Found",
                "error": [{"code":"account_not_found", "message":"Account not found"}],
            }),
            false,
        ),
        (
            404,
            json!({
                "detail": "Not Found",
                "code": "not_found",
                "message": "Not Found",
                "error": {
                    "code": "not_found",
                    "message": "Not Found",
                    "detail": {"code":"account_not_found", "message":"Account not found"},
                },
            }),
            false,
        ),
        (
            404,
            json!({"detail":"Not Found", "code":"not_found", "message":"Not Found"}),
            false,
        ),
        (
            404,
            json!({"code":"route_not_found", "detail":"Not Found", "error":{}}),
            false,
        ),
        (
            404,
            json!({
                "detail": {"error": "not_found", "message": "Not Found"},
                "error": {"code": "not_found", "message": "Account \"acc_1\" was not found."},
            }),
            false,
        ),
        (
            404,
            json!({
                "detail": {"code": "not_found", "message": "Not Found"},
                "code": "account_not_found",
                "message": "Not Found",
            }),
            false,
        ),
        (
            404,
            json!({"detail":"Not Found", "message":"Account not found"}),
            false,
        ),
        (404, json!({"detail":"Account not found"}), false),
        (404, json!("Account not found"), false),
        (400, json!({"detail":"Invalid replacement"}), false),
        (403, json!({"detail":"Replacement forbidden"}), false),
        (409, json!({"detail":"Replacement conflict"}), false),
    ] {
        let mut seat = claude_seat("fixture-a");
        seat["org_shares"] = json!(["fixture-existing-org"]);
        let cloud = FakeCloud::start(vec![seat]);
        let sb = Sandbox::new(&cloud);
        if status != 200 {
            cloud.state.lock().unwrap().replacement_error = Some((status, body));
        }
        mark_local_account_reauth_required("fixture-a", &sb.env, None).unwrap();
        let cache = shared_claude_runtime_dir(&sb.env, None).join("v2/lease.json");
        write_json(&cache, &json!({"lease_id":"fixture-stale"}));
        let (code, msg) = sb.cli_tty(
            "accounts.add",
            &[],
            &[
                ("--provider", "claude"),
                ("--label", "fixture-a"),
                ("--replace", ""),
                ("--with", "fixture-org/fixture-team"),
            ],
            false,
            Some(oauth),
        );
        let mutations: Vec<_> = cloud
            .requests()
            .into_iter()
            .filter(|req| {
                req.method == "DELETE"
                    || req.path == "/v1/accounts" && req.method == "POST"
                    || req.path.ends_with("/credentials")
                    || req.path.ends_with("/share")
            })
            .collect();
        assert_eq!(mutations[0].path, "/v1/accounts/fixture-a/credentials");
        assert_eq!(mutations[0].body["provider"], "claude");
        assert!(mutations[0].body["plan"].is_string());
        assert_eq!(mutations[0].body["bundle"]["oauth_token"], oauth);
        assert!(mutations[0].body.get("label").is_none());
        if status == 200 {
            assert_eq!(code, 0, "{msg}");
            assert_eq!(cloud.accounts()[0]["account_id"], "fixture-a");
            assert_eq!(
                cloud.accounts()[0]["org_shares"],
                json!(["fixture-existing-org"])
            );
            assert_eq!(mutations.len(), 2);
            assert_eq!(
                mutations[1].body,
                json!({"org":"fixture-org","team":"fixture-team"})
            );
            assert!(!cache.exists());
            assert!(!read_cloud_accounts_state(&sb.env)
                .reauth()
                .contains_key("fixture-a"));
        } else if fallback {
            assert_eq!(code, 0, "{msg}");
            assert_eq!(mutations[1].method, "DELETE");
            assert_eq!(mutations[1].path, "/v1/accounts/fixture-a");
            assert_eq!(mutations[2].method, "POST");
            assert_eq!(mutations[2].path, "/v1/accounts");
            assert!(!cache.exists());
        } else {
            assert!(
                mutations.iter().all(|req| req.method != "DELETE"),
                "{status}: unexpected DELETE",
            );
            assert!(
                mutations
                    .iter()
                    .all(|req| req.method != "POST" || req.path != "/v1/accounts"),
                "{status}: unexpected create",
            );
            assert_eq!(code, 1, "{status}: {msg}");
            assert_eq!(mutations.len(), 1, "{status}: destructive fallback");
            assert_eq!(cloud.accounts()[0]["account_id"], "fixture-a");
            assert!(cache.exists());
            assert!(read_cloud_accounts_state(&sb.env)
                .reauth()
                .contains_key("fixture-a"));
        }
    }
}

#[test]
fn claude_legacy_recreation_failure_still_clears_the_deleted_seat_cache() {
    for (status, detail) in [(400, "Invalid replacement"), (409, "Duplicate label")] {
        let cloud = FakeCloud::start(vec![claude_seat("fixture-a")]);
        {
            let mut state = cloud.state.lock().unwrap();
            state.replacement_error = Some((405, json!({"detail":"Method Not Allowed"})));
            state.enrollment_error = Some((status, json!({"detail":detail})));
        }
        let sb = Sandbox::new(&cloud);
        let cache = shared_claude_runtime_dir(&sb.env, None).join("v2/lease.json");
        write_json(&cache, &json!({"lease_id":"fixture-old"}));
        let (code, msg) = sb.cli_tty(
            "accounts.add",
            &[],
            &[
                ("--provider", "claude"),
                ("--label", "fixture-a"),
                ("--replace", ""),
            ],
            false,
            Some("sk-ant-oat01-syntheticFixtureToken4151"),
        );
        assert_eq!(code, 1, "{msg}");
        assert!(msg.contains("was removed"), "{msg}");
        assert!(msg.contains("fixture-a"), "{msg}");
        assert!(msg.contains(detail), "{msg}");
        if status == 409 {
            assert!(!msg.contains("Pass --replace"), "{msg}");
        }
        assert!(cloud.accounts().is_empty());
        assert!(!cache.exists());
    }
}

#[test]
fn claude_process_killed_without_cleanup_leaves_an_orphan_that_gets_replaced() {
    let cloud = FakeCloud::start(vec![claude_seat("fixture-a")]);
    let mut sb = Sandbox::new(&cloud);
    let child_ready = sb.root.join("child-ready");
    let stop_child = sb.root.join("stop-child");
    let tool = sb.bin(
        "claude",
        "#!/bin/sh\ntouch \"$FIXTURE_READY\"\nwhile [ ! -e \"$FIXTURE_STOP\" ]; do sleep .05; done\n",
    );
    sb.env
        .insert("PDD_CLAUDE_BIN".into(), tool.display().to_string());
    sb.env
        .insert("FIXTURE_READY".into(), child_ready.display().to_string());
    sb.env
        .insert("FIXTURE_STOP".into(), stop_child.display().to_string());
    let mut wrapper = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .env_clear()
        .envs(&sb.env)
        .current_dir(&sb.root)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let deadline = std::time::Instant::now() + Duration::from_secs(8);
    while !child_ready.exists() && std::time::Instant::now() < deadline {
        thread::sleep(Duration::from_millis(15));
    }
    wrapper.kill().unwrap();
    wrapper.wait().unwrap();
    fs::write(stop_child, "").unwrap();
    assert!(child_ready.exists());

    let cache = shared_claude_runtime_dir(&sb.env, None).join("v2/lease.json");
    let orphan: Value = serde_json::from_slice(&fs::read(&cache).unwrap()).unwrap();
    let fresh = acquire_shared_claude_session(&sb.root, &sb.env, std::process::id(), None).unwrap();
    assert!(!fresh.reused());
    assert_ne!(fresh.lease_id(), orphan["lease_id"].as_str());
    assert_eq!(cloud.posts_to("/v1/accounts/lease").len(), 2);
    release_shared_claude_session(&fresh, &sb.root, &sb.env).unwrap();
}

#[test]
fn legacy_claude_heartbeat_cannot_follow_a_replacement_in_the_versioned_runtime() {
    use pdd_accounts::wrappers::claude::with_claude_runtime_lock;
    use std::sync::mpsc;

    let cloud = FakeCloud::start(vec![claude_seat("fixture-a"), claude_seat("fixture-b")]);
    let sb = Sandbox::new(&cloud);
    let legacy = shared_claude_runtime_dir(&sb.env, None);
    let legacy_file = legacy.join("lease.json");
    let legacy_settings = legacy.join("sessions/settings-fixture.json");
    write_json(&legacy_file, &json!({"lease_id": "fixture-legacy"}));
    write_json(&legacy_settings, &json!({"env": {"fixture": "legacy"}}));
    let (wake, signal) = mpsc::channel();
    let old_heartbeat = {
        let legacy = legacy.clone();
        let legacy_file = legacy_file.clone();
        thread::spawn(move || {
            signal.recv().unwrap();
            with_claude_runtime_lock(&legacy, || {
                // The old heartbeat follows whichever ID occupies the legacy path and can
                // discard that record on an auth error. The new pointer must be out of reach.
                if legacy_file.exists() {
                    fs::remove_file(&legacy_file).unwrap();
                    return Ok(true);
                }
                Ok(false)
            })
            .unwrap()
        })
    };

    let pid = std::process::id();
    let before = acquire_shared_claude_session(&sb.root, &sb.env, pid, None).unwrap();
    let current_file = before.runtime_dir().join("lease.json");
    assert_ne!(legacy_file, current_file);
    let (code, msg) = sb.cli("accounts.use", &["fixture-b"], &[("--provider", "claude")]);
    assert_eq!(code, 0, "{msg}");
    assert!(!legacy_file.exists());
    assert!(!current_file.exists());

    let replacement = acquire_shared_claude_session(&sb.root, &sb.env, pid, None).unwrap();
    let published = fs::read(&current_file).unwrap();
    wake.send(()).unwrap();
    assert!(!old_heartbeat.join().unwrap());
    assert_eq!(fs::read(&current_file).unwrap(), published);
    assert!(legacy_settings.exists());

    let second = Command::new("sleep").arg("2").spawn().unwrap();
    let joined = acquire_shared_claude_session(&sb.root, &sb.env, second.id(), None).unwrap();
    assert!(joined.reused());
    assert_eq!(joined.lease_id(), replacement.lease_id());
    let releases: Vec<_> = cloud
        .requests()
        .into_iter()
        .filter(|req| req.path.ends_with("/release"))
        .collect();
    assert!(releases.is_empty());
    let mut second = second;
    second.kill().unwrap();
    second.wait().unwrap();
}

#[test]
fn codex_replacement_with_omitted_interpreter_flag_preserves_the_disabled_setting() {
    let cloud = FakeCloud::start(vec![json!({
        "account_id": "fixture-codex",
        "label": "fixture-codex",
        "provider": "codex",
        "state": "ready",
        "is_owner": true,
        "interpreter_enabled": false,
    })]);
    let sb = Sandbox::new(&cloud);
    write_json(
        &sb.root.join("auth.json"),
        &codex_auth("fixture-subject", None),
    );
    let (code, msg) = sb.cli(
        "accounts.import",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "fixture-codex"),
            ("--from", "auth.json"),
            ("--replace", ""),
        ],
    );
    assert_eq!(code, 0, "{msg}");
    let uploads = cloud.posts_to("/v1/accounts/fixture-codex/credentials");
    assert_eq!(uploads.len(), 1);
    assert!(uploads[0].get("interpreter_enabled").is_none());
    assert_eq!(cloud.accounts()[0]["interpreter_enabled"], false);
}

#[test]
fn replacement_matches_an_owned_seat_with_mixed_label_casing() {
    let mut existing = claude_seat("fixture-mixed-id");
    existing["label"] = json!("FiXtUrE-MiXeD");
    let cloud = FakeCloud::start(vec![existing]);
    let sb = Sandbox::new(&cloud);
    let (code, msg) = sb.cli_tty(
        "accounts.add",
        &[],
        &[
            ("--provider", "claude"),
            ("--label", "fixture-mixed"),
            ("--replace", ""),
        ],
        false,
        Some("sk-ant-oat01-syntheticFixtureToken4151"),
    );
    assert_eq!(code, 0, "{msg}");
    assert_eq!(
        cloud
            .posts_to("/v1/accounts/fixture-mixed-id/credentials")
            .len(),
        1
    );
    assert!(cloud.posts_to("/v1/accounts").is_empty());
    assert_eq!(cloud.accounts()[0]["label"], "FiXtUrE-MiXeD");
}

#[test]
fn claude_logout_releases_the_current_lease_when_legacy_cleanup_fails() {
    use pdd_accounts::wrappers::claude::logout_shared_claude_runtime;

    let cloud = FakeCloud::start(Vec::new());
    let sb = Sandbox::new(&cloud);
    let legacy = shared_claude_runtime_dir(&sb.env, None);
    let current = legacy.join("v2/lease.json");
    write_json(&current, &json!({"lease_id":"fixture-current"}));
    fs::create_dir(legacy.join("lease.json")).unwrap();

    assert!(logout_shared_claude_runtime(&sb.root, &sb.env).is_err());
    assert!(!current.exists());
    assert!(legacy.join("lease.json").is_dir());
    assert_eq!(
        cloud
            .posts_to("/v1/accounts/leases/fixture-current/release")
            .len(),
        1
    );
}
