//! Real-binary E2E tests for #4353:
//! - `pdd accounts --help` surfaces `leave` without `--all`
//! - Non-owner `pdd accounts remove <LABEL>` returns a clear `pdd accounts leave` hint
//!   (both pre-flight on direct/org/team metadata AND on server HTTP 403) without mutating state
//! - Successful `pdd accounts leave <LABEL>` (direct & org/team share) clears local active/pinned
//!   pointers, reauth/sign_in_clearances, managed homes, shared leases, codex-cache, and idle
//!   agy lease dirs so `pdd accounts`, `pdd accounts whoami`, `pdd codex`, `pdd claude`, and
//!   `pdd agy` immediately stop referencing the left seat.

use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct RecordedReq {
    method: String,
    path: String,
    body: Value,
}

#[derive(Default)]
struct LeaveCloudState {
    accounts: Vec<Value>,
    requests: Vec<RecordedReq>,
    delete_override: BTreeMap<String, (u16, Value)>,
    leave_override: BTreeMap<String, (u16, Value)>,
    lease_requests: Vec<Value>,
}

#[derive(Clone)]
struct LeaveFakeCloud {
    origin: String,
    state: Arc<Mutex<LeaveCloudState>>,
}

impl LeaveFakeCloud {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let state = Arc::new(Mutex::new(LeaveCloudState {
            accounts,
            ..LeaveCloudState::default()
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
            ("POST", ["", id, "leave"]) => {
                if let Some(resp) = st.leave_override.get(*id).cloned() {
                    return resp;
                }
                st.accounts
                    .retain(|a| a["account_id"].as_str() != Some(*id));
                (200, json!({ "ok": true }))
            }
            ("DELETE", ["", id]) => {
                if let Some(resp) = st.delete_override.get(*id).cloned() {
                    return resp;
                }
                st.accounts
                    .retain(|a| a["account_id"].as_str() != Some(*id));
                (200, json!({ "ok": true }))
            }
            ("POST", ["", "lease"]) => {
                st.lease_requests.push(req.body.clone());
                let provider = req.body["provider"].as_str().unwrap_or("codex");
                let preferred = req.body["preferred_label"].as_str();
                let picked = preferred
                    .and_then(|lbl| {
                        st.accounts.iter().find(|a| {
                            a["provider"].as_str() == Some(provider)
                                && a["label"].as_str() == Some(lbl)
                        })
                    })
                    .or_else(|| {
                        st.accounts
                            .iter()
                            .find(|a| a["provider"].as_str() == Some(provider))
                    })
                    .cloned();
                let Some(acc) = picked else {
                    return (
                        200,
                        json!({ "state": "all_cooling", "wake_at": "2030-01-01T01:00:00Z" }),
                    );
                };
                let lease = match provider {
                    "claude" => json!({
                        "lease_id": "lse_claude_fresh",
                        "delivery_mode": "gateway_grant",
                        "claude_oauth_token": "pddg_claude_fresh_token",
                        "gateway_api_base_url": format!("{}/v1/accounts/claude-gateway", self.origin),
                        "expires_at": "2030-01-01T00:00:00Z",
                    }),
                    "agy" => json!({
                        "lease_id": "lse_agy_fresh",
                        "delivery_mode": "gateway_grant",
                        "gateway_bearer_token": "pddg_agy_fresh_token",
                        "agy_gateway_url": format!("{}/v1/accounts/agy-gateway", self.origin),
                        "expires_at": "2030-01-01T00:00:00Z",
                    }),
                    _ => json!({
                        "lease_id": "lse_codex_fresh",
                        "delivery_mode": "gateway_grant",
                        "codex_gateway_token": "pddg_lse_codex_fresh_token",
                        "codex_gateway_url": format!("{}/v1/accounts/codex-gateway", self.origin),
                        "codex_backend_api_url": format!("{}/v1/accounts/codex-gateway/backend-api", self.origin),
                        "expires_at": "2030-01-01T00:00:00Z",
                    }),
                };
                (
                    200,
                    json!({ "state": "leased", "account": acc, "lease": lease }),
                )
            }
            ("POST", ["", "leases", _, "release"]) => (200, json!({ "ok": true })),
            _ => (404, json!({ "detail": "not found" })),
        }
    }

    fn requests(&self) -> Vec<(String, String)> {
        self.state
            .lock()
            .unwrap()
            .requests
            .iter()
            .map(|r| (r.method.clone(), r.path.clone()))
            .collect()
    }
}

struct CliOut {
    code: i32,
    stdout: String,
    stderr: String,
}

fn run_pdd(home: &Path, state_dir: &Path, origin: &str, args: &[&str]) -> CliOut {
    let codex_rt = state_dir.join("codex-runtime");
    let claude_rt = state_dir.join("claude-runtime");
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(args)
        .current_dir(home)
        .env("HOME", home)
        .env("XDG_CONFIG_HOME", home.join(".config"))
        .env("PDD_STATE_DIR", state_dir)
        .env("PDD_CODEX_RUNTIME_DIR", &codex_rt)
        .env("PDD_CLAUDE_RUNTIME_DIR", &claude_rt)
        .env("PDD_ACCOUNTS_URL", origin)
        .env("PDD_TOKEN", "fixture-bearer-token")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("NO_COLOR", "1")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN")
        .env_remove("PDD_ACTIVE_SEAT")
        .env_remove("HERDR_PANE_ID")
        .output()
        .unwrap();
    CliOut {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

fn make_private_dir(path: &Path) {
    fs::create_dir_all(path).unwrap();
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
}

fn write_private_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        make_private_dir(parent);
    }
    fs::write(path, content).unwrap();
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o600)).unwrap();
}

#[cfg(unix)]
fn current_uid() -> u32 {
    unsafe { libc::geteuid() }
}

#[cfg(not(unix))]
fn current_uid() -> u32 {
    0
}

struct SeededPaths {
    state_file: PathBuf,
    codex_managed_auth: PathBuf,
    claude_managed_settings: PathBuf,
    codex_shared_lease: PathBuf,
    codex_shared_auth: PathBuf,
    codex_cache_left: PathBuf,
    codex_cache_kept: PathBuf,
    claude_v2_lease: PathBuf,
    claude_legacy_lease: PathBuf,
    agy_shared_ptr: PathBuf,
    agy_idle_lease_dir: PathBuf,
    agy_live_lease_dir: PathBuf,
    personal_codex_auth: PathBuf,
    personal_claude_settings: PathBuf,
}

fn seed_all_provider_local_state(home: &Path, state_dir: &Path) -> SeededPaths {
    let uid = current_uid();
    make_private_dir(state_dir);

    let state_file = state_dir.join("accounts-state.json");
    write_private_file(
        &state_file,
        &serde_json::to_string_pretty(&json!({
            "enrolled": true,
            "providers": ["codex", "claude", "agy"],
            "active": {
                "codex": {
                    "account_id": "acc_team_codex",
                    "label": "team-codex",
                    "provider": "codex",
                    "state": "cooling",
                    "auto_rotate": false,
                    "pinned_while_cooling": true,
                    "materialized_local": true,
                    "managed_codex_gateway": true
                },
                "claude": {
                    "account_id": "acc_team_claude",
                    "label": "team-claude",
                    "provider": "claude",
                    "state": "ready",
                    "auto_rotate": true,
                    "materialized_local": true
                },
                "agy": {
                    "account_id": "acc_org_agy",
                    "label": "org-agy",
                    "provider": "agy",
                    "state": "ready",
                    "auto_rotate": false,
                    "pinned_while_cooling": true
                }
            },
            "cooling": {},
            "reauth": {
                "acc_team_codex": { "marked_at": "2026-12-14T10:00:00.000Z" },
                "acc_team_claude": { "marked_at": "2026-12-14T10:00:00.000Z" },
                "acc_org_agy": { "marked_at": "2026-12-14T10:00:00.000Z" }
            },
            "sign_in_clearances": {
                "acc_team_codex": 1797249500000_i64,
                "acc_team_claude": 1797249500000_i64,
                "acc_org_agy": 1797249500000_i64
            }
        }))
        .unwrap(),
    );

    let codex_managed_auth = state_dir.join("codex-home/auth.json");
    write_private_file(
        &codex_managed_auth,
        r#"{"tokens":{"access_token":"fixture"}}"#,
    );

    let claude_managed_settings = state_dir.join("claude-home/settings.json");
    write_private_file(&claude_managed_settings, r#"{"env":{}}"#);

    let codex_rt = state_dir.join("codex-runtime");
    make_private_dir(&codex_rt);
    let codex_shared = codex_rt.join(format!("pdd-codex-{uid}"));
    make_private_dir(&codex_shared);
    let codex_shared_lease = codex_shared.join("lease.json");
    let codex_shared_auth = codex_shared.join("auth.json");
    // Deliberately put a different account_id in shared lease.json so we prove
    // codex-cache for acc_team_codex is purged directly by removed account_id
    // while an unrelated remaining owned seat's cache stays intact.
    write_private_file(
        &codex_shared_lease,
        &json!({
            "lease_id": "lse_codex_other",
            "account_id": "acc_other_shared",
            "label": "other-shared",
            "expires_at": "2030-01-01T00:00:00Z"
        })
        .to_string(),
    );
    write_private_file(&codex_shared_auth, r#"{"tokens":{"access_token":"warm"}}"#);

    let codex_cache = state_dir.join("codex-cache");
    make_private_dir(&codex_cache);
    let codex_cache_left = codex_cache.join("left-seat-models.json");
    write_private_file(
        &codex_cache_left,
        &json!({
            "cache_key": "acc_team_codex:/codex/models",
            "account_id": "acc_team_codex",
            "canonical_path": "/codex/models",
            "etag": "\"etag-left\"",
            "content_type": "application/json",
            "fetched_at_unix_s": 1797249500,
            "last_accessed_unix_s": 1797249500,
            "stale": false,
            "body_utf8": "{\"models\":[]}"
        })
        .to_string(),
    );
    let codex_cache_kept = codex_cache.join("owned-seat-models.json");
    write_private_file(
        &codex_cache_kept,
        &json!({
            "cache_key": "acc_owned_codex:/codex/models",
            "account_id": "acc_owned_codex",
            "canonical_path": "/codex/models",
            "etag": "\"etag-owned\"",
            "content_type": "application/json",
            "fetched_at_unix_s": 1797249500,
            "last_accessed_unix_s": 1797249500,
            "stale": false,
            "body_utf8": "{\"models\":[]}"
        })
        .to_string(),
    );

    let claude_rt = state_dir.join("claude-runtime");
    make_private_dir(&claude_rt);
    let claude_shared = claude_rt.join(format!("pdd-claude-{uid}"));
    make_private_dir(&claude_shared);
    let claude_v2 = claude_shared.join("v2");
    make_private_dir(&claude_v2);
    let claude_legacy_lease = claude_shared.join("lease.json");
    let claude_v2_lease = claude_v2.join("lease.json");
    let claude_lease_json = json!({
        "lease_id": "lse_claude_shared",
        "account_id": "acc_team_claude",
        "label": "team-claude",
        "expires_at": "2030-01-01T00:00:00Z"
    })
    .to_string();
    write_private_file(&claude_legacy_lease, &claude_lease_json);
    write_private_file(&claude_v2_lease, &claude_lease_json);

    let agy_rt = state_dir.join("agy-runtime");
    make_private_dir(&agy_rt);
    let agy_shared_ptr = agy_rt.join("shared.json");
    write_private_file(
        &agy_shared_ptr,
        r#"{"group":"11111111-1111-1111-1111-111111111111"}"#,
    );
    let agy_idle_lease_dir = agy_rt.join("lease-11111111-1111-1111-1111-111111111111");
    make_private_dir(&agy_idle_lease_dir);
    make_private_dir(&agy_idle_lease_dir.join("pids"));
    write_private_file(
        &agy_idle_lease_dir.join("lease.json"),
        &json!({
            "lease_id": "lse_agy_idle",
            "account_id": "acc_org_agy",
            "label": "org-agy",
            "expires_at": "2030-01-01T00:00:00Z"
        })
        .to_string(),
    );
    let agy_live_lease_dir = agy_rt.join("lease-22222222-2222-2222-2222-222222222222");
    make_private_dir(&agy_live_lease_dir);
    make_private_dir(&agy_live_lease_dir.join("pids"));
    write_private_file(
        &agy_live_lease_dir.join("lease.json"),
        &json!({
            "lease_id": "lse_agy_live",
            "account_id": "acc_org_agy",
            "label": "org-agy",
            "expires_at": "2030-01-01T00:00:00Z"
        })
        .to_string(),
    );
    write_private_file(
        &agy_live_lease_dir
            .join("pids")
            .join(std::process::id().to_string()),
        r#"{"pid":1}"#,
    );

    let personal_codex_auth = home.join(".codex/auth.json");
    write_private_file(&personal_codex_auth, r#"{"personal":"codex"}"#);
    let personal_claude_settings = home.join(".claude/settings.json");
    write_private_file(&personal_claude_settings, r#"{"personal":"claude"}"#);

    SeededPaths {
        state_file,
        codex_managed_auth,
        claude_managed_settings,
        codex_shared_lease,
        codex_shared_auth,
        codex_cache_left,
        codex_cache_kept,
        claude_v2_lease,
        claude_legacy_lease,
        agy_shared_ptr,
        agy_idle_lease_dir,
        agy_live_lease_dir,
        personal_codex_auth,
        personal_claude_settings,
    }
}

#[test]
fn accounts_help_surfaces_leave_and_completions() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("state");
    make_private_dir(&home);

    let help = run_pdd(
        &home,
        &state_dir,
        "http://127.0.0.1:9",
        &["accounts", "--help"],
    );
    assert_eq!(help.code, 0, "stderr: {}", help.stderr);
    assert_eq!(help.stderr, "");
    assert!(
        help.stdout.contains("pdd accounts leave LABEL"),
        "default `pdd accounts --help` must surface `leave`:\n{}",
        help.stdout
    );
    for line in help.stdout.lines() {
        assert!(
            line.chars().count() <= 79,
            "accounts --help line exceeds 79 cols: {line:?}"
        );
    }

    let leave_help = run_pdd(
        &home,
        &state_dir,
        "http://127.0.0.1:9",
        &["accounts", "leave", "--help"],
    );
    assert_eq!(leave_help.code, 0);
    assert!(leave_help
        .stdout
        .contains("Usage: pdd accounts leave LABEL"));
    assert!(leave_help.stdout.contains("direct or org/team"));

    let remove_help = run_pdd(
        &home,
        &state_dir,
        "http://127.0.0.1:9",
        &["accounts", "remove", "--help"],
    );
    assert_eq!(remove_help.code, 0);
    assert!(remove_help
        .stdout
        .contains("Usage: pdd accounts remove LABEL"));
    assert!(remove_help.stdout.contains("pdd accounts leave LABEL"));

    for shell in ["bash", "zsh"] {
        let comp = run_pdd(
            &home,
            &state_dir,
            "http://127.0.0.1:9",
            &["completion", shell],
        );
        assert_eq!(comp.code, 0);
        assert!(
            comp.stdout.contains("leave"),
            "{shell} completion must include `leave`"
        );
    }
}

#[test]
fn non_owner_remove_returns_leave_hint_preflight_and_on_server_403_without_mutating_state() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("state");
    let paths = seed_all_provider_local_state(&home, &state_dir);
    let state_before = fs::read_to_string(&paths.state_file).unwrap();

    let cloud = LeaveFakeCloud::start(vec![
        json!({
            "account_id": "acc_team_codex",
            "label": "team-codex",
            "provider": "codex",
            "state": "cooling",
            "is_owner": false,
            "shared": true,
            "owner_login": "owner-a",
            "revoked": false
        }),
        json!({
            "account_id": "acc_team_claude",
            "label": "team-claude",
            "provider": "claude",
            "state": "ready",
            "share_type": "team_share",
            "owner_login": "owner-a",
            "revoked": false
        }),
        json!({
            "account_id": "acc_org_agy",
            "label": "org-agy",
            "provider": "agy",
            "state": "ready",
            "access_type": "org_share",
            "owner_login": "owner-b",
            "revoked": false
        }),
        json!({
            "account_id": "acc_dup_owned",
            "label": "dup-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "revoked": false
        }),
        json!({
            "account_id": "acc_dup_shared",
            "label": "dup-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": false,
            "owner_login": "owner-c",
            "revoked": false
        }),
        // Cold/stale metadata omitting is_owner/shared so DELETE reaches server 403
        json!({
            "account_id": "acc_cold_direct",
            "label": "cold-direct",
            "provider": "codex",
            "state": "ready",
            "revoked": false
        }),
        json!({
            "account_id": "acc_cold_org",
            "label": "cold-org",
            "provider": "agy",
            "state": "ready",
            "revoked": false
        }),
        json!({
            "account_id": "acc_waitlist",
            "label": "waitlist-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "revoked": false
        }),
    ]);
    {
        let mut st = cloud.state.lock().unwrap();
        st.delete_override.insert(
            "acc_cold_direct".into(),
            (
                403,
                json!({ "error": { "code": "owner_only", "message": "Only the owner can delete this seat." } }),
            ),
        );
        st.delete_override.insert(
            "acc_cold_org".into(),
            (
                403,
                json!({ "detail": "Only the account owner can remove this account." }),
            ),
        );
        st.delete_override.insert(
            "acc_waitlist".into(),
            (
                403,
                json!({ "error": { "code": "waitlist", "message": "Waitlist approval required." } }),
            ),
        );
    }

    // 1. Pre-flight refusals (direct share, team share, org share, disambiguated ID)
    for (args, expected_cmd) in [
        (
            &["accounts", "remove", "team-codex"][..],
            "pdd accounts leave team-codex",
        ),
        (
            &["accounts", "remove", "team-claude"][..],
            "pdd accounts leave team-claude",
        ),
        (
            &["accounts", "remove", "org-agy", "--provider", "agy"][..],
            "pdd accounts leave org-agy --provider agy",
        ),
        (
            &[
                "accounts",
                "remove",
                "acc_dup_shared",
                "--provider",
                "codex",
            ][..],
            "pdd accounts leave acc_dup_shared --provider codex",
        ),
    ] {
        let out = run_pdd(&home, &state_dir, &cloud.origin, args);
        assert_eq!(
            out.code, 1,
            "args={args:?} stdout={} stderr={}",
            out.stdout, out.stderr
        );
        assert_eq!(out.stdout, "", "args={args:?}");
        assert!(
            out.stderr.contains(expected_cmd),
            "args={args:?} expected `{expected_cmd}` in stderr: {}",
            out.stderr
        );
    }
    assert!(
        !cloud.requests().iter().any(|(m, _)| m == "DELETE"),
        "pre-flight non-owner remove must send zero DELETE requests: {:?}",
        cloud.requests()
    );

    // 2. Server-403 fallback refusals (cold/stale metadata for direct & org shares)
    for (args, expected_cmd) in [
        (
            &["accounts", "remove", "cold-direct"][..],
            "pdd accounts leave cold-direct",
        ),
        (
            &["accounts", "remove", "cold-org", "--provider", "agy"][..],
            "pdd accounts leave cold-org --provider agy",
        ),
    ] {
        let out = run_pdd(&home, &state_dir, &cloud.origin, args);
        assert_eq!(out.code, 1, "args={args:?} stderr={}", out.stderr);
        assert_eq!(out.stdout, "");
        assert!(
            out.stderr.contains(expected_cmd),
            "args={args:?} expected `{expected_cmd}` in stderr: {}",
            out.stderr
        );
    }

    // 3. Waitlist 403 must NOT falsely emit a `leave` hint
    let wl = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "remove", "waitlist-seat"],
    );
    assert_eq!(wl.code, 1);
    assert!(wl.stderr.contains("Waitlist approval required"));
    assert!(!wl.stderr.contains("pdd accounts leave"));

    // 4. Local state and caches must be completely untouched
    assert_eq!(fs::read_to_string(&paths.state_file).unwrap(), state_before);
    assert!(paths.codex_shared_lease.exists());
    assert!(paths.codex_cache_left.exists());
    assert!(paths.claude_v2_lease.exists());
    assert!(paths.agy_shared_ptr.exists());
    assert!(paths.agy_idle_lease_dir.exists());
}

#[test]
fn leave_clears_all_local_state_caches_and_pointers_for_codex_claude_and_agy() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state_dir = tmp.path().join("state");
    let paths = seed_all_provider_local_state(&home, &state_dir);

    let cloud = LeaveFakeCloud::start(vec![
        json!({
            "account_id": "acc_team_codex",
            "label": "team-codex",
            "provider": "codex",
            "state": "cooling",
            "is_owner": false,
            "shared": true,
            "owner_login": "owner-a",
            "revoked": false
        }),
        json!({
            "account_id": "acc_owned_codex",
            "label": "owned-codex",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "revoked": false
        }),
        json!({
            "account_id": "acc_team_claude",
            "label": "team-claude",
            "provider": "claude",
            "state": "ready",
            "is_owner": false,
            "shared": true,
            "share_type": "team_share",
            "owner_login": "owner-a",
            "revoked": false
        }),
        json!({
            "account_id": "acc_org_agy",
            "label": "org-agy",
            "provider": "agy",
            "state": "ready",
            "is_owner": false,
            "shared": true,
            "access_type": "org_share",
            "owner_login": "owner-b",
            "revoked": false
        }),
    ]);

    // 1. Failed leave (HTTP 500) must leave local state and caches untouched.
    cloud.state.lock().unwrap().leave_override.insert(
        "acc_team_claude".into(),
        (
            500,
            json!({ "error": { "code": "internal_error", "message": "Temporary error" } }),
        ),
    );
    let fail = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "leave", "team-claude", "--provider", "claude"],
    );
    assert_eq!(fail.code, 1);
    assert!(paths.claude_v2_lease.exists());
    assert!(paths.claude_managed_settings.exists());
    cloud
        .state
        .lock()
        .unwrap()
        .leave_override
        .remove("acc_team_claude");

    // 2. Leave direct-shared pinned Codex seat
    let left_codex = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "leave", "team-codex"],
    );
    assert_eq!(left_codex.code, 0, "stderr: {}", left_codex.stderr);
    assert_eq!(
        left_codex.stdout.trim(),
        "Left shared account \"team-codex\"."
    );
    assert!(
        !paths.codex_managed_auth.exists(),
        "managed codex auth.json must be removed"
    );
    assert!(
        !paths.codex_shared_lease.exists(),
        "shared codex lease.json must be removed"
    );
    assert!(
        !paths.codex_shared_auth.exists(),
        "shared codex auth.json must be removed"
    );
    assert!(
        !paths.codex_cache_left.exists(),
        "codex-cache for left seat must be purged"
    );
    assert!(
        paths.codex_cache_kept.exists(),
        "codex-cache for remaining owned seat must stay"
    );
    assert!(
        paths.personal_codex_auth.exists(),
        "personal ~/.codex/auth.json must stay"
    );

    let st_after_codex: Value =
        serde_json::from_str(&fs::read_to_string(&paths.state_file).unwrap()).unwrap();
    assert!(st_after_codex["active"].get("codex").is_none());
    assert!(st_after_codex["reauth"].get("acc_team_codex").is_none());
    assert!(st_after_codex["sign_in_clearances"]
        .get("acc_team_codex")
        .is_none());
    assert_eq!(
        st_after_codex["active"]["claude"]["account_id"],
        "acc_team_claude"
    );
    assert_eq!(st_after_codex["active"]["agy"]["account_id"], "acc_org_agy");

    // 3. Leave team-shared Claude seat
    let left_claude = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "leave", "team-claude", "--provider", "claude"],
    );
    assert_eq!(left_claude.code, 0, "stderr: {}", left_claude.stderr);
    assert_eq!(
        left_claude.stdout.trim(),
        "Left shared account \"team-claude\"."
    );
    assert!(
        !paths.claude_managed_settings.exists(),
        "managed claude settings.json must be removed"
    );
    assert!(
        !paths.claude_v2_lease.exists(),
        "claude v2 lease.json must be removed"
    );
    assert!(
        !paths.claude_legacy_lease.exists(),
        "claude legacy lease.json must be removed"
    );
    assert!(
        paths.personal_claude_settings.exists(),
        "personal ~/.claude/settings.json must stay"
    );

    let st_after_claude: Value =
        serde_json::from_str(&fs::read_to_string(&paths.state_file).unwrap()).unwrap();
    assert!(st_after_claude["active"].get("claude").is_none());
    assert!(st_after_claude["reauth"].get("acc_team_claude").is_none());
    assert!(st_after_claude["sign_in_clearances"]
        .get("acc_team_claude")
        .is_none());

    // 4. Leave org-shared Agy seat
    let left_agy = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "leave", "org-agy", "--provider", "agy"],
    );
    assert_eq!(left_agy.code, 0, "stderr: {}", left_agy.stderr);
    assert_eq!(left_agy.stdout.trim(), "Left shared account \"org-agy\".");
    assert!(
        !paths.agy_shared_ptr.exists(),
        "agy shared.json must be removed"
    );
    assert!(
        !paths.agy_idle_lease_dir.exists(),
        "idle zero-PID agy lease dir for left seat must be removed"
    );
    assert!(
        paths.agy_live_lease_dir.exists(),
        "live-PID agy lease dir must be preserved"
    );

    let st_after_agy: Value =
        serde_json::from_str(&fs::read_to_string(&paths.state_file).unwrap()).unwrap();
    assert!(st_after_agy["active"].get("agy").is_none());
    assert!(
        st_after_agy.get("reauth").is_none()
            || st_after_agy["reauth"].as_object().unwrap().is_empty()
    );
    assert!(
        st_after_agy.get("sign_in_clearances").is_none()
            || st_after_agy["sign_in_clearances"]
                .as_object()
                .unwrap()
                .is_empty()
    );
    assert_eq!(st_after_agy["providers"], json!(["codex"]));
    assert_eq!(st_after_agy["enrolled"], json!(true));

    // 5. Subsequent `pdd accounts --json` and `pdd accounts whoami --json` stop referencing left seats
    let list_out = run_pdd(&home, &state_dir, &cloud.origin, &["accounts", "--json"]);
    assert_eq!(list_out.code, 0, "stderr: {}", list_out.stderr);
    let list_json: Value = serde_json::from_str(&list_out.stdout).unwrap();
    let labels: Vec<&str> = list_json["accounts"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|a| a["label"].as_str())
        .collect();
    assert_eq!(labels, vec!["owned-codex"]);
    assert_eq!(list_json["active"], json!({}));

    let whoami_out = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "whoami", "--json"],
    );
    assert_eq!(whoami_out.code, 0, "stderr: {}", whoami_out.stderr);
    let whoami_json: Value = serde_json::from_str(&whoami_out.stdout).unwrap();
    assert_eq!(whoami_json["defaults"], json!({}));

    // 6. Verify subsequent `pdd accounts sync --provider codex` leases the remaining owned seat
    // without passing the left account_id as current_account_id!
    let sync_out = run_pdd(
        &home,
        &state_dir,
        &cloud.origin,
        &["accounts", "sync", "--provider", "codex"],
    );
    assert_eq!(sync_out.code, 0, "stderr: {}", sync_out.stderr);
    assert!(
        sync_out.stdout.contains("owned-codex"),
        "stdout: {}",
        sync_out.stdout
    );
    let lease_reqs = cloud.state.lock().unwrap().lease_requests.clone();
    assert_eq!(lease_reqs.len(), 1);
    assert!(
        lease_reqs[0]["current_account_id"].is_null(),
        "sync after leave must not reference left account_id: {}",
        lease_reqs[0]
    );
}
