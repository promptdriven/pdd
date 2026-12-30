//! Ports of the JS accounts and Cloud tool tests that ran against the native `pdd`
//! binary (`test/accounts-list-table.test.mjs`, `test/cloud-tool-subcommands.test.mjs`,
//! `test/pdd-agy.test.mjs`, and the `accounts codex` part of `test/cli-surface-e2e.test.mjs`).
//! Every test uses a loopback fake PDD Cloud and fake tool scripts; never the real cloud.

#[path = "parity/accounts/account_replacement.rs"]
mod account_replacement;

#[path = "parity/accounts/accounts_reauth.rs"]
mod accounts_reauth;

#[cfg(unix)]
#[path = "parity/accounts/wrapper_flag_ordering_hint.rs"]
mod wrapper_flag_ordering_hint;

#[path = "parity/accounts/accounts_verify.rs"]
mod accounts_verify;

#[path = "parity/accounts/accounts_claude_reset.rs"]
mod accounts_claude_reset;
#[path = "parity/accounts/accounts_leave_ux.rs"]
mod accounts_leave_ux;
#[path = "parity/accounts/accounts_policy_switches.rs"]
mod accounts_policy_switches;

#[path = "parity/codex_import_scrub.rs"]
mod codex_import_scrub;

#[path = "parity/mock_lint.rs"]
mod mock_lint;

#[path = "../../test-support/executable.rs"]
mod test_executable;

use pdd_accounts::core::pty::PtyHandle;
use pdd_cli::parse_argv;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::{tempdir, TempDir};

// ---------------------------------------------------------------------------
// Small helpers (each integration test file is its own crate)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct Req {
    method: String,
    path: String,
    body: Value,
}

type Handler = dyn Fn(&Req, &str) -> (u16, Value, String) + Send + Sync;

/// Loopback fake PDD Cloud. Each connection is handled on its own thread.
struct FakeCloud {
    origin: String,
    requests: Arc<Mutex<Vec<Req>>>,
}

impl FakeCloud {
    fn start(handler: impl Fn(&Req, &str) -> (u16, Value) + Send + Sync + 'static) -> Self {
        Self::start_with_headers(move |req, origin| {
            let (status, body) = handler(req, origin);
            (status, body, String::new())
        })
    }

    fn start_with_headers(
        handler: impl Fn(&Req, &str) -> (u16, Value, String) + Send + Sync + 'static,
    ) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let requests = Arc::new(Mutex::new(Vec::new()));
        let handler: Arc<Handler> = Arc::new(handler);
        let (reqs, org) = (Arc::clone(&requests), origin.clone());
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let (reqs, handler, org) = (Arc::clone(&reqs), Arc::clone(&handler), org.clone());
                thread::spawn(move || serve(stream, &reqs, handler.as_ref(), &org));
            }
        });
        Self { origin, requests }
    }

    fn requests(&self) -> Vec<Req> {
        self.requests.lock().unwrap().clone()
    }
}

fn serve(mut stream: TcpStream, reqs: &Mutex<Vec<Req>>, handler: &Handler, origin: &str) {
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
        if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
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
    let body = serde_json::from_slice(&buf).unwrap_or(Value::Null);
    let req = Req { method, path, body };
    reqs.lock().unwrap().push(req.clone());
    let (status, payload, headers) = handler(&req, origin);
    let text = payload.to_string();
    let _ = write!(
        stream,
        "HTTP/1.1 {status} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n{headers}\r\n{text}",
        text.len()
    );
    let _ = stream.flush();
}

fn pdd() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

fn env_map(pairs: &[(&str, String)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(k, v)| ((*k).to_string(), v.clone()))
        .collect()
}

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

fn run(args: &[&str], cwd: &Path, env: &BTreeMap<String, String>) -> Out {
    let out = Command::new(pdd())
        .args(args)
        .current_dir(cwd)
        .env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    Out {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
    }
}

/// Runs `pdd` on a real PTY and returns everything it printed (CRLF folded to LF).
fn run_on_pty(args: &[&str], cwd: &Path, env: &BTreeMap<String, String>) -> String {
    let args: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
    let mut pty = PtyHandle::spawn(pdd(), &args, cwd, env, 50, 400).unwrap();
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut acc = Vec::new();
    loop {
        let chunk = pty.read_available(100).unwrap_or_default();
        acc.extend_from_slice(&chunk);
        if chunk.is_empty() && pty.try_wait().unwrap().is_some() {
            loop {
                let rest = pty.read_available(50).unwrap_or_default();
                if rest.is_empty() {
                    break;
                }
                acc.extend_from_slice(&rest);
            }
            break;
        }
        assert!(Instant::now() < deadline, "pdd on PTY did not exit");
    }
    assert_eq!(pty.wait_exit().unwrap(), 0);
    String::from_utf8_lossy(&acc).replace("\r\n", "\n")
}

fn write_exec(path: &Path, body: &str) {
    test_executable::write_executable(path, body, 0o755);
}
// ---------------------------------------------------------------------------
// test/accounts-list-table.test.mjs
// ---------------------------------------------------------------------------

fn seat(label: &str, fields: Value) -> Value {
    let mut out = json!({
        "account_id": label, "label": label, "provider": "codex", "state": "ready", "is_owner": true,
    });
    for (k, v) in fields.as_object().unwrap() {
        out[k] = v.clone();
    }
    out
}

fn default_seats() -> Vec<Value> {
    vec![
        seat("extra", json!({ "provider": "extra" })),
        seat("paused-cx", json!({ "state": "paused" })),
        seat(
            "sign-in-cx",
            json!({ "state": "reauth_required", "five_hour_used_percent": 23, "weekly_used_percent": 29,
            "weekly_reset_at": "2026-12-11T20:21:00Z",
            "last_refresh_at": "2001-01-01T12:34:56Z", "access_token_expires_at": "2001-01-02T12:34:56Z" }),
        ),
        seat(
            "fast-cx",
            json!({ "is_owner": false, "owner_login": "teammate", "five_hour_used_percent": 50, "weekly_used_percent": 2,
            "weekly_reset_at": "2026-12-10T20:19:00Z", "five_hour_reset_at": "2026-12-09T16:15:48Z",
            "last_refresh_at": "2026-12-08T20:12:34Z", "access_token_expires_at": "2026-12-15T20:11:22Z" }),
        ),
        seat("claude-cx", json!({ "provider": "claude" })),
        seat(
            "cool-late",
            json!({ "state": "cooling", "weekly_used_percent": 100,
            "weekly_reset_at": "2026-12-11T20:00:00Z", "cooling_until": "2026-12-08" }),
        ),
        seat(
            "default-cx",
            json!({ "five_hour_used_percent": 80, "weekly_used_percent": 81 }),
        ),
        seat("agy-cx", json!({ "provider": "agy" })),
        seat(
            "cool-soon",
            json!({ "state": "cooling", "five_hour_used_percent": 100,
            "five_hour_reset_at": "2026-12-12T20:00:00Z", "weekly_reset_at": "2026-12-12T20:00:00Z",
            "cooling_until": "2026-12-09T20:00:00Z" }),
        ),
        seat(
            "mid-cx",
            json!({ "five_hour_used_percent": 51, "weekly_used_percent": 25 }),
        ),
        seat(
            "cool-no-date",
            json!({ "state": "cooling", "weekly_used_percent": 100 }),
        ),
        seat(
            "agy-sign-in",
            json!({ "provider": "agy", "state": "reauth_required", "is_owner": false, "owner_login": "teammate" }),
        ),
        seat(
            "legacy+label",
            json!({ "provider": "agy", "state": "reauth_required" }),
        ),
        seat(
            "missing-label",
            json!({ "label": null, "provider": "agy", "state": "reauth_required" }),
        ),
        seat("malformed-seat", json!({ "label": 9, "provider": 42 })),
    ]
}

fn pending_invites() -> Value {
    json!([
        { "account_id": "other", "invite_id": "new-invite", "label": "guest", "provider": "claude" },
        { "account_id": "fast-cx", "invite_id": "listed-invite" },
    ])
}

struct TableFixture {
    _root: TempDir,
    cwd: PathBuf,
    cloud: FakeCloud,
    env: BTreeMap<String, String>,
}

impl TableFixture {
    fn new(records: Vec<Value>) -> Self {
        let body = json!({ "accounts": records, "pending_invites": pending_invites() });
        let cloud = FakeCloud::start(move |req, _| {
            if req.method == "GET" && req.path == "/v1/accounts?refresh=true" {
                (200, body.clone())
            } else {
                (501, json!({}))
            }
        });
        Self::with_cloud(cloud)
    }

    fn with_cloud(cloud: FakeCloud) -> Self {
        let root = tempdir().unwrap();
        let state = root.path().join("state");
        fs::create_dir_all(&state).unwrap();
        fs::write(
            state.join("accounts-state.json"),
            json!({
                "version": 1, "enrolled": true, "providers": ["codex", "claude", "agy"],
                "active": { "codex": { "account_id": "default-cx", "label": "default-cx", "provider": "codex" } },
            })
            .to_string(),
        )
        .unwrap();
        let env = env_map(&[
            ("PATH", std::env::var("PATH").unwrap_or_default()),
            ("HOME", root.path().display().to_string()),
            ("PDD_STATE_DIR", state.display().to_string()),
            ("PDD_CLOUD_URL", cloud.origin.clone()),
            ("TZ", "America/Los_Angeles".to_string()),
            ("GH_TOKEN", "fixture-bearer".to_string()),
            ("NO_COLOR", String::new()),
            ("PDD_NO_UPDATE_CHECK", "1".to_string()),
        ]);
        Self {
            cwd: root.path().to_path_buf(),
            _root: root,
            cloud,
            env,
        }
    }

    fn invoke(&self, args: &[&str], extra: &[(&str, &str)]) -> String {
        let mut env = self.env.clone();
        for (k, v) in extra {
            env.insert((*k).to_string(), (*v).to_string());
        }
        let out = run(args, &self.cwd, &env);
        assert_eq!(out.code, 0, "pdd {args:?} failed: {}", out.stderr);
        out.stdout
    }

    fn assert_only_refresh_gets(&self, count: usize) {
        let seen: Vec<(String, String)> = self
            .cloud
            .requests()
            .into_iter()
            .map(|r| (r.method, r.path))
            .collect();
        let want = vec![("GET".to_string(), "/v1/accounts?refresh=true".to_string()); count];
        assert_eq!(seen, want);
    }
}

fn ansi_re() -> Regex {
    Regex::new(r"\x1b\[[0-9;]*m").unwrap()
}

fn iso_re() -> Regex {
    Regex::new(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}").unwrap()
}

/// The `--json` payload without the clock-dependent check-age fields, which must all be present.
fn without_check_ages(mut payload: Value) -> Value {
    for account in payload["accounts"].as_array_mut().unwrap() {
        let obj = account.as_object_mut().unwrap();
        for key in [
            "quota_checked_at",
            "quota_age_seconds",
            "signin_verified_at",
            "signin_age_seconds",
            "stale",
        ] {
            assert!(obj.remove(key).is_some(), "{key}");
        }
    }
    payload
}

/// A table row without its trailing `CHECKED` cell.
fn before_checked(line: &str) -> &str {
    line.rsplit_once("  quota ")
        .map_or(line, |(head, _)| head)
        .trim_end()
}

/// The row for `label`, without its trailing `CHECKED` cell.
fn row<'a>(lines: &[&'a str], label: &str) -> &'a str {
    lines
        .iter()
        .find(|l| {
            let trimmed = l.trim_start();
            trimmed.starts_with(label)
                && !trimmed[label.len()..].starts_with(':')
                && !trimmed[label.len()..].starts_with(" (")
        })
        .map(|l| before_checked(l))
        .unwrap_or_else(|| panic!("no row for {label}"))
}

fn assert_match(text: &str, pattern: &str) {
    assert!(
        Regex::new(pattern).unwrap().is_match(text),
        "expected /{pattern}/ in:\n{text}"
    );
}

#[test]
fn accounts_table_groups_sorts_masks_stale_values_and_uses_local_time() {
    let fx = TableFixture::new(default_seats());
    let output = fx.invoke(&["accounts"], &[]);
    let lines: Vec<&str> = output.trim_end().lines().collect();

    let label_re = Regex::new(r"^(?:\* |  )([a-z][\w+-]*)\s+").unwrap();
    let labels: Vec<&str> = lines
        .iter()
        .filter_map(|l| label_re.captures(l).map(|c| c.get(1).unwrap().as_str()))
        .filter(|l| *l != "new-invite")
        .collect();
    assert_eq!(
        labels,
        [
            "default-cx",
            "fast-cx",
            "mid-cx",
            "cool-soon",
            "cool-late",
            "cool-no-date",
            "paused-cx",
            "sign-in-cx",
            "claude-cx",
            "agy-cx",
            "agy-sign-in",
            "legacy+label",
            "missing-label",
            "malformed-seat",
            "extra",
        ]
    );
    let heading_re = Regex::new(r"^(CODEX|CLAUDE|ANTIGRAVITY|EXTRA)\b|^-$").unwrap();
    let headings: Vec<&str> = lines
        .iter()
        .filter(|l| heading_re.is_match(l))
        .map(|l| l.split_whitespace().next().unwrap())
        .collect();
    assert_eq!(headings, ["CODEX", "CLAUDE", "ANTIGRAVITY", "-", "EXTRA"]);
    let dash = lines.iter().position(|l| *l == "-").unwrap();
    assert_match(lines[dash + 1], r"^  malformed-seat\s+you\s+");

    assert!(lines[0].starts_with("Cached"), "{}", lines[0]);
    assert!(output.contains("Pool Summary"), "{output}");
    assert!(output.contains("⚠ Attention"), "{output}");
    // Shared seat: owner, quota left, reset time in local time, then RC EXPIRES, CREDITS and INTERPRETER.
    let codex_header = lines
        .iter()
        .find(|l| l.starts_with("CODEX"))
        .expect("CODEX header");
    assert!(
        codex_header.contains("RC EXPIRES  CREDITS  INTERPRETER"),
        "{codex_header}"
    );
    assert_match(
        row(&lines, "fast-cx"),
        r"teammate\s+50%\s+98%\s+Thu 12/10 12:19\s+ready\s+—\s+—\s+—\s+off$",
    );
    // A seat that needs sign-in hides stale quota and shows plain "sign in" with no footnote number.
    assert_match(
        row(&lines, "sign-in-cx"),
        r"you\s+—\s+—\s+—\s+sign in\s+—\s+—\s+—\s+off$",
    );
    assert!(!Regex::new(r"(?m)^\(\d+\) ").unwrap().is_match(&output));
    assert!(!Regex::new(r"(?m)^(?:Codex|Claude|Antigravity): ")
        .unwrap()
        .is_match(&output));
    assert!(
        output.contains("Re-sign in your seats:")
            && output.contains(
                "sign-in-cx: pdd accounts add --provider codex --label sign-in-cx --replace"
            )
            && output.contains(
                "legacy+label: select an unambiguous seat in pdd accounts status before replacing"
            )
            && output.contains(
                "missing-label: select an unambiguous seat in pdd accounts status before replacing"
            )
            && !output.contains("<provider>")
            && !output.contains("<label>"),
        "{output}"
    );
    assert!(!output.contains("agy-sign-in: pdd accounts add"));
    assert!(!Regex::new(r"--label (?:legacy[-+]label|missing-label)")
        .unwrap()
        .is_match(&output));

    assert_match(&output, r"  default-cx\s+you\s+20%\s+19%.*◆ default");
    assert_match(row(&lines, "claude-cx"), r"ready$");
    assert_eq!(
        row(&lines, "fast-cx").find('%'),
        row(&lines, "mid-cx").find('%')
    );
    assert!(output.contains("new-invite"));
    assert!(!output.contains("listed-invite"));
    assert!(!iso_re().is_match(&output));
    assert!(!ansi_re().is_match(&output));

    let utc = fx.invoke(&["accounts", "list"], &[("TZ", "UTC")]);
    assert!(utc.contains("Thu 12/10 20:19"), "{utc}");
    fx.assert_only_refresh_gets(2);
}

fn you_rows(output: &str) -> BTreeMap<String, Vec<String>> {
    let re = Regex::new(r"^  [a-z][\w-]*\s+you\s+").unwrap();
    output
        .lines()
        .filter(|l| re.is_match(l))
        .map(|l| {
            let mut f = l.split_whitespace().map(String::from);
            (f.next().unwrap(), f.collect())
        })
        .collect()
}

fn you_order(output: &str) -> Vec<String> {
    let re = Regex::new(r"^  ([a-z][\w-]*)\s+you\s+").unwrap();
    output
        .lines()
        .filter_map(|l| re.captures(l).map(|c| c[1].to_string()))
        .collect()
}

#[test]
fn accounts_list_shows_antigravity_model_group_quotas() {
    let record = seat(
        "seat-a",
        json!({
            "provider": "agy",
            "five_hour_used_percent": 72.85, "weekly_used_percent": 36.43,
            "five_hour_reset_at": "2026-12-08T05:49:56Z",
            "weekly_reset_at": "2026-12-15T00:49:56Z",
            "last_refresh_at": "2026-12-08T01:00:00Z",
            "access_token_expires_at": "2099-01-01T02:00:00Z",
            "quota_as_of": "2026-12-08T03:00:00Z",
            "agy_quota_groups": [
                { "name": "Gemini Models", "buckets": [
                    { "window": "weekly", "reset_time": "2026-12-15T00:50:47Z", "remaining_percent": 92.38916 },
                    { "window": "5h", "reset_time": "2026-12-08T05:50:47Z", "remaining_percent": 69.859576 }
                ] },
                { "name": "Claude and GPT models", "buckets": [
                    { "window": "weekly", "reset_time": "2026-12-15T00:49:56Z", "remaining_percent": 63.57311 },
                    { "window": "5h", "reset_time": "2026-12-08T05:49:56Z", "remaining_percent": 27.146223 }
                ] }
            ]
        }),
    );
    let fx = TableFixture::new(vec![record.clone()]);
    let compact = fx.invoke(&["accounts", "list"], &[]);
    assert!(!compact.contains("INTERPRETER"), "{compact}");
    let lines: Vec<_> = compact.lines().collect();
    let gemini = row(&lines, "Gemini");
    let claude = row(&lines, "Claude/GPT");
    assert_match(gemini, r"^ {4}Gemini\s+70%\s+92%\s+Mon 12/14 16:50$");
    assert_match(claude, r"^ {4}Claude/GPT\s+27%\s+64%\s+Mon 12/14 16:49$");
    let main = row(&lines, "seat-a");
    assert_match(main, r"^  seat-a\s+you\s+ready$");
    let index = lines
        .iter()
        .position(|line| line.starts_with(main))
        .unwrap();
    assert_eq!(&lines[index + 1..index + 3], &[gemini, claude]);
    let header_index = lines
        .iter()
        .position(|line| line.starts_with("ANTIGRAVITY"))
        .unwrap();
    let header = lines[header_index];
    let columns: Vec<_> = header.match_indices("WEEK").map(|(i, _)| i).collect();
    for line in [gemini, claude] {
        assert_eq!(line.find('%'), header.find("5H").map(|i| i + 1));
        assert_eq!(line.rfind('%'), Some(columns[0] + 3));
        assert_eq!(line.find("Mon"), Some(columns[1]));
    }
    assert!(lines[header_index..index + 3]
        .iter()
        .all(|line| line.chars().count() <= 100));
    assert!(!lines.iter().any(|line| line.starts_with("Antigravity:")));

    let colored = run_on_pty(&["accounts", "list"], &fx.cwd, &fx.env);
    for (value, color) in [("70%", 32), ("92%", 32), ("27%", 33), ("64%", 32)] {
        assert!(colored.contains(&format!("\x1b[{color}m{value}\x1b[0m")));
    }
    assert_eq!(ansi_re().replace_all(&colored, ""), compact);

    let json_text = fx.invoke(&["accounts", "list", "--json"], &[]);
    let payload: Value = serde_json::from_str(&json_text).unwrap();
    assert_eq!(
        payload["accounts"][0]["quota_checked_at"],
        "2026-12-08T03:00:00.000Z"
    );
    let payload = without_check_ages(payload);
    let mut expected = record;
    expected["interpreter_enabled"] = json!(false);
    expected["access_token_expires_at"] = json!("[redacted]");
    expected["five_hour_left_percent"] = json!(27);
    expected["weekly_left_percent"] = json!(64);
    expected["active_sessions"] = json!(0);
    expected["active_pids"] = json!([]);
    expected["selection_state"] = json!("none");
    assert_eq!(payload["accounts"], json!([expected]));
    fx.assert_only_refresh_gets(3);
}

#[test]
fn accounts_list_falls_back_and_masks_antigravity_group_quotas() {
    let fallback = json!({
        "provider": "agy", "five_hour_used_percent": 72.85, "weekly_used_percent": 36.43,
        "weekly_reset_at": "2026-12-15T00:49:56Z", "five_hour_reset_at": "2026-12-08T05:49:56Z"
    });
    let mut records = vec![seat("seat-a", fallback.clone())];
    for (label, groups) in [
        ("seat-b", Value::Null),
        ("seat-c", json!([])),
        ("seat-d", json!({ "name": "Gemini Models" })),
        (
            "seat-e",
            json!([false, { "name": 42 }, { "name": " \n\t\x1b[31m" }]),
        ),
    ] {
        let mut fields = fallback.clone();
        fields["agy_quota_groups"] = groups;
        records.push(seat(label, fields));
    }
    let mut masked = fallback.clone();
    masked["state"] = json!("reauth_required");
    masked["agy_quota_groups"] = json!([{ "name": "Gemini Models", "buckets": [
        { "window": "5h", "remaining_percent": 99, "reset_time": "2026-12-08T07:00:00Z" }
    ] }]);
    records.push(seat("seat-f", masked));
    let fx = TableFixture::new(records);
    let table = fx.invoke(&["accounts", "list"], &[]);
    let lines: Vec<_> = table.lines().collect();
    for label in ["seat-a", "seat-b", "seat-c", "seat-d", "seat-e"] {
        assert_match(
            row(&lines, label),
            r"you\s+27%\s+64%\s+Mon 12/14 16:49\s+ready$",
        );
    }
    assert_match(row(&lines, "seat-f"), r"you\s+—\s+—\s+—\s+sign in$");
    assert!(!lines.iter().any(|line| line.starts_with("    ")));
    assert!(!lines.iter().any(|line| line.starts_with("Antigravity:")));
    assert!(lines.contains(
        &"  • Re-sign in your seat (seat-f): pdd accounts add --provider agy --label seat-f --replace"
    ));
    fx.assert_only_refresh_gets(1);
}

#[test]
fn accounts_list_sanitizes_future_group_names_before_coloring() {
    let fx = TableFixture::new(vec![seat(
        "seat-a",
        json!({ "provider": "agy", "agy_quota_groups": [
            { "name": "\x1b[31mPreview\x1b[0m\r\n\tModels Authorization: Bearer ghp_SYNTHETIC_FIXTURE",
              "buckets": [{ "window": "5_HOUR", "remaining_percent": 12 }] }
        ] }),
    )]);
    let colored = run_on_pty(&["accounts", "list"], &fx.cwd, &fx.env);
    let lines: Vec<_> = colored.lines().collect();
    let group = row(&lines, "Preview Models Authorization=[redacted]");
    assert_match(
        group,
        r"^ {4}Preview Models Authorization=\[redacted\]\s+\x1b\[31m12%\x1b\[0m\s+—\s+—$",
    );
    assert!(!colored.contains("SYNTHETIC_FIXTURE"));
    fx.assert_only_refresh_gets(1);
}

#[test]
fn accounts_table_distinguishes_unknown_and_observed_quota() {
    let observed = "2026-12-08T20:12:34Z";
    let fx = TableFixture::new(vec![
        seat(
            "untimed",
            json!({ "provider": "agy", "five_hour_used_percent": 0, "weekly_used_percent": 0 }),
        ),
        seat(
            "reset-only",
            json!({ "provider": "agy", "five_hour_used_percent": null, "weekly_used_percent": 0,
            "weekly_reset_at": "2026-12-10T20:19:00Z" }),
        ),
        seat(
            "observed",
            json!({ "provider": "agy", "five_hour_used_percent": 0, "weekly_used_percent": null, "quota_as_of": observed }),
        ),
        seat(
            "refreshed",
            json!({ "provider": "agy", "five_hour_used_percent": 0, "weekly_used_percent": 0, "refreshed_at": "2016-12-31T23:59:60Z" }),
        ),
        seat(
            "other-window",
            json!({ "provider": "agy", "five_hour_used_percent": 0, "weekly_used_percent": 25,
            "weekly_reset_at": "2026-12-10T20:19:00Z", "quota_as_of": "2026-12-08T24:00:00Z" }),
        ),
        seat(
            "masked",
            json!({ "provider": "agy", "state": "reauth_required", "quota_as_of": observed }),
        ),
    ]);
    let compact = fx.invoke(&["accounts"], &[]);
    assert_eq!(
        you_order(&compact)[..5],
        [
            "reset-only",
            "other-window",
            "untimed",
            "refreshed",
            "observed"
        ]
    );
    let q = you_rows(&compact);
    for (label, five, week) in [
        ("untimed", "100%", "100%"),
        ("reset-only", "—", "100%"),
        ("observed", "100%", "—"),
        ("refreshed", "100%", "100%"),
        ("other-window", "100%", "75%"),
    ] {
        assert_eq!(q[label][1..3], [five, week], "{label}");
    }
    assert!(!iso_re().is_match(&compact));

    let json: Value = serde_json::from_str(&fx.invoke(&["accounts", "--json"], &[])).unwrap();
    assert_eq!(json["accounts"][0]["weekly_left_percent"], 100);
    assert_eq!(json["accounts"][2]["quota_as_of"], observed);
    fx.assert_only_refresh_gets(2);
}

#[test]
fn accounts_list_json_contract_terminal_color_and_rejects_wide() {
    let records = default_seats();
    let fx = TableFixture::new(records.clone());

    for args in [
        &["accounts", "--wide"][..],
        &["accounts", "list", "--wide"][..],
    ] {
        let out = run(args, &fx.cwd, &fx.env);
        assert_eq!(out.code, 2, "expected exit 2 when --wide is passed");
        assert!(
            out.stderr.contains("--wide"),
            "expected --wide in error stderr"
        );
    }

    let json_text = fx.invoke(&["accounts", "--json"], &[]);
    let payload: Value = serde_json::from_str(&json_text).unwrap();
    let mut keys: Vec<&String> = payload.as_object().unwrap().keys().collect();
    keys.sort();
    assert_eq!(
        keys,
        [
            "accounts",
            "active",
            "list_source",
            "live_sessions",
            "pending_invites",
        ]
    );
    assert_eq!(payload["list_source"], "live");
    let left: [(Option<i64>, Option<i64>); 15] = [
        (None, None),
        (None, None),
        (Some(77), Some(71)),
        (Some(50), Some(98)),
        (None, None),
        (None, Some(0)),
        (Some(20), Some(19)),
        (None, None),
        (Some(0), None),
        (Some(49), Some(75)),
        (None, Some(0)),
        (None, None),
        (None, None),
        (None, None),
        (None, None),
    ];
    let expected: Vec<Value> = records
        .iter()
        .zip(left)
        .map(|(record, (five, week))| {
            let mut r = record.clone();
            r["interpreter_enabled"] = json!(false);
            // The native CLI never prints the token expiry; it stays a redacted marker.
            if r.get("access_token_expires_at").is_some() {
                r["access_token_expires_at"] = json!("[redacted]");
            }
            r["five_hour_left_percent"] = json!(five);
            r["weekly_left_percent"] = json!(week);
            r["active_sessions"] = json!(0);
            r["active_pids"] = json!([]);
            r["selection_state"] = json!(if r["account_id"] == "default-cx" {
                "default"
            } else {
                "none"
            });
            r
        })
        .collect();
    // The check-age fields depend on the clock: check them, then compare the rest.
    let sign_in = &payload["accounts"][2];
    assert_eq!(sign_in["signin_verified_at"], "2001-01-01T12:34:56.000Z");
    assert_eq!(sign_in["stale"], true);
    assert_eq!(payload["accounts"][0]["quota_checked_at"], Value::Null);
    assert_eq!(payload["accounts"][0]["stale"], false);
    let payload = without_check_ages(payload);
    assert_eq!(payload["accounts"], Value::Array(expected));
    assert_eq!(payload["pending_invites"], pending_invites());
    assert_eq!(payload["active"]["codex"]["account_id"], "default-cx");
    let again: Value =
        serde_json::from_str(&fx.invoke(&["accounts", "list", "--json"], &[])).unwrap();
    assert_eq!(payload, without_check_ages(again));

    let mut pty_env = fx.env.clone();
    pty_env.insert("PDD_NON_INTERACTIVE".into(), "1".into());
    let colored = run_on_pty(&["accounts"], &fx.cwd, &pty_env);
    for (value, color) in [
        ("50%", 32),
        ("49%", 33),
        ("20%", 33),
        ("19%", 31),
        ("ready", 32),
        ("cooling", 33),
        ("sign in", 31),
    ] {
        assert!(
            colored.contains(&format!("\x1b[{color}m{value}\x1b[0m")),
            "expected color {color} for {value}:\n{colored}"
        );
    }
    let mut no_color_env = pty_env.clone();
    no_color_env.insert("NO_COLOR".into(), "1".into());
    let plain = run_on_pty(&["accounts"], &fx.cwd, &no_color_env);
    assert!(!ansi_re().is_match(&plain));
    assert_eq!(ansi_re().replace_all(&colored, ""), plain);
    fx.assert_only_refresh_gets(4);
}

#[test]
fn accounts_whoami_and_current_cli_work_offline_on_binary() {
    let root = tempdir().unwrap();
    let state = root.path().join("state");
    fs::create_dir_all(&state).unwrap();
    fs::write(
        state.join("accounts-state.json"),
        json!({
            "version": 1,
            "enrolled": true,
            "providers": ["claude", "codex"],
            "active": {
                "claude": { "account_id": "cl-1", "label": "glt-claude2", "provider": "claude", "pin": false, "auto_rotate": true }
            }
        })
        .to_string(),
    )
    .unwrap();
    // Point PDD_ACCOUNTS_URL at an unreachable port to prove whoami/current never hit the network.
    let env = env_map(&[
        ("HOME", root.path().to_string_lossy().into_owned()),
        ("PDD_STATE_DIR", state.to_string_lossy().into_owned()),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
        ("PDD_ACCOUNTS_URL", "http://127.0.0.1:1".to_string()),
        ("NO_COLOR", "1".to_string()),
    ]);

    let whoami_help = run(&["accounts", "whoami", "--help"], root.path(), &env);
    assert_eq!(whoami_help.code, 0, "stderr: {}", whoami_help.stderr);
    assert!(
        whoami_help.stdout.contains("whoami"),
        "{}",
        whoami_help.stdout
    );

    let whoami_json = run(&["accounts", "whoami", "--json"], root.path(), &env);
    assert_eq!(whoami_json.code, 0, "stderr: {}", whoami_json.stderr);
    let parsed: Value = serde_json::from_str(&whoami_json.stdout).unwrap();
    assert_eq!(parsed["live_sessions"], json!([]));
    assert_eq!(parsed["current_pane"], Value::Null);
    assert_eq!(parsed["defaults"]["claude"]["label"], "glt-claude2");
    assert_eq!(parsed["defaults"]["claude"]["selection_state"], "default");

    let current_text = run(
        &["accounts", "current", "--provider", "claude"],
        root.path(),
        &env,
    );
    assert_eq!(current_text.code, 0, "stderr: {}", current_text.stderr);
    assert!(
        current_text.stdout.contains("glt-claude2") && current_text.stdout.contains("default"),
        "stdout: {}",
        current_text.stdout
    );
}

// ---------------------------------------------------------------------------
// test/cloud-tool-subcommands.test.mjs
// ---------------------------------------------------------------------------

struct ToolFixture {
    _root: TempDir,
    cwd: PathBuf,
    cloud: FakeCloud,
    env: BTreeMap<String, String>,
}

/// Fake codex/claude/agy: prints each (last FAKE_ARG_COUNT) argument as `[arg]` and exits 37.
const FAKE_TOOL: &str = r#"#!/bin/sh
if [ -n "$FAKE_ARG_COUNT" ] && [ "$FAKE_ARG_COUNT" -gt 0 ]; then shift $(($# - FAKE_ARG_COUNT)); fi
wait_mode=0
for a in "$@"; do printf '[%s]\n' "$a"; [ "$a" = "--fixture-wait" ] && wait_mode=1; done
if [ "$wait_mode" = 1 ]; then
  echo $$ > "$FAKE_PID_FILE"
  i=0; while [ $i -lt 100 ]; do sleep 0.1; i=$((i+1)); done
fi
exit 37
"#;

fn lease_cloud() -> FakeCloud {
    FakeCloud::start(|req, origin| {
        if req.path == "/v1/accounts/lease" {
            let provider = req.body["provider"].clone();
            let id = format!("lse_fake_{}", next_id());
            (
                200,
                json!({
                    "state": "leased",
                    "account": { "account_id": "fake-seat", "label": "team", "provider": provider, "state": "ready" },
                    "lease": {
                        "lease_id": id, "expires_at": "2099-01-01T00:00:00Z", "delivery_mode": "gateway_grant",
                        "gateway_bearer_token": "pddg_synthetic_fixture",
                        "auto_rotate": req.body["auto_rotate"].clone(),
                        "codex_gateway_url": format!("{origin}/v1/codex-gateway"),
                        "anthropic_base_url": format!("{origin}/v1/claude-gateway/{id}"),
                        "agy_gateway_url": format!("{origin}/v1/agy-gateway/{id}"),
                    },
                }),
            )
        } else if req.path.ends_with("/release") {
            (200, json!({ "revoked": true }))
        } else {
            (200, json!({ "accounts": [] }))
        }
    })
}

fn next_id() -> u64 {
    use std::sync::atomic::{AtomicU64, Ordering};
    static N: AtomicU64 = AtomicU64::new(0);
    N.fetch_add(1, Ordering::Relaxed)
}

impl ToolFixture {
    fn new() -> Self {
        let root = tempdir().unwrap();
        let home = root.path().join("home");
        fs::create_dir_all(&home).unwrap();
        let fake = root.path().join("fake-tool");
        write_exec(&fake, FAKE_TOOL);
        let cloud = lease_cloud();
        let fake_s = fake.display().to_string();
        let env = env_map(&[
            ("PATH", std::env::var("PATH").unwrap_or_default()),
            ("HOME", home.display().to_string()),
            (
                "PDD_STATE_DIR",
                root.path().join("state").display().to_string(),
            ),
            ("PDD_CODEX_BIN", fake_s.clone()),
            ("PDD_CODEX_WARM_LEASE_GRACE_SECONDS", "0".to_string()),
            ("PDD_CLAUDE_BIN", fake_s.clone()),
            ("PDD_AGY_BIN", fake_s),
            ("PDD_NO_UPDATE_CHECK", "1".to_string()),
            ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
            ("PDD_TOKEN", "synthetic-fixture-auth".to_string()),
            (
                "FAKE_PID_FILE",
                root.path().join("fake.pid").display().to_string(),
            ),
        ]);
        Self {
            cwd: root.path().to_path_buf(),
            _root: root,
            cloud,
            env,
        }
    }

    fn run(&self, args: &[&str], tail_count: usize) -> Out {
        let mut env = self.env.clone();
        env.insert("FAKE_ARG_COUNT".into(), tail_count.to_string());
        run(args, &self.cwd, &env)
    }

    fn leases(&self) -> Vec<Value> {
        self.cloud
            .requests()
            .into_iter()
            .filter(|r| r.path == "/v1/accounts/lease")
            .map(|r| r.body)
            .collect()
    }

    fn releases(&self) -> usize {
        self.cloud
            .requests()
            .iter()
            .filter(|r| r.path.ends_with("/release"))
            .count()
    }

    fn wait_for_releases(&self, want: usize) {
        let deadline = Instant::now() + Duration::from_secs(5);
        while self.releases() < want && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(20));
        }
    }
}

fn printed_args(stdout: &str) -> Vec<String> {
    stdout
        .lines()
        .filter_map(|l| l.strip_prefix('[').and_then(|l| l.strip_suffix(']')))
        .map(String::from)
        .collect()
}

#[test]
fn cloud_tool_subcommands_pass_every_token_and_pin_leases() {
    let fx = ToolFixture::new();
    for tool in ["codex", "claude", "agy"] {
        for flag in ["--help", "--version"] {
            let r = fx.run(&[tool, flag], 0);
            assert_eq!(r.code, 37, "{tool} {flag}: {}", r.stderr);
            assert_eq!(printed_args(&r.stdout), [flag]);
        }
        let before = fx.leases().len();
        let help = fx.run(&[tool, "--pdd-help", "exec"], 0);
        assert_eq!(help.code, 0, "{}", help.stderr);
        assert!(help.stdout.contains("--account"));
        let invalid = fx.run(&[tool, "--account="], 0);
        assert_eq!(invalid.code, 2, "{tool} --account=");
        assert_eq!(fx.leases().len(), before, "help and bad flags never lease");

        let cases: [(&[&str], &[&str], Option<&str>); 3] = [
            (
                &["--account", "team"],
                &["--", "literal prompt", "--pdd-help", ""],
                Some("team"),
            ),
            (
                &["--account=team"],
                &["exec", "a b", "--", "--pdd-help"],
                Some("team"),
            ),
            (
                &[],
                &["exec", "--account=literal", "--pdd-help", "--", ""],
                None,
            ),
        ];
        for (prefix, tail, pin) in cases {
            let before = fx.leases().len();
            let mut argv = vec![tool];
            argv.extend_from_slice(prefix);
            argv.extend_from_slice(tail);
            let r = fx.run(&argv, tail.len());
            assert_eq!(r.code, 37, "{argv:?}: {}", r.stderr);
            assert_eq!(printed_args(&r.stdout), tail, "{argv:?}");
            let leases = fx.leases();
            assert_eq!(leases.len(), before + 1, "{argv:?}");
            let last = leases.last().unwrap();
            assert_eq!(last["provider"], tool);
            assert_eq!(last["preferred_label"], json!(pin));
            assert_eq!(last["auto_rotate"], json!(pin.is_none()));
        }
    }
    // agy releases from a cleanup process, so allow it a moment.
    fx.wait_for_releases(fx.leases().len());
    assert_eq!(fx.releases(), fx.leases().len());

    let update = fx.run(&["update", "--main", "--help"], 0);
    let upgrade = fx.run(&["upgrade", "--main", "--help"], 0);
    assert_eq!(update.code, 0, "{}", update.stderr);
    assert_eq!(
        (upgrade.code, &upgrade.stdout, &upgrade.stderr),
        (update.code, &update.stdout, &update.stderr)
    );
    let help = fx.run(&["--help"], 0);
    assert_eq!(help.code, 0);
    for tool in ["codex", "claude", "agy"] {
        assert!(help.stdout.contains(&format!("pdd {tool} [ARGS...]")));
    }
    assert!(!Regex::new(r"\bpdd upgrade\b")
        .unwrap()
        .is_match(&help.stdout));
}

#[test]
fn pdd_claude_subcommand_emits_effort_provenance_and_respects_preserve_json() {
    let root = tempdir().unwrap();
    let home = root.path().join("home");
    fs::create_dir_all(&home).unwrap();
    let fake_claude = root.path().join("fake-claude");
    write_exec(
        &fake_claude,
        r#"#!/bin/sh
test "$1" = --settings && test -f "$2" || exit 20
shift 2
test "$*" = '--effort max --output-format json -p hi' || exit 21
printf '{"result":"ok"}\n'
"#,
    );
    let cloud = lease_cloud();
    let env = env_map(&[
        ("PATH", std::env::var("PATH").unwrap_or_default()),
        ("HOME", home.display().to_string()),
        (
            "PDD_STATE_DIR",
            root.path().join("state").display().to_string(),
        ),
        ("PDD_CLAUDE_BIN", fake_claude.display().to_string()),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
        ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
        ("PDD_TOKEN", "synthetic-fixture-auth".to_string()),
    ]);

    let args = [
        "claude",
        "--effort",
        "max",
        "--output-format",
        "json",
        "-p",
        "hi",
    ];
    // Default --output-format json preserves stock stdout byte-for-byte without mutating JSON.
    let default_out = run(&args, root.path(), &env);
    assert_eq!(default_out.code, 0, "stderr: {}", default_out.stderr);
    assert!(
        default_out.stderr.is_empty(),
        "stderr: {}",
        default_out.stderr
    );
    assert_eq!(default_out.stdout, "{\"result\":\"ok\"}\n");

    // Explicit opt-in PDD_CLAUDE_INJECT_EFFORT_JSON=1 injects pdd_effort on -p --output-format json.
    let mut opt_in_env = env.clone();
    opt_in_env.insert("PDD_CLAUDE_INJECT_EFFORT_JSON".into(), "1".into());
    let out = run(&args, root.path(), &opt_in_env);
    assert_eq!(out.code, 0, "stderr: {}", out.stderr);
    assert!(out.stderr.is_empty(), "stderr: {}", out.stderr);
    let parsed: Value = serde_json::from_str(&out.stdout).unwrap();
    assert_eq!(parsed["result"], json!("ok"));
    assert_eq!(
        parsed["pdd_effort"],
        json!({ "requested_effort": "max", "source": "flag" })
    );

    let mut preserve_env = opt_in_env;
    preserve_env.insert("PDD_CLAUDE_PRESERVE_JSON".into(), "1".into());
    let preserved = run(&args, root.path(), &preserve_env);
    assert_eq!(preserved.code, 0, "stderr: {}", preserved.stderr);
    assert!(preserved.stderr.is_empty(), "stderr: {}", preserved.stderr);
    assert_eq!(preserved.stdout, "{\"result\":\"ok\"}\n");

    // Sequential unpinned -p runs share one warm lease inside the 120s idle-grace window
    // while unlinking per-session settings-<pid>-<uuid>.json immediately on exit (SEC-7).
    let leases = cloud
        .requests()
        .iter()
        .filter(|r| r.path == "/v1/accounts/lease")
        .count();
    let releases = cloud
        .requests()
        .iter()
        .filter(|r| r.path.ends_with("/release"))
        .count();
    assert_eq!(leases, 1);
    assert_eq!(releases, 0);
    let claude_runtime = root.path().join("state").join("claude-runtime");
    if let Ok(entries) = fs::read_dir(&claude_runtime) {
        for entry in entries.flatten() {
            let sessions_dir = entry.path().join("v2").join("sessions");
            if let Ok(files) = fs::read_dir(&sessions_dir) {
                let remaining: Vec<_> = files.flatten().collect();
                assert!(
                    remaining.is_empty(),
                    "SEC-7: settings files must be unlinked immediately on -p exit: {remaining:?}"
                );
            }
        }
    }
}

#[test]
fn tool_routes_keep_every_token_and_retired_accounts_subcommands_fail_closed() {
    let samples = [
        "--",
        "--help",
        "--version",
        "--account",
        "--account=team",
        "--pdd-help",
        "",
        "resume",
        "a b",
    ];
    for tool in ["codex", "claude", "agy"] {
        for first in samples {
            for second in samples {
                let argv = [tool, first, second].map(String::from);
                let plan = parse_argv(&argv, |_| None).unwrap();
                assert_eq!(plan.command_id, tool);
                assert_eq!(plan.operands, [first, second]);
            }
        }
    }
    for (argv, needle) in [
        (
            vec!["accounts", "codex", "--help"],
            "pdd accounts codex was removed",
        ),
        (
            vec!["accounts", "codex", "--", "--", "resume"],
            "pdd accounts codex was removed",
        ),
        (
            vec!["accounts", "sync", "--provider", "codex"],
            "pdd accounts sync was removed",
        ),
        (
            vec!["accounts", "auto", "on"],
            "pdd accounts auto on was removed",
        ),
        (
            vec!["accounts", "auto", "off"],
            "pdd accounts auto was removed",
        ),
    ] {
        let input: Vec<String> = argv.into_iter().map(String::from).collect();
        let err = parse_argv(&input, |_| None).unwrap_err();
        assert!(
            err.message.contains(needle),
            "argv={input:?} err={}",
            err.message
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn pdd_agy_releases_the_lease_after_the_wrapper_is_killed() {
    use std::os::unix::process::ExitStatusExt;
    let fx = ToolFixture::new();
    let mut child = Command::new(pdd())
        .args(["agy", "--fixture-wait"])
        .current_dir(&fx.cwd)
        .env_clear()
        .envs(&fx.env)
        .env("FAKE_ARG_COUNT", "0")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut first = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut first)
        .unwrap();
    assert_eq!(first.trim(), "[--fixture-wait]");
    child.kill().unwrap();
    assert_eq!(child.wait().unwrap().signal(), Some(9));
    assert_eq!(fx.leases().len(), 1);
    fx.wait_for_releases(1);
    assert_eq!(fx.releases(), 1, "lease released after the wrapper died");
    if let Ok(pid) = fs::read_to_string(fx.cwd.join("fake.pid")) {
        let _ = Command::new("kill")
            .arg(pid.trim())
            .stderr(Stdio::null())
            .status();
    }
}

#[test]
fn agy_is_an_enrollment_provider_choice() {
    for cmd in ["add", "import"] {
        let argv = ["accounts", cmd, "--provider", "agy"].map(String::from);
        let plan = parse_argv(&argv, |_| None).unwrap();
        assert_eq!(plan.command_id, format!("accounts.{cmd}"));
        let bad = ["accounts", cmd, "--provider", "gemini"].map(String::from);
        assert_eq!(parse_argv(&bad, |_| None).unwrap_err().exit_code, 2);
    }
}

// ---------------------------------------------------------------------------
// test/cli-surface-e2e.test.mjs (accounts codex part)
// ---------------------------------------------------------------------------

#[test]
fn accounts_removed_legacy_subcommands_fail_closed_with_hints() {
    let root = tempdir().unwrap();
    let home = root.path().join("home");
    fs::create_dir_all(&home).unwrap();
    for (args, needles) in [
        (
            &["accounts", "codex", "--version"][..],
            &["pdd accounts codex was removed", "pdd codex"][..],
        ),
        (
            &["accounts", "sync", "--provider", "codex"][..],
            &["pdd accounts sync was removed", "pdd accounts --verify"][..],
        ),
        (
            &["accounts", "auto", "on"][..],
            &["pdd accounts auto on was removed", "pdd-codex"][..],
        ),
        (
            &["accounts", "auto", "off"][..],
            &["pdd accounts auto was removed", "pdd uninstall"][..],
        ),
        (
            &["accounts", "auto", "status"][..],
            &["pdd accounts auto was removed", "pdd uninstall"][..],
        ),
    ] {
        let out = Command::new(pdd())
            .args(args)
            .current_dir(root.path())
            .env("HOME", &home)
            .env("PDD_NO_UPDATE_CHECK", "1")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in needles {
            assert!(
                stderr.contains(needle),
                "args={args:?} missing {needle:?} in stderr={stderr}"
            );
        }
    }
}

#[test]
fn automatic_lint_provider_skips_an_enrolled_agy() {
    let root = tempdir().unwrap();
    let (bin, repo, state) = (
        root.path().join("bin"),
        root.path().join("repo"),
        root.path().join("state"),
    );
    for dir in [&bin, &repo, &state] {
        fs::create_dir_all(dir).unwrap();
    }
    fs::write(
        state.join("accounts-state.json"),
        json!({ "version": 1, "enrolled": true, "providers": ["agy"], "active": {} }).to_string(),
    )
    .unwrap();
    let env = env_map(&[
        ("HOME", root.path().display().to_string()),
        ("PATH", bin.display().to_string()),
        ("PDD_STATE_DIR", state.display().to_string()),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
    ]);
    // `--ai-emit-pack` reports the chosen provider without calling any AI CLI.
    for (tools, want) in [(&["agy", "claude"][..], "claude"), (&["agy"][..], "auto")] {
        for name in ["agy", "claude"] {
            let _ = fs::remove_file(bin.join(name));
        }
        for name in tools {
            write_exec(&bin.join(name), "#!/bin/sh\nexit 0\n");
        }
        let out = run(&["lint", "--ai", "--ai-emit-pack"], &repo, &env);
        assert_eq!(out.code, 0, "{}", out.stderr);
        let pack: Value = serde_json::from_str(&out.stdout).unwrap();
        assert_eq!(pack["provider"], want, "tools on PATH: {tools:?}");
    }
}

#[test]
fn accounts_use_agy_emits_shell_quoted_command_and_help_surfaces_agy_selection() {
    // 1. `pdd accounts --help` and `pdd accounts use --help` surface `pdd agy --account LABEL [AGY_ARGS...]`.
    let help_root = tempdir().unwrap();
    let help_env = env_map(&[
        ("PATH", std::env::var("PATH").unwrap_or_default()),
        ("HOME", help_root.path().display().to_string()),
        (
            "PDD_STATE_DIR",
            help_root.path().join("state").display().to_string(),
        ),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
    ]);
    let accounts_help = run(&["accounts", "--help"], help_root.path(), &help_env);
    assert_eq!(accounts_help.code, 0, "{}", accounts_help.stderr);
    assert!(
        accounts_help
            .stdout
            .contains("pdd agy --account LABEL [AGY_ARGS...]"),
        "accounts --help missing agy selection:\n{}",
        accounts_help.stdout
    );
    assert!(
        accounts_help.stdout.contains("--conversation"),
        "accounts --help missing --conversation hint:\n{}",
        accounts_help.stdout
    );
    for line in accounts_help.stdout.lines() {
        assert!(
            line.chars().count() <= 80,
            "accounts --help line exceeds 80 cols: {line:?}"
        );
    }

    let use_help = run(&["accounts", "use", "--help"], help_root.path(), &help_env);
    assert_eq!(use_help.code, 0, "{}", use_help.stderr);
    let unwrapped_use_help = use_help
        .stdout
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(
        unwrapped_use_help.contains("pdd agy --account LABEL [AGY_ARGS...]"),
        "accounts use --help missing agy selection:\n{}",
        use_help.stdout
    );
    assert!(
        unwrapped_use_help.contains("--conversation"),
        "accounts use --help missing --conversation hint:\n{}",
        use_help.stdout
    );

    // 2. `pdd agy --pdd-help` uses `pdd agy` as primary form, notes `pdd-agy` alias, and documents `--account` ordering.
    let agy_help = run(&["agy", "--pdd-help"], help_root.path(), &help_env);
    assert_eq!(agy_help.code, 0, "{}", agy_help.stderr);
    assert!(
        agy_help.stdout.starts_with("pdd agy —"),
        "{}",
        agy_help.stdout
    );
    assert!(agy_help.stdout.contains("  pdd agy [AGY_ARGS...]"));
    assert!(agy_help
        .stdout
        .contains("  pdd agy --account <label> [AGY_ARGS...]"));
    assert!(agy_help.stdout.contains("  pdd agy --pdd-help"));
    assert!(agy_help.stdout.contains("--conversation"));
    assert!(agy_help.stdout.contains("pdd-agy"));

    // 3. `pdd accounts use <agy-label> [--provider agy]` persists `active.agy` in
    //    `accounts-state.json`, exits 0 with zero lease POSTs, shows `*` in `pdd accounts list`,
    //    and refuses paused seats.
    let fx = TableFixture::new(vec![
        seat("test-agy2", json!({ "provider": "agy" })),
        seat(r"legacy\seat's 1", json!({ "provider": "agy" })),
        seat(
            "paused-agy",
            json!({ "provider": "agy", "state": "paused" }),
        ),
    ]);
    let accounts_cloud = FakeCloud::start(|req, _| {
        if req.method == "GET"
            && (req.path == "/v1/accounts" || req.path == "/v1/accounts?refresh=true")
        {
            (
                200,
                json!({
                    "accounts": [
                        { "account_id": "agy-1", "label": "test-agy2", "provider": "agy", "state": "ready", "is_owner": true },
                        { "account_id": "agy-2", "label": r"legacy\seat's 1", "provider": "agy", "state": "ready", "is_owner": true },
                        { "account_id": "agy-3", "label": "paused-agy", "provider": "agy", "state": "paused", "is_owner": true }
                    ],
                    "pending_invites": []
                }),
            )
        } else {
            (500, json!({ "error": "unexpected_request" }))
        }
    });
    let mut use_env = fx.env.clone();
    use_env.insert("PDD_CLOUD_URL".into(), accounts_cloud.origin.clone());
    let state_file = PathBuf::from(&use_env["PDD_STATE_DIR"]).join("accounts-state.json");

    let out = run(
        &["accounts", "use", "test-agy2", "--provider", "agy"],
        &fx.cwd,
        &use_env,
    );
    assert_eq!(out.code, 0);
    assert!(out
        .stdout
        .contains("Default agy account set to \"test-agy2\""));
    assert!(out.stdout.contains("pdd agy --account test-agy2"));
    let saved_state: Value =
        serde_json::from_str(&fs::read_to_string(&state_file).unwrap()).unwrap();
    assert_eq!(saved_state["active"]["agy"]["account_id"], "agy-1");
    assert_eq!(saved_state["active"]["agy"]["label"], "test-agy2");
    assert_eq!(saved_state["active"]["agy"]["auto_rotate"], true);

    // Passing `--pin` explicitly sets `auto_rotate: false` and `pinned_while_cooling: true`.
    let pin_out = run(
        &["accounts", "use", "test-agy2", "--provider", "agy", "--pin"],
        &fx.cwd,
        &use_env,
    );
    assert_eq!(pin_out.code, 0);
    assert!(pin_out.stdout.contains("(pinned)"));
    let pinned_state: Value =
        serde_json::from_str(&fs::read_to_string(&state_file).unwrap()).unwrap();
    assert_eq!(pinned_state["active"]["agy"]["auto_rotate"], false);
    assert_eq!(pinned_state["active"]["agy"]["pinned_while_cooling"], true);

    // `pdd accounts list` marks the pinned default agy seat with `◆ pinned`.
    let listed = run(&["accounts", "list"], &fx.cwd, &use_env);
    assert_eq!(listed.code, 0);
    assert!(listed
        .stdout
        .lines()
        .any(|l| l.starts_with("  test-agy2") && l.contains("◆ pinned")));

    let legacy_out = run(&["accounts", "use", r"legacy\seat's 1"], &fx.cwd, &use_env);
    assert_eq!(legacy_out.code, 0);
    assert!(legacy_out
        .stdout
        .contains(r"pdd agy --account 'legacy'\\'seat'\''s 1'"));

    let paused_out = run(
        &["accounts", "use", "paused-agy", "--provider", "agy"],
        &fx.cwd,
        &use_env,
    );
    assert_eq!(paused_out.code, 1);
    assert!(paused_out.stderr.contains("paused"));

    let reqs = accounts_cloud.requests();
    assert!(reqs
        .iter()
        .all(|r| r.method == "GET" && r.path.starts_with("/v1/accounts")));

    // 4. Native subprocess argv test: `--account` before `--conversation=ID` pins the lease and
    //    passes `--conversation=ID` to child `agy`; putting `--conversation=ID` first forwards `--account`.
    let tool_fx = ToolFixture::new();
    let pinned_resume = tool_fx.run(
        &["agy", "--account", "test-agy2", "--conversation=conv-123"],
        1,
    );
    assert_eq!(pinned_resume.code, 37, "{}", pinned_resume.stderr);
    assert_eq!(
        printed_args(&pinned_resume.stdout),
        ["--conversation=conv-123"]
    );
    let leases = tool_fx.leases();
    assert_eq!(leases.len(), 1);
    assert_eq!(leases[0]["provider"], "agy");
    assert_eq!(leases[0]["preferred_label"], "test-agy2");
    assert_eq!(leases[0]["auto_rotate"], false);

    let misplaced = tool_fx.run(
        &["agy", "--conversation=conv-123", "--account", "test-agy2"],
        3,
    );
    assert_eq!(misplaced.code, 37, "{}", misplaced.stderr);
    assert_eq!(
        printed_args(&misplaced.stdout),
        ["--conversation=conv-123", "--account", "test-agy2"]
    );
    let leases = tool_fx.leases();
    assert_eq!(leases.len(), 2);
    assert_eq!(leases[1]["provider"], "agy");
    assert_eq!(leases[1]["preferred_label"], Value::Null);
    assert_eq!(leases[1]["auto_rotate"], true);
    tool_fx.wait_for_releases(2);
    assert_eq!(tool_fx.releases(), 2);
}

#[test]
fn accounts_cli_reports_label_collisions_on_stderr() {
    let home = tempdir().unwrap();
    for (args, reverse, owned_label, shared_provider) in [
        (
            &["accounts", "leave", "example-seat", "--provider", "codex"][..],
            false,
            "example-seat",
            "codex",
        ),
        (
            &["accounts", "remove", "example-seat", "--provider", "codex"][..],
            true,
            "example-seat",
            "codex",
        ),
        (
            &["accounts", "show", "EXAMPLE-SEAT"][..],
            false,
            "Example-Seat",
            "codex",
        ),
        (
            &["accounts", "leave", "example-seat"][..],
            false,
            "example-seat",
            "claude",
        ),
    ] {
        let mut accounts = [
            seat(
                owned_label,
                json!({"account_id": "acc_owned", "is_owner": true}),
            ),
            seat(
                "example-seat",
                json!({"account_id": "acc_shared", "provider": shared_provider, "is_owner": false, "owner_login": "owner-b"}),
            ),
        ];
        if reverse {
            accounts.reverse();
        }
        let cloud = FakeCloud::start(move |req, _| {
            if req.method == "GET" && req.path == "/v1/accounts" {
                (200, json!({"accounts": accounts}))
            } else {
                (200, json!({"account": accounts[0]}))
            }
        });
        let env = env_map(&[
            ("HOME", home.path().display().to_string()),
            ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
            ("PDD_TOKEN", "fixture-bearer".into()),
            ("PDD_NO_UPDATE_CHECK", "1".into()),
        ]);
        let out = run(args, home.path(), &env);
        assert_eq!(out.code, 2, "pdd {args:?}: {} {}", out.stdout, out.stderr);
        assert!(out.stdout.is_empty(), "{}", out.stdout);
        if shared_provider == "codex" {
            assert!(out.stderr.contains("you (acc_owned)"), "{}", out.stderr);
            assert!(
                out.stderr.contains("owner-b (acc_shared)"),
                "{}",
                out.stderr
            );
            assert!(
                out.stderr
                    .ends_with(". Re-run with the intended account_id.\n"),
                "{}",
                out.stderr
            );
        } else {
            assert_eq!(out.stderr, "Account label \"example-seat\" exists for multiple providers (codex, claude). Pass --provider codex or --provider claude.\n");
        }
        let requests = cloud.requests();
        let routes: Vec<_> = requests
            .iter()
            .map(|req| (req.method.as_str(), req.path.as_str()))
            .collect();
        assert_eq!(routes, [("GET", "/v1/accounts")]);
    }
}

#[test]
fn accounts_show_and_list_keep_owner_email_visible_when_sign_in_is_required() {
    let active = seat(
        "custom-active",
        json!({"account_id": "active-id", "is_owner": null, "shared": true, "provider_email": "alice@example.com"}),
    );
    let reauth = seat(
        "custom-sign-in",
        json!({"state": "reauth_required", "provider_email": "work@example.org", "weekly_used_percent": 3}),
    );
    let older = seat("older", json!({"shared": true, "provider_email": null}));
    let borrowed = seat(
        "borrowed",
        json!({"is_owner": false, "owner_login": "teammate", "provider_email": null}),
    );
    let cloud = FakeCloud::start(move |req, _| {
        if req.method != "GET" {
            return (405, json!({}));
        }
        match req.path.as_str() {
            "/v1/accounts" | "/v1/accounts?refresh=true" => (
                200,
                json!({"accounts": [active, reauth, older, borrowed, seat("custom-active", json!({"provider": "claude", "account_id": "claude-active"})), seat("vanished", json!({}))]}),
            ),
            "/v1/accounts/active-id" => (200, json!({"account": active})),
            "/v1/accounts/custom-sign-in" => (200, json!({"account": reauth})),
            "/v1/accounts/older" | "/v1/accounts/borrowed" => {
                let mut detail = if req.path.ends_with("/older") {
                    older.clone()
                } else {
                    borrowed.clone()
                };
                detail.as_object_mut().unwrap().remove("is_owner");
                (200, json!({"account": detail}))
            }
            _ => (
                404,
                json!({"detail": {"message": "Account not found", "code": "not_found"}}),
            ),
        }
    });
    let home = tempdir().unwrap();
    let env = env_map(&[
        ("HOME", home.path().display().to_string()),
        (
            "PDD_STATE_DIR",
            home.path().join("state").display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
        ("PDD_TOKEN", "fixture-bearer".to_string()),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
    ]);
    let invoke = |args: &[&str]| {
        let out = run(args, home.path(), &env);
        assert_eq!(out.code, 0);
        out.stdout
    };
    let compact = invoke(&["accounts"]);
    let lines: Vec<_> = compact.lines().collect();
    assert!(!lines[0].contains("EMAIL"));
    assert!(!row(&lines, "custom-sign-in").contains("97%"));
    assert!(!row(&lines, "borrowed").contains('@'));
    assert!(compact.lines().any(|line| {
        line.contains("Re-sign in your seat (custom-sign-in):")
            && line.contains("--label custom-sign-in --replace")
            && line.contains("(sign-in email: work@example.org)")
    }));
    let rejected_wide = run(&["accounts", "list", "--wide"], home.path(), &env);
    assert_eq!(rejected_wide.code, 2);
    let shown = invoke(&["accounts", "show", "custom-active", "--provider", "codex"]);
    assert!(shown.contains("Owner:         you"));
    assert!(shown.contains("Sign-in email: alice@example.com"));
    let shown = invoke(&["accounts", "show", "custom-sign-in"]);
    assert!(shown.contains("Status:        reauth_required"));
    assert!(shown.contains("Sign-in email: work@example.org"));
    let shown = invoke(&["accounts", "show", "older"]);
    assert!(shown.contains("Sign-in email: unavailable"));
    assert!(shown.contains("next successful sign-in"));
    let shown = invoke(&["accounts", "show", "borrowed"]);
    assert!(shown.contains("Sign-in email: owner only"));
    assert!(!shown.contains('@'));

    for sub in ["list", "status"] {
        let payload: Value = serde_json::from_str(&invoke(&["accounts", sub, "--json"])).unwrap();
        let accounts = payload["accounts"].as_array().unwrap();
        for (account, expected) in accounts.iter().take(4).zip([
            json!("alice@example.com"),
            json!("work@example.org"),
            Value::Null,
            Value::Null,
        ]) {
            assert_eq!(account.get("provider_email"), Some(&expected));
        }
    }
    let payload: Value =
        serde_json::from_str(&invoke(&["accounts", "show", "custom-sign-in", "--json"])).unwrap();
    assert_eq!(payload["account"]["provider_email"], "work@example.org");

    let ambiguous = run(&["accounts", "show", "custom-active"], home.path(), &env);
    assert_eq!(ambiguous.code, 2);
    assert!(ambiguous.stderr.contains("--provider codex"));
    let missing = run(&["accounts", "show", "vanished"], home.path(), &env);
    assert_eq!(missing.code, 1);
    assert!(missing.stderr.contains("Account not found"));
    assert!(cloud
        .requests()
        .iter()
        .any(|r| r.path == "/v1/accounts/vanished"));
}

#[test]
fn interpreter_toggle_and_list_use_the_unified_accounts_contract() {
    let enabled = Mutex::new(false);
    let cloud = FakeCloud::start(move |request, _| {
        let mut enabled = enabled.lock().unwrap();
        let account = || {
            seat(
                "work-codex",
                json!({
                    "account_id": "id/42", "runtime_shared": false, "interpreter_enabled": *enabled
                }),
            )
        };
        match (request.method.as_str(), request.path.as_str()) {
            ("GET", "/v1/accounts" | "/v1/accounts?refresh=true") => (
                200,
                json!({
                    "accounts": [
                        account(),
                        seat("work-codex", json!({"provider": "claude"})),
                        seat("other-codex", json!({})),
                        seat("borrowed", json!({"is_owner": false, "owner_login": "alice"})),
                        seat("missing", json!({})),
                        seat("unsupported", json!({}))
                    ]
                }),
            ),
            ("GET", "/v1/accounts/id%2F42") => (200, json!({"account": account()})),
            ("POST", "/v1/accounts/id%2F42/interpreter") => {
                *enabled = request.body["enabled"].as_bool().unwrap();
                (
                    200,
                    json!({"account": seat("work-codex", json!({
                        "account_id": "id/42", "runtime_shared": false, "interpreter_enabled": *enabled
                    }))}),
                )
            }
            ("POST", "/v1/accounts/borrowed/interpreter") => (
                403,
                json!({
                    "detail": {"code": "access_denied", "message": "server-only detail"}
                }),
            ),
            ("POST", "/v1/accounts/missing/interpreter") => (404, json!({"code": "not_found"})),
            ("POST", "/v1/accounts/unsupported/interpreter") => (400, json!({})),
            _ => (500, json!({"code": "unexpected_request"})),
        }
    });
    let root = tempdir().unwrap();
    let env = env_map(&[
        ("HOME", root.path().display().to_string()),
        (
            "PDD_STATE_DIR",
            root.path().join("state").display().to_string(),
        ),
        ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
        ("GH_TOKEN", "fixture-accounts-token".to_string()),
        ("PDD_NO_UPDATE_CHECK", "1".to_string()),
    ]);
    let run = |args: &[&str]| run(args, root.path(), &env);
    for args in [
        &["accounts", "interpreter"][..],
        &["accounts", "interpreter", "on"],
        &["accounts", "interpreter", "status", "work-codex"],
        &["accounts", "interpreter", "on", " "],
        &[
            "accounts",
            "interpreter",
            "on",
            "work-codex",
            "--provider",
            "claude",
        ],
        &[
            "accounts",
            "interpreter",
            "on",
            "work-codex",
            "--provider",
            "agy",
        ],
        &[
            "accounts",
            "interpreter",
            "on",
            "work-codex",
            "--provider",
            "unknown",
        ],
    ] {
        let output = run(args);
        assert_eq!(output.code, 2, "{args:?}: {}", output.stderr);
    }
    assert!(cloud.requests().is_empty());

    let on = run(&[
        "accounts",
        "interpreter",
        "on",
        "work-codex",
        "--provider",
        "codex",
    ]);
    assert_eq!(on.code, 0, "{}", on.stderr);
    assert!(
        on.stdout.contains(
            "Prompt Interpreter for \"work-codex\" is ON — PDD can use this subscription for Interpreter runs. Turn off anytime: pdd accounts interpreter off work-codex"
        ),
        "{}",
        on.stdout
    );
    assert!(!on.stdout.contains("pdd test --account"));
    let shown_on = run(&["accounts", "show", "work-codex", "--provider", "codex"]);
    assert_eq!(shown_on.code, 0, "{}", shown_on.stderr);
    assert!(
        shown_on.stdout.contains("Interpreter:   on"),
        "{}",
        shown_on.stdout
    );
    let shown_on_json = run(&[
        "accounts",
        "show",
        "work-codex",
        "--provider",
        "codex",
        "--json",
    ]);
    assert_eq!(shown_on_json.code, 0, "{}", shown_on_json.stderr);
    let shown_payload: Value = serde_json::from_str(&shown_on_json.stdout).unwrap();
    assert_eq!(shown_payload["account"]["interpreter_enabled"], true);
    let listing = run(&["accounts"]);
    assert_eq!(listing.code, 0, "{}", listing.stderr);
    let list_header = listing
        .stdout
        .lines()
        .find(|l| l.starts_with("CODEX"))
        .unwrap();
    assert!(
        list_header.contains("RC EXPIRES  CREDITS  INTERPRETER"),
        "{list_header}"
    );
    assert!(
        listing
            .stdout
            .lines()
            .any(|l| l.contains("work-codex") && before_checked(l).ends_with("  on")),
        "{}",
        listing.stdout
    );
    assert!(
        listing
            .stdout
            .lines()
            .any(|l| l.contains("other-codex") && before_checked(l).ends_with("  off")),
        "{}",
        listing.stdout
    );
    // Non-Codex (CLAUDE) row does not get an INTERPRETER value.
    let claude_section = listing
        .stdout
        .split("\nCLAUDE\n")
        .nth(1)
        .expect("CLAUDE section");
    let claude_row = claude_section.lines().next().expect("CLAUDE row");
    assert!(
        before_checked(claude_row).ends_with("ready"),
        "{claude_row}"
    );
    assert!(!listing.stdout.contains("Prompt Interpreter on:"));
    assert!(!listing.stdout.contains("Prompt Interpreter:"));
    assert!(!listing.stdout.contains("Private Prompt Interpreter"));
    let listed = run(&["accounts", "list", "--json"]);
    assert_eq!(listed.code, 0, "{}", listed.stderr);
    let listed: Value = serde_json::from_str(&listed.stdout).unwrap();
    assert_eq!(listed["accounts"][0]["interpreter_enabled"], true);
    assert_eq!(listed["accounts"][0]["runtime_shared"], false);
    assert_eq!(listed["accounts"][2]["interpreter_enabled"], false);

    let off = run(&["accounts", "interpreter", "off", "work-codex", "--json"]);
    assert_eq!(off.code, 0, "{}", off.stderr);
    let reply: Value = serde_json::from_str(&off.stdout).unwrap();
    assert_eq!(reply["account"]["interpreter_enabled"], false);
    assert_eq!(reply["account"]["runtime_shared"], false);
    let shown_off = run(&["accounts", "show", "work-codex", "--provider", "codex"]);
    assert_eq!(shown_off.code, 0, "{}", shown_off.stderr);
    assert!(
        shown_off.stdout.contains("Interpreter:   off"),
        "{}",
        shown_off.stdout
    );
    let listed = run(&["accounts", "list", "--json"]);
    let listed: Value = serde_json::from_str(&listed.stdout).unwrap();
    assert_eq!(listed["accounts"][0]["interpreter_enabled"], false);
    let listed = run(&["accounts", "list"]);
    assert!(
        listed
            .stdout
            .lines()
            .any(|l| l.contains("work-codex") && before_checked(l).ends_with("  off")),
        "{}",
        listed.stdout
    );
    assert!(!listed.stdout.contains("Prompt Interpreter on:"));
    assert!(!listed.stdout.contains("Prompt Interpreter:"));
    assert!(!listed.stdout.contains("Private Prompt Interpreter"));

    for (label, message) in [
        (
            "borrowed",
            "Only the account owner or an authorized org admin",
        ),
        ("missing", "Check the label"),
        ("unsupported", "requires a Codex account"),
    ] {
        let output = run(&["accounts", "interpreter", "on", label]);
        assert_eq!(output.code, 1, "{}", output.stderr);
        assert!(output.stderr.contains(message), "{}", output.stderr);
        assert!(!output.stderr.contains("server-only detail"));
    }

    let requests = cloud.requests();
    let expected = [
        ("GET", "/v1/accounts", Value::Null),
        (
            "POST",
            "/v1/accounts/id%2F42/interpreter",
            json!({"enabled": true}),
        ),
        ("GET", "/v1/accounts", Value::Null),
        ("GET", "/v1/accounts/id%2F42", Value::Null),
        ("GET", "/v1/accounts", Value::Null),
        ("GET", "/v1/accounts/id%2F42", Value::Null),
        ("GET", "/v1/accounts?refresh=true", Value::Null),
        ("GET", "/v1/accounts?refresh=true", Value::Null),
        ("GET", "/v1/accounts", Value::Null),
        (
            "POST",
            "/v1/accounts/id%2F42/interpreter",
            json!({"enabled": false}),
        ),
        ("GET", "/v1/accounts", Value::Null),
        ("GET", "/v1/accounts/id%2F42", Value::Null),
        ("GET", "/v1/accounts?refresh=true", Value::Null),
        ("GET", "/v1/accounts?refresh=true", Value::Null),
        ("GET", "/v1/accounts", Value::Null),
        (
            "POST",
            "/v1/accounts/borrowed/interpreter",
            json!({"enabled": true}),
        ),
        ("GET", "/v1/accounts", Value::Null),
        (
            "POST",
            "/v1/accounts/missing/interpreter",
            json!({"enabled": true}),
        ),
        ("GET", "/v1/accounts", Value::Null),
        (
            "POST",
            "/v1/accounts/unsupported/interpreter",
            json!({"enabled": true}),
        ),
    ];
    assert_eq!(requests.len(), expected.len());
    for (req, (method, path, body)) in requests.iter().zip(expected) {
        assert_eq!(
            (req.method.as_str(), req.path.as_str(), &req.body),
            (method, path, &body)
        );
    }

    // The removed --account split on test / lint / direct prompt execution fails cleanly with exit 2.
    for removed in [
        &["test", "--account", "work-codex"][..],
        &["lint", "--remote", "--account", "work-codex"],
        &["--account", "work-codex", "."],
    ] {
        let out = run(removed);
        assert_eq!(out.code, 2, "{removed:?}: {}", out.stderr);
    }
}

#[test]
fn accounts_next_pause_and_unpause_agy_parity_via_cli_binary() {
    let fx = TableFixture::new(vec![
        seat("agy-one", json!({ "provider": "agy" })),
        seat("agy-two", json!({ "provider": "agy" })),
    ]);
    let paused = std::sync::Arc::new(std::sync::Mutex::new(false));
    let paused_for_server = std::sync::Arc::clone(&paused);
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts") => {
                let state = if *paused_for_server.lock().unwrap() {
                    "paused"
                } else {
                    "ready"
                };
                (
                    200,
                    json!({
                        "accounts": [
                            { "account_id": "acc_agy_1", "label": "agy-one", "provider": "agy", "state": "ready", "is_owner": true },
                            { "account_id": "acc_agy_2", "label": "agy-two", "provider": "agy", "state": state, "is_owner": true },
                        ],
                        "pending_invites": []
                    }),
                )
            }
            ("POST", "/v1/accounts/lease") => {
                let skip: Vec<&str> = req
                    .body
                    .get("skip_account_ids")
                    .and_then(Value::as_array)
                    .map(|arr| arr.iter().filter_map(Value::as_str).collect())
                    .unwrap_or_default();
                let picked = if skip.contains(&"acc_agy_1") {
                    json!({ "account_id": "acc_agy_2", "label": "agy-two", "provider": "agy", "state": "ready", "is_owner": true })
                } else {
                    json!({ "account_id": "acc_agy_1", "label": "agy-one", "provider": "agy", "state": "ready", "is_owner": true })
                };
                (
                    200,
                    json!({
                        "state": "leased",
                        "account": picked,
                        "lease": {
                            "lease_id": "lse_agy_next",
                            "delivery_mode": "gateway_grant",
                            "expires_at": "2030-01-01T23:59:59.000Z",
                            "auto_rotate": true
                        }
                    }),
                )
            }
            ("POST", "/v1/accounts/acc_agy_2/pause") => {
                *paused_for_server.lock().unwrap() = true;
                (200, json!({}))
            }
            ("POST", "/v1/accounts/acc_agy_2/unpause") => {
                *paused_for_server.lock().unwrap() = false;
                (200, json!({}))
            }
            _ => (404, json!({ "detail": "not_found" })),
        },
    );

    let state_dir = std::path::PathBuf::from(fx.env.get("PDD_STATE_DIR").expect("PDD_STATE_DIR"));
    let state_path = state_dir.join("accounts-state.json");
    fs::write(
        &state_path,
        serde_json::to_string_pretty(&json!({
            "enrolled": true,
            "providers": ["agy"],
            "active": {
                "agy": {
                    "account_id": "acc_agy_1",
                    "label": "agy-one",
                    "provider": "agy",
                    "materialized_local": false
                }
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let shared_dir = state_dir.join("agy-runtime");
    fs::create_dir_all(&shared_dir).unwrap();
    let shared_file = shared_dir.join("shared.json");
    fs::write(&shared_file, r#"{"account_id":"acc_agy_1"}"#).unwrap();

    let mut env = fx.env.clone();
    env.insert("PDD_ACCOUNTS_URL".into(), cloud.origin.clone());
    env.insert("PDD_TOKEN".into(), "fixture-cloud-bearer".into());

    // Focused help advertises codex|claude|agy across next, pause, and unpause.
    for sub in ["next", "pause", "unpause"] {
        let help = run(&["accounts", sub, "--help"], &fx.cwd, &env);
        assert_eq!(help.code, 0, "accounts {sub} --help: {}", help.stderr);
        assert!(
            help.stdout.contains("codex|claude|agy"),
            "accounts {sub} --help missing agy: {}",
            help.stdout
        );
    }

    // `pdd accounts next --provider agy` rotates from agy-one to agy-two.
    let next_out = run(&["accounts", "next", "--provider", "agy"], &fx.cwd, &env);
    assert_eq!(next_out.code, 0, "next stderr={}", next_out.stderr);
    assert!(
        next_out
            .stdout
            .contains("Switched agy account to \"agy-two\""),
        "stdout={}",
        next_out.stdout
    );
    assert!(!shared_file.exists());
    let state_after_next: Value =
        serde_json::from_str(&fs::read_to_string(&state_path).unwrap()).unwrap();
    assert_eq!(state_after_next["active"]["agy"]["account_id"], "acc_agy_2");
    assert_eq!(
        state_after_next["active"]["agy"]["materialized_local"],
        false
    );

    // `pdd accounts pause agy-two --provider agy` pauses and clears active.agy.
    fs::write(&shared_file, r#"{"account_id":"acc_agy_2"}"#).unwrap();
    let pause_out = run(
        &["accounts", "pause", "agy-two", "--provider", "agy"],
        &fx.cwd,
        &env,
    );
    assert_eq!(pause_out.code, 0, "pause stderr={}", pause_out.stderr);
    assert!(pause_out.stdout.contains("Paused account \"agy-two\"."));
    assert!(!shared_file.exists());
    let state_after_pause: Value =
        serde_json::from_str(&fs::read_to_string(&state_path).unwrap()).unwrap();
    assert!(state_after_pause["active"].get("agy").is_none());

    // `pdd accounts unpause agy-two --provider agy` unpauses and clears shared cache.
    fs::write(&shared_file, r#"{"account_id":"acc_agy_1"}"#).unwrap();
    let unpause_out = run(
        &["accounts", "unpause", "agy-two", "--provider", "agy"],
        &fx.cwd,
        &env,
    );
    assert_eq!(unpause_out.code, 0, "unpause stderr={}", unpause_out.stderr);
    assert!(unpause_out.stdout.contains("Unpaused account \"agy-two\"."));
    assert!(!shared_file.exists());

    // Unknown provider fails at CLI parsing with exit 2 and zero HTTP requests.
    let before_bad = cloud.requests().len();
    let bad = run(&["accounts", "next", "--provider", "gemini"], &fx.cwd, &env);
    assert_eq!(bad.code, 2, "bad provider should exit 2");
    assert_eq!(cloud.requests().len(), before_bad);
}

#[test]
fn accounts_unified_overview_fresh_bare_label_local_time_and_four_section_help() {
    let cloud = FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
            200,
            json!({
                "accounts": [
                    {
                        "account_id": "acc_cx_1",
                        "label": "cx-one",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true,
                        "five_hour_used_percent": 20,
                        "weekly_used_percent": 30,
                        "weekly_reset_at": "2099-01-11T00:00:00Z",
                        "quota_checked_at": "2026-12-14T11:57:00Z",
                        "reset_credits_available": 2
                    },
                    {
                        "account_id": "acc_cl_1",
                        "label": "cl-one",
                        "provider": "claude",
                        "state": "ready",
                        "is_owner": true,
                        "weekly_used_percent": 25,
                        "weekly_reset_at": "2099-07-11T00:00:00Z",
                        "quota_checked_at": "2026-12-14T11:57:00Z"
                    },
                    {
                        "account_id": "acc_status_named",
                        "label": "status",
                        "provider": "agy",
                        "state": "ready",
                        "is_owner": true,
                        "quota_checked_at": "2026-12-14T11:57:00Z"
                    }
                ],
                "pending_invites": [
                    {
                        "invite_id": "inv_team_9",
                        "label": "team-seat",
                        "provider": "codex",
                        "owner_login": "alex"
                    }
                ]
            }),
        ),
        ("GET", "/v1/accounts/acc_cx_1") => (
            200,
            json!({
                "account": {
                    "account_id": "acc_cx_1",
                    "label": "cx-one",
                    "provider": "codex",
                    "state": "ready",
                    "is_owner": true,
                    "provider_email": "owner@example.com",
                    "interpreter_enabled": true,
                    "five_hour_used_percent": 20,
                    "weekly_used_percent": 30,
                    "weekly_reset_at": "2099-01-11T00:00:00Z",
                    "quota_checked_at": "2026-12-14T11:57:00Z"
                }
            }),
        ),
        ("GET", "/v1/accounts/acc_status_named") => (
            200,
            json!({
                "account": {
                    "account_id": "acc_status_named",
                    "label": "status",
                    "provider": "agy",
                    "state": "ready",
                    "is_owner": true,
                    "provider_email": "agy@example.com"
                }
            }),
        ),
        ("POST", "/v1/accounts/verify") => (
            200,
            json!({
                "accounts": [
                    {
                        "account_id": "acc_cx_1",
                        "label": "cx-one",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true,
                        "verify_status": "verified",
                        "verify_error_code": null,
                        "stale": false,
                        "quota_checked_at": "2026-12-28T09:00:00Z",
                        "signin_verified_at": "2026-12-28T09:00:00Z",
                        "five_hour_used_percent": 15,
                        "weekly_used_percent": 25,
                        "weekly_reset_at": "2099-01-11T00:00:00Z"
                    },
                    {
                        "account_id": "acc_cl_1",
                        "label": "cl-one",
                        "provider": "claude",
                        "state": "ready",
                        "is_owner": true,
                        "verify_status": "verified",
                        "verify_error_code": null,
                        "stale": false,
                        "quota_checked_at": "2026-12-28T09:00:00Z",
                        "signin_verified_at": "2026-12-28T09:00:00Z"
                    }
                ]
            }),
        ),
        ("GET", "/v1/accounts/acc_cx_1/log") => (
            200,
            json!({
                "entries": [
                    {
                        "created_at": "2099-01-11T00:00:00Z",
                        "event": "leased",
                        "actor_login": "maya"
                    }
                ]
            }),
        ),
        _ => (404, json!({ "detail": "not_found" })),
    });
    let fx = TableFixture::with_cloud(cloud);
    let mut env = fx.env.clone();
    env.insert("TZ".into(), "America/Los_Angeles".into());

    let overview = run(&["accounts"], &fx.cwd, &env);
    assert_eq!(overview.code, 0, "stderr={}", overview.stderr);
    assert!(overview.stdout.contains("Cached ("), "{}", overview.stdout);
    assert!(
        overview.stdout.contains("Pool Summary"),
        "{}",
        overview.stdout
    );
    assert!(
        overview.stdout.contains("2 saved resets"),
        "{}",
        overview.stdout
    );
    assert!(
        overview.stdout.contains("⚠ Attention"),
        "{}",
        overview.stdout
    );
    assert!(
        overview.stdout.contains("inv_team_9"),
        "{}",
        overview.stdout
    );
    // Production CLI boundary DST proof on Unix (TZ=America/Los_Angeles):
    // 2099-01-11T00:00:00Z -> Sat 01/10 16:00 (PST, UTC-8) and 2099-07-11T00:00:00Z -> Fri 07/10 17:00 (PDT, UTC-7).
    #[cfg(unix)]
    assert!(
        overview.stdout.contains("01/10 16:00") && overview.stdout.contains("07/10 17:00"),
        "production overview must resolve distinct winter PST and summer PDT offsets:\n{}",
        overview.stdout
    );

    let claude_filtered = run(&["accounts", "--provider", "claude"], &fx.cwd, &env);
    assert_eq!(claude_filtered.code, 0);
    assert!(claude_filtered.stdout.contains("cl-one"));
    assert!(!claude_filtered.stdout.contains("cx-one"));

    let active_filtered = run(&["accounts", "--active"], &fx.cwd, &env);
    assert_eq!(active_filtered.code, 0);
    assert!(
        active_filtered
            .stdout
            .contains("No active Cloud seats right now."),
        "{}",
        active_filtered.stdout
    );

    let fresh = run(
        &["accounts", "--fresh", "--provider", "codex"],
        &fx.cwd,
        &env,
    );
    assert_eq!(fresh.code, 0, "stderr={}", fresh.stderr);
    assert!(fresh.stdout.contains("Live quota and sign-in check"));
    assert!(fresh.stdout.contains("codex cx-one: verified"));
    assert!(!fresh.stdout.contains("cl-one"));

    let legacy_verify = run(&["accounts", "list", "--verify"], &fx.cwd, &env);
    assert_eq!(legacy_verify.code, 0);
    assert!(legacy_verify
        .stdout
        .contains("Live quota and sign-in check"));

    // Mixed-provider JSON filtering omits unrelated accounts, invites, active seats, and sessions.
    let claude_json = run(
        &["accounts", "--provider", "claude", "--json"],
        &fx.cwd,
        &env,
    );
    assert_eq!(claude_json.code, 0, "stderr={}", claude_json.stderr);
    let cj: Value = serde_json::from_str(&claude_json.stdout).unwrap();
    assert_eq!(cj["accounts"].as_array().unwrap().len(), 1);
    assert_eq!(cj["accounts"][0]["label"], "cl-one");
    assert!(cj["pending_invites"].as_array().unwrap().is_empty());

    // Positive JSON invite check: matching Codex invite survives `--provider codex --json`.
    let codex_json = run(
        &["accounts", "--provider", "codex", "--json"],
        &fx.cwd,
        &env,
    );
    assert_eq!(codex_json.code, 0, "stderr={}", codex_json.stderr);
    let cxj: Value = serde_json::from_str(&codex_json.stdout).unwrap();
    let cx_invites = cxj["pending_invites"].as_array().unwrap();
    assert_eq!(cx_invites.len(), 1, "{cxj}");
    assert_eq!(cx_invites[0]["invite_id"], "inv_team_9");
    assert!(cj["active"].get("codex").is_none());

    let bare = run(&["accounts", "cx-one", "--fresh"], &fx.cwd, &env);
    assert_eq!(bare.code, 0, "stderr={}", bare.stderr);
    assert!(
        bare.stdout.contains("Label:         cx-one"),
        "{}",
        bare.stdout
    );
    assert!(
        bare.stdout.contains("Live check:    verified"),
        "{}",
        bare.stdout
    );
    #[cfg(unix)]
    assert!(bare.stdout.contains("4:00 PM PST"), "{}", bare.stdout);
    assert!(
        !bare.stdout.contains("2099-01-11T00:00:00Z"),
        "{}",
        bare.stdout
    );

    // Single-seat --fresh fails explicitly when the target seat is absent from /v1/accounts/verify.
    let missing_verify = run(&["accounts", "info", "status", "--fresh"], &fx.cwd, &env);
    assert_eq!(missing_verify.code, 1, "stdout={}", missing_verify.stdout);
    assert!(missing_verify
        .stderr
        .contains("Could not verify Cloud accounts."));

    // Reserved subcommand `status` still runs status, while `info status` inspects seat "status".
    let reserved_status = run(&["accounts", "status", "--json"], &fx.cwd, &env);
    assert_eq!(reserved_status.code, 0, "stderr={}", reserved_status.stderr);
    let st_json: Value = serde_json::from_str(&reserved_status.stdout).unwrap();
    assert!(st_json.get("enrolled").is_some());

    // Retired commands still fail closed with exit 2 and never fall through to bare-label lookup.
    for retired in ["codex", "sync", "auto"] {
        let r = run(&["accounts", retired], &fx.cwd, &env);
        assert_eq!(
            r.code, 2,
            "retired {retired}: stdout={} stderr={}",
            r.stdout, r.stderr
        );
        assert!(r.stderr.contains("was removed"), "{retired}: {}", r.stderr);
    }
    // Option-first reserved and retired subcommands must fail closed (exit 2) with ZERO Cloud
    // requests instead of falling through to bare-label lookup or live verification.
    let zero_calls_before = fx.cloud.requests().len();
    let opt_first_status = run(&["accounts", "--fresh", "status"], &fx.cwd, &env);
    assert_eq!(
        opt_first_status.code, 2,
        "stdout={} stderr={}",
        opt_first_status.stdout, opt_first_status.stderr
    );
    assert!(
        opt_first_status.stderr.contains("is a subcommand")
            || opt_first_status.stdout.contains("is a subcommand"),
        "stdout={} stderr={}",
        opt_first_status.stdout,
        opt_first_status.stderr
    );
    for retired in ["codex", "sync", "auto"] {
        let r = run(&["accounts", "--provider", "codex", retired], &fx.cwd, &env);
        assert_eq!(
            r.code, 2,
            "option-first retired {retired}: stdout={} stderr={}",
            r.stdout, r.stderr
        );
        assert!(
            r.stderr.contains("was removed") || r.stdout.contains("was removed"),
            "option-first retired {retired}: stdout={} stderr={}",
            r.stdout,
            r.stderr
        );
    }
    assert_eq!(
        fx.cloud.requests().len(),
        zero_calls_before,
        "option-first reserved/retired refusals must make ZERO Cloud HTTP requests"
    );

    let info_reserved = run(&["accounts", "info", "status"], &fx.cwd, &env);
    assert_eq!(info_reserved.code, 0, "stderr={}", info_reserved.stderr);
    assert!(info_reserved.stdout.contains("Label:         status"));

    let bad_combo = run(&["accounts", "cx-one", "--active"], &fx.cwd, &env);
    assert_eq!(bad_combo.code, 2, "stderr={}", bad_combo.stderr);

    // Fresh single-seat --json preserves UTC ISO-8601 timestamps without timezone conversion.
    let fresh_json = run(&["accounts", "cx-one", "--fresh", "--json"], &fx.cwd, &env);
    assert_eq!(fresh_json.code, 0, "stderr={}", fresh_json.stderr);
    let fj: Value = serde_json::from_str(&fresh_json.stdout).unwrap();
    assert_eq!(
        fj["account"]["quota_checked_at"],
        "2026-12-28T09:00:00.000Z"
    );
    assert_eq!(
        fj["account"]["signin_verified_at"],
        "2026-12-28T09:00:00.000Z"
    );
    assert_eq!(fj["account"]["weekly_reset_at"], "2099-01-11T00:00:00Z");

    // Orphaned live local session (in real Codex runtime root, not present in Cloud accounts)
    // is visible in unfiltered `--json` yet excluded from `--active --json`.
    let codex_rt_root = PathBuf::from(&env["PDD_STATE_DIR"]).join("codex-rt-test");
    env.insert(
        "PDD_CODEX_RUNTIME_ROOT".into(),
        codex_rt_root.to_string_lossy().into_owned(),
    );
    let write_codex_pin_session =
        |dir_name: &str, lease_id: &str, account_id: &str, label: &str| {
            let dir = codex_rt_root.join(dir_name);
            let pids_dir = dir.join("pids");
            fs::create_dir_all(&pids_dir).unwrap();
            fs::write(
                dir.join("lease.json"),
                json!({
                    "lease_id": lease_id,
                    "account_id": account_id,
                    "label": label,
                    "expires_at": "2099-01-01T00:00:00Z"
                })
                .to_string(),
            )
            .unwrap();
            let pid = std::process::id();
            fs::write(
                pids_dir.join(pid.to_string()),
                json!({ "pid": pid, "lease_id": lease_id }).to_string(),
            )
            .unwrap();
        };
    write_codex_pin_session(
        "pdd-codex-pin-ghost",
        "lease-ghost",
        "acc_deleted_ghost",
        "ghost-cx",
    );
    let unfiltered_with_orphan = run(&["accounts", "--json"], &fx.cwd, &env);
    assert_eq!(unfiltered_with_orphan.code, 0);
    let uoj: Value = serde_json::from_str(&unfiltered_with_orphan.stdout).unwrap();
    assert_eq!(
        uoj["live_sessions"].as_array().unwrap().len(),
        1,
        "orphan runtime session must be detected by collect_live_local_sessions: {uoj}"
    );
    let active_json = run(&["accounts", "--active", "--json"], &fx.cwd, &env);
    assert_eq!(active_json.code, 0, "stderr={}", active_json.stderr);
    let aj: Value = serde_json::from_str(&active_json.stdout).unwrap();
    assert!(aj["accounts"].as_array().unwrap().is_empty(), "{aj}");
    assert!(aj["live_sessions"].as_array().unwrap().is_empty(), "{aj}");
    assert!(aj["pending_invites"].as_array().unwrap().is_empty(), "{aj}");

    // Single-seat --fresh when verification returns a malformed target record fails with exit 1.
    let bad_verify_cloud =
        FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_bad",
                        "label": "bad-seat",
                        "provider": "codex",
                        "state": "reauth_required",
                        "reauth_reason": "stale_reason",
                        "reauth_at": "2026-12-01T00:00:00Z",
                        "is_owner": true
                    }],
                    "pending_invites": []
                }),
            ),
            ("POST", "/v1/accounts/verify") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_bad",
                        "label": "bad-seat",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": null,
                        "verify_status": "verified",
                        "verify_error_code": null,
                        "stale": false,
                        "quota_checked_at": null,
                        "signin_verified_at": null
                    }]
                }),
            ),
            _ => (404, json!({})),
        });
    let bad_fx = TableFixture::with_cloud(bad_verify_cloud);
    let malformed_res = run(
        &["accounts", "bad-seat", "--fresh"],
        &bad_fx.cwd,
        &bad_fx.env,
    );
    assert_eq!(malformed_res.code, 1, "stdout={}", malformed_res.stdout);
    assert!(malformed_res.stdout.is_empty());
    assert!(malformed_res
        .stderr
        .contains("Could not verify Cloud accounts."));

    // Single-seat --fresh recovery clears stale reauth_reason/reauth_at from cached details (#4382).
    let recover_cloud = FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
            200,
            json!({
                "accounts": [{
                    "account_id": "acc_rec",
                    "label": "rec-seat",
                    "provider": "codex",
                    "state": "reauth_required",
                    "reauth_reason": "refresh_token_reused",
                    "reauth_at": "2026-12-01T00:00:00Z",
                    "is_owner": true
                }],
                "pending_invites": []
            }),
        ),
        ("GET", "/v1/accounts/acc_rec") => (
            200,
            json!({
                "account": {
                    "account_id": "acc_rec",
                    "label": "rec-seat",
                    "provider": "codex",
                    "state": "reauth_required",
                    "reauth_reason": "refresh_token_reused",
                    "reauth_at": "2026-12-01T00:00:00Z",
                    "last_refresh_error": "invalid_grant",
                    "is_owner": true,
                    "provider_email": "rec@example.com"
                }
            }),
        ),
        ("POST", "/v1/accounts/verify") => (
            200,
            json!({
                "accounts": [{
                    "account_id": "acc_rec",
                    "label": "rec-seat",
                    "provider": "codex",
                    "state": "ready",
                    "is_owner": true,
                    "verify_status": "verified",
                    "verify_error_code": null,
                    "stale": false,
                    "quota_checked_at": "2026-12-28T09:30:00Z",
                    "signin_verified_at": "2026-12-28T09:30:00Z"
                }]
            }),
        ),
        _ => (404, json!({})),
    });
    let rec_fx = TableFixture::with_cloud(recover_cloud);
    let rec_json = run(
        &["accounts", "rec-seat", "--fresh", "--json"],
        &rec_fx.cwd,
        &rec_fx.env,
    );
    assert_eq!(rec_json.code, 0, "stderr={}", rec_json.stderr);
    let rj: Value = serde_json::from_str(&rec_json.stdout).unwrap();
    assert_eq!(rj["account"]["state"], "ready");
    assert_eq!(rj["account"]["reauth_reason"], Value::Null);
    assert_eq!(rj["account"]["reauth_at"], Value::Null);
    assert!(rj["account"].get("last_refresh_error").is_none());

    // Single-seat --fresh rejects a verify reply that matches account_id under a different provider.
    let mismatch_cloud =
        FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_clash",
                        "label": "codex-seat",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true
                    }],
                    "pending_invites": []
                }),
            ),
            ("POST", "/v1/accounts/verify") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_clash",
                        "label": "claude-seat",
                        "provider": "claude",
                        "state": "ready",
                        "is_owner": true,
                        "verify_status": "verified",
                        "verify_error_code": null,
                        "stale": false,
                        "quota_checked_at": "2026-12-28T09:30:00Z",
                        "signin_verified_at": "2026-12-28T09:30:00Z"
                    }]
                }),
            ),
            _ => (404, json!({})),
        });
    let mismatch_fx = TableFixture::with_cloud(mismatch_cloud);
    let mismatch_res = run(
        &["accounts", "codex-seat", "--fresh"],
        &mismatch_fx.cwd,
        &mismatch_fx.env,
    );
    assert_eq!(mismatch_res.code, 1, "stdout={}", mismatch_res.stdout);
    assert!(mismatch_res.stdout.is_empty());
    assert!(mismatch_res
        .stderr
        .contains("Could not verify Cloud accounts."));
    // Failed verification short-circuits before GET /v1/accounts/<id>.
    for (name, fx_ref) in [
        ("malformed_verify", &bad_fx),
        ("mismatch_verify", &mismatch_fx),
    ] {
        assert!(
            !fx_ref
                .cloud
                .requests()
                .iter()
                .any(|req| req.path.starts_with("/v1/accounts/acc_")),
            "{name} must issue zero detail GETs after failed verify POST"
        );
    }

    // Single-seat --fresh fails closed if GET /v1/accounts/<id> returns a mismatched provider.
    let detail_mismatch_cloud =
        FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_dm",
                        "label": "dm-seat",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true
                    }],
                    "pending_invites": []
                }),
            ),
            ("POST", "/v1/accounts/verify") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_dm",
                        "label": "dm-seat",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true,
                        "verify_status": "verified",
                        "verify_error_code": null,
                        "stale": false,
                        "quota_checked_at": "2026-12-28T09:30:00Z",
                        "signin_verified_at": "2026-12-28T09:30:00Z"
                    }]
                }),
            ),
            ("GET", "/v1/accounts/acc_dm") => (
                200,
                json!({
                    "account": {
                        "account_id": "acc_dm",
                        "label": "wrong-claude-seat",
                        "provider": "claude",
                        "state": "ready",
                        "is_owner": true
                    }
                }),
            ),
            _ => (404, json!({})),
        });
    let dm_fx = TableFixture::with_cloud(detail_mismatch_cloud);
    let dm_res = run(&["accounts", "dm-seat", "--fresh"], &dm_fx.cwd, &dm_fx.env);
    assert_eq!(dm_res.code, 1, "stdout={}", dm_res.stdout);
    assert!(dm_res.stdout.is_empty());
    assert!(dm_res.stderr.contains("Invalid Cloud account details."));
    // Cached single-seat inspection (without --fresh) also fails closed on detail provider mismatch.
    let dm_cached = run(&["accounts", "dm-seat"], &dm_fx.cwd, &dm_fx.env);
    assert_eq!(dm_cached.code, 1, "stdout={}", dm_cached.stdout);
    assert!(dm_cached.stdout.is_empty());
    assert!(dm_cached.stderr.contains("Invalid Cloud account details."));

    // Single-seat --fresh rejects a malformed whitespace-padded resolved provider without trimming.
    let padded_prov_cloud =
        FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": "acc_pad",
                        "label": "pad-seat",
                        "provider": " codex ",
                        "state": "ready",
                        "is_owner": true
                    }],
                    "pending_invites": []
                }),
            ),
            _ => (404, json!({})),
        });
    let pad_fx = TableFixture::with_cloud(padded_prov_cloud);
    let pad_res = run(
        &["accounts", "pad-seat", "--fresh"],
        &pad_fx.cwd,
        &pad_fx.env,
    );
    assert_eq!(pad_res.code, 1, "stdout={}", pad_res.stdout);
    assert!(pad_res.stdout.is_empty());
    assert!(pad_res.stderr.contains("Cloud account has no provider."));
    // Cached inspection (without --fresh) also rejects whitespace-padded resolved provider.
    let pad_cached = run(&["accounts", "pad-seat"], &pad_fx.cwd, &pad_fx.env);
    assert_eq!(pad_cached.code, 1, "stdout={}", pad_cached.stdout);
    assert!(pad_cached.stdout.is_empty());
    assert!(pad_cached.stderr.contains("Cloud account has no provider."));

    // Explicitly supplied blank label exits 2 across bare, info, and show forms (with zero Cloud calls).
    let reqs_before_blank = fx.cloud.requests().len();
    for blank_args in [
        &["accounts", "   ", "--fresh", "--json"][..],
        &["accounts", "info", "   "][..],
        &["accounts", "info", "   ", "--fresh"][..],
        &["accounts", "show", "   "][..],
        &["accounts", "show", "   ", "--fresh"][..],
    ] {
        let r = run(blank_args, &fx.cwd, &env);
        assert_eq!(r.code, 2, "args={blank_args:?} stdout={}", r.stdout);
        assert!(r.stdout.is_empty());
    }
    assert_eq!(
        fx.cloud.requests().len(),
        reqs_before_blank,
        "blank labels must exit 2 before sending any Cloud request"
    );

    // Positive live-session check: matching active session survives `--active`, `--active --json`, and `--fresh --active`
    // while the orphaned ghost session stays excluded.
    write_codex_pin_session("pdd-codex-pin-live", "lease-live-cx1", "acc_cx_1", "cx-one");
    let active_pos_json = run(&["accounts", "--active", "--json"], &fx.cwd, &env);
    assert_eq!(active_pos_json.code, 0, "stderr={}", active_pos_json.stderr);
    let apj: Value = serde_json::from_str(&active_pos_json.stdout).unwrap();
    assert_eq!(apj["accounts"].as_array().unwrap().len(), 1, "{apj}");
    assert_eq!(apj["accounts"][0]["label"], "cx-one");
    assert_eq!(apj["live_sessions"].as_array().unwrap().len(), 1, "{apj}");
    assert_eq!(apj["live_sessions"][0]["account_id"], "acc_cx_1");
    assert!(apj["pending_invites"].as_array().unwrap().is_empty());

    let fresh_active = run(&["accounts", "--fresh", "--active"], &fx.cwd, &env);
    assert_eq!(fresh_active.code, 0, "stderr={}", fresh_active.stderr);
    assert!(
        fresh_active.stdout.contains("codex cx-one:") && !fresh_active.stdout.contains("cl-one"),
        "{}",
        fresh_active.stdout
    );

    // Whitespace-padded account_id fails closed before any verify POST or detail GET (cached & --fresh).
    let padded_id_cloud =
        FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts?refresh=true") | ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [{
                        "account_id": " acc_pad_id ",
                        "label": "pad-id-seat",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true
                    }],
                    "pending_invites": []
                }),
            ),
            _ => (500, json!({ "detail": "should_not_be_called" })),
        });
    let pad_id_fx = TableFixture::with_cloud(padded_id_cloud);
    for args in [
        &["accounts", "pad-id-seat"][..],
        &["accounts", "pad-id-seat", "--fresh"][..],
    ] {
        let r = run(args, &pad_id_fx.cwd, &pad_id_fx.env);
        assert_eq!(r.code, 1, "args={args:?} stdout={}", r.stdout);
        assert!(r.stdout.is_empty());
        assert!(
            r.stderr.contains("Cloud account has no ID."),
            "{}",
            r.stderr
        );
    }
    for (label, fx_ref) in [("padded_id", &pad_id_fx), ("padded_prov", &pad_fx)] {
        assert!(
            fx_ref.cloud.requests().iter().all(|req| {
                req.method == "GET"
                    && (req.path == "/v1/accounts?refresh=true" || req.path == "/v1/accounts")
            }),
            "{label} must issue only account list GETs (zero verify POST or detail GETs): {:?}",
            fx_ref
                .cloud
                .requests()
                .iter()
                .map(|r| (&r.method, &r.path))
                .collect::<Vec<_>>()
        );
    }

    // Cached single-seat 401 (without --fresh) uses the inspection heading and trusted local hint only.
    for fail_phase in ["resolve", "detail"] {
        let phase = fail_phase.to_string();
        let cached401_cloud = FakeCloud::start(move |req, _| {
            let untrusted_401 = (401, json!({ "detail": "untrusted-cached-401-body" }));
            match (phase.as_str(), req.method.as_str(), req.path.as_str()) {
                ("resolve", "GET", "/v1/accounts?refresh=true" | "/v1/accounts") => untrusted_401,
                (_, "GET", "/v1/accounts?refresh=true" | "/v1/accounts") => (
                    200,
                    json!({
                        "accounts": [{
                            "account_id": "acc_c401",
                            "label": "cached-401",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true
                        }],
                        "pending_invites": []
                    }),
                ),
                ("detail", "GET", "/v1/accounts/acc_c401") => untrusted_401,
                _ => (404, json!({})),
            }
        });
        let fc = TableFixture::with_cloud(cached401_cloud);
        let rc = run(&["accounts", "cached-401"], &fc.cwd, &fc.env);
        assert_eq!(rc.code, 1, "cached phase={fail_phase} stdout={}", rc.stdout);
        assert!(rc.stdout.is_empty());
        assert!(
            rc.stderr.contains("Could not inspect Cloud account.")
                && rc
                    .stderr
                    .contains("Token from GH_TOKEN was rejected (401).")
                && !rc.stderr.contains("untrusted-cached-401-body"),
            "cached phase={fail_phase} stderr={}",
            rc.stderr
        );
    }

    // Single-seat --fresh applies trusted 401 handling across ALL 3 requests (resolve, verify, detail GET)
    // and never leaks untrusted server 401 body text.
    for fail_phase in ["resolve", "verify", "detail"] {
        let phase = fail_phase.to_string();
        let auth401_cloud = FakeCloud::start(move |req, _| {
            let untrusted_401 = (
                401,
                json!({ "detail": "untrusted-401-body\nforged-hint-line" }),
            );
            match (phase.as_str(), req.method.as_str(), req.path.as_str()) {
                ("resolve", "GET", "/v1/accounts?refresh=true" | "/v1/accounts") => untrusted_401,
                (_, "GET", "/v1/accounts?refresh=true" | "/v1/accounts") => (
                    200,
                    json!({
                        "accounts": [{
                            "account_id": "acc_401",
                            "label": "seat-401",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true
                        }],
                        "pending_invites": []
                    }),
                ),
                ("verify", "POST", "/v1/accounts/verify") => untrusted_401,
                (_, "POST", "/v1/accounts/verify") => (
                    200,
                    json!({
                        "accounts": [{
                            "account_id": "acc_401",
                            "label": "seat-401",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true,
                            "verify_status": "verified",
                            "verify_error_code": null,
                            "stale": false,
                            "quota_checked_at": "2026-12-28T09:30:00Z",
                            "signin_verified_at": "2026-12-28T09:30:00Z"
                        }]
                    }),
                ),
                ("detail", "GET", "/v1/accounts/acc_401") => untrusted_401,
                _ => (404, json!({})),
            }
        });
        let f401 = TableFixture::with_cloud(auth401_cloud);
        let r401 = run(&["accounts", "seat-401", "--fresh"], &f401.cwd, &f401.env);
        assert_eq!(r401.code, 1, "phase={fail_phase} stdout={}", r401.stdout);
        assert!(r401.stdout.is_empty(), "phase={fail_phase}");
        assert!(
            r401.stderr.contains("Could not verify Cloud accounts.")
                && r401
                    .stderr
                    .contains("Token from GH_TOKEN was rejected (401)."),
            "phase={fail_phase} stderr={}",
            r401.stderr
        );
        assert!(
            !r401.stderr.contains("untrusted-401-body")
                && !r401.stderr.contains("forged-hint-line"),
            "phase={fail_phase} leaked untrusted 401 text: {}",
            r401.stderr
        );
    }

    let log_human = run(&["accounts", "log", "cx-one"], &fx.cwd, &env);
    assert_eq!(log_human.code, 0, "stderr={}", log_human.stderr);
    #[cfg(unix)]
    assert!(
        log_human.stdout.contains("4:00 PM PST"),
        "{}",
        log_human.stdout
    );
    // Platform-independent check: UTC ISO-8601 is never leaked and rendered line carries a 12-hour clock.
    assert!(
        !log_human.stdout.contains("2099-01-11T00:00:00Z")
            && (log_human.stdout.contains(" AM ") || log_human.stdout.contains(" PM ")),
        "{}",
        log_human.stdout
    );

    let log_json = run(&["accounts", "log", "cx-one", "--json"], &fx.cwd, &env);
    assert_eq!(log_json.code, 0);
    let parsed_log: Value = serde_json::from_str(&log_json.stdout).unwrap();
    assert_eq!(
        parsed_log["entries"][0]["created_at"],
        "2099-01-11T00:00:00Z"
    );

    let help = run(&["accounts", "--help"], &fx.cwd, &env);
    assert_eq!(help.code, 0);
    for section in [
        "See Your Seats:",
        "Add & Launch:",
        "Control Seats:",
        "Share With Your Team:",
        "pdd accounts --fresh",
        "pdd accounts <LABEL> [--fresh]",
        "pdd accounts leave LABEL",
    ] {
        assert!(
            help.stdout.contains(section),
            "missing {section}:
{}",
            help.stdout
        );
    }
    for line in help.stdout.lines() {
        assert!(
            line.chars().count() <= 79,
            "help line exceeds 79 columns ({}): {line}",
            line.chars().count()
        );
    }
}

#[path = "parity/accounts/accounts_policy_why.rs"]
mod accounts_policy_why;
