//! Phase 1 Codex reset-credit visibility, billing health, 24h/3h/45m expiry alerts,
//! and advisory-only next-reset recommender parity tests matching
//! `test/accounts-reset-status-phase1.test.mjs` (#3784 / #3847).

use pdd_accounts::cli::reset_advisory::{
    compute_recommended_next_reset, evaluate_reset_expiry_alerts, extract_account_billing_status,
    extract_account_reset_credits, summarize_accounts_reset_status, RESET_EXPIRY_CRITICAL_45M_MS,
    RESET_EXPIRY_URGENT_3H_MS, RESET_EXPIRY_WARNING_24H_MS,
};
use pdd_accounts::cli::status_sync::{run_status_command_with_options, StatusCommandOptions};
use pdd_accounts::cloud::state::{write_cloud_accounts_state, StateUpdate};
use pdd_accounts::core::types::{iso_from_epoch_ms, parse_iso_to_epoch_ms};
use regex::Regex;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

fn base_ms() -> i64 {
    parse_iso_to_epoch_ms("2026-12-02T20:00:00Z").expect("base iso")
}

fn iso_after(delta_ms: i64) -> String {
    iso_from_epoch_ms(base_ms() + delta_ms)
}

#[derive(Default)]
struct MockCloudState {
    accounts: Vec<Value>,
    requests: Vec<(String, String)>,
}

struct MockCloudServer {
    url: String,
    state: Arc<Mutex<MockCloudState>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCloudServer {
    fn start(accounts: Vec<Value>) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
        let port = listener.local_addr().expect("local addr").port();
        listener.set_nonblocking(true).expect("nonblocking");
        let url = format!("http://127.0.0.1:{port}");
        let state = Arc::new(Mutex::new(MockCloudState {
            accounts,
            requests: Vec::new(),
        }));
        let state_bg = Arc::clone(&state);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);

        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut stream, _)) => handle_http(&mut stream, &state_bg),
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            url,
            state,
            stop,
            handle: Some(handle),
        }
    }

    fn requests(&self) -> Vec<(String, String)> {
        self.state.lock().expect("lock").requests.clone()
    }
}

impl Drop for MockCloudServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn handle_http(stream: &mut TcpStream, state: &Arc<Mutex<MockCloudState>>) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(2)));
    let mut raw = Vec::new();
    let mut buf = [0u8; 4096];
    loop {
        match stream.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                raw.extend_from_slice(&buf[..n]);
                if raw.windows(4).any(|w| w == b"\r\n\r\n") {
                    break;
                }
            }
            Err(_) => break,
        }
    }
    let head = String::from_utf8_lossy(&raw);
    let mut parts = head.lines().next().unwrap_or("").split_whitespace();
    let method = parts.next().unwrap_or("GET").to_string();
    let full_path = parts.next().unwrap_or("/").to_string();
    let base_path = full_path.split('?').next().unwrap_or("/").to_string();

    let (status, body) = {
        let mut st = state.lock().expect("lock");
        st.requests.push((method.clone(), base_path.clone()));
        if method == "GET" && base_path == "/v1/accounts" {
            (
                200,
                json!({
                    "accounts": st.accounts,
                    "pending_invites": [],
                }),
            )
        } else {
            (
                404,
                json!({ "detail": format!("Unexpected route {method} {base_path}") }),
            )
        }
    };
    let body_bytes = serde_json::to_vec(&body).expect("json");
    let resp = format!(
        "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body_bytes.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.write_all(&body_bytes);
    let _ = stream.flush();
}

#[test]
fn extract_account_reset_credits_normalizes_all_shapes_and_filters_unavailable() {
    let now = base_ms();

    // Omitted reset-credit fields stay unknown (never fabricate 0)
    let omitted = extract_account_reset_credits(
        &json!({ "account_id": "a0", "provider": "codex", "state": "ready" }),
        now,
    );
    assert!(!omitted.known());
    assert_eq!(omitted.available_count(), None);
    assert_eq!(omitted.earliest_expires_at(), None);
    assert!(omitted.credits().is_empty());

    // Nested object with mixed available, redeemed, unsupported, expired, and unsorted expiries
    let nested = extract_account_reset_credits(
        &json!({
            "account_id": "a1",
            "reset_credits": {
                "available_count": 5,
                "credits": [
                    { "id": "c_later", "status": "available", "expires_at": iso_after(48 * 3_600_000), "title": "Weekly reset" },
                    { "id": "c_used", "status": "redeemed", "expires_at": iso_after(10 * 60_000) },
                    { "id": "c_unsupported", "status": "available", "is_supported_by_plan": false, "expires_at": iso_after(15 * 60_000) },
                    { "id": "c_expired", "status": "available", "expires_at": iso_after(-5 * 60_000) },
                    { "id": "c_soonest", "status": "available", "expires_at": iso_after(90 * 60_000), "reset_type": "usage_limit" },
                ],
            },
        }),
        now,
    );
    assert!(nested.known());
    assert_eq!(nested.available_count(), Some(2));
    assert_eq!(
        nested.earliest_expires_at(),
        Some(iso_after(90 * 60_000).as_str())
    );
    assert_eq!(nested.earliest_expires_in_ms(), Some(90 * 60_000));
    assert_eq!(nested.earliest_expires_in(), Some("1h 30m"));
    let ids: Vec<&str> = nested
        .credits()
        .iter()
        .filter_map(|c| c.get("id").and_then(Value::as_str))
        .collect();
    assert_eq!(ids, vec!["c_soonest", "c_later"]);

    // Flat fields with Unix epoch seconds
    let flat_epoch_sec = (now + 2 * 3_600_000) / 1000;
    let flat = extract_account_reset_credits(
        &json!({
            "account_id": "a2",
            "reset_credits_available": 3,
            "next_reset_credit_expires_at": flat_epoch_sec,
        }),
        now,
    );
    assert!(flat.known());
    assert_eq!(flat.available_count(), Some(3));
    assert_eq!(flat.earliest_expires_in_ms(), Some(2 * 3_600_000));
    assert_eq!(flat.earliest_expires_in(), Some("2h"));

    // Explicit 0 available credits stays known with 0 count
    let zero = extract_account_reset_credits(
        &json!({ "reset_credits": { "available_count": 0, "credits": [] } }),
        now,
    );
    assert!(zero.known());
    assert_eq!(zero.available_count(), Some(0));
    assert_eq!(zero.earliest_expires_at(), None);
}

#[test]
fn extract_account_billing_status_classifies_healthy_and_problem_states() {
    let omitted = extract_account_billing_status(&json!({ "account_id": "a0" }));
    assert!(!omitted.known());
    assert_eq!(omitted.plan(), None);
    assert_eq!(omitted.status(), None);
    assert!(!omitted.has_issue());
    assert_eq!(omitted.detail(), None);

    let healthy =
        extract_account_billing_status(&json!({ "plan": "Plus", "billing_status": "active" }));
    assert!(healthy.known());
    assert_eq!(healthy.plan(), Some("plus"));
    assert_eq!(healthy.status(), Some("active"));
    assert!(!healthy.has_issue());

    let failed = extract_account_billing_status(&json!({
        "plan": "pro",
        "billing": { "payment_status": "card_declined", "detail": "Card expired" },
    }));
    assert!(failed.known());
    assert_eq!(failed.plan(), Some("pro"));
    assert_eq!(failed.status(), Some("payment_failed"));
    assert!(failed.has_issue());
    assert_eq!(failed.detail(), Some("Card expired"));

    let past_due = extract_account_billing_status(&json!({ "billing_status": "past_due" }));
    assert_eq!(past_due.status(), Some("past_due"));
    assert!(past_due.has_issue());

    let unpaid = extract_account_billing_status(&json!({ "unpaid": true, "plan_type": "team" }));
    assert_eq!(unpaid.status(), Some("unpaid"));
    assert_eq!(unpaid.plan(), Some("team"));
    assert!(unpaid.has_issue());
}

#[test]
fn evaluate_reset_expiry_alerts_enforces_exact_thresholds_and_sorting() {
    let now = base_ms();
    let accounts = vec![
        json!({
            "account_id": "acc_safe",
            "label": "cx-safe",
            "provider": "codex",
            "state": "ready",
            "reset_credits_available": 2,
            "next_reset_credit_expires_at": iso_after(RESET_EXPIRY_WARNING_24H_MS + 60_000),
        }),
        json!({
            "account_id": "acc_24h",
            "label": "cx-24h",
            "provider": "codex",
            "state": "ready",
            "five_hour_used_percent": 40,
            "weekly_used_percent": 50,
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": iso_after(RESET_EXPIRY_WARNING_24H_MS),
        }),
        json!({
            "account_id": "acc_3h",
            "label": "cx-3h",
            "provider": "codex",
            "state": "cooling",
            "five_hour_used_percent": 100,
            "weekly_used_percent": 100,
            "reset_credits_available": 2,
            "next_reset_credit_expires_at": iso_after(RESET_EXPIRY_URGENT_3H_MS),
        }),
        json!({
            "account_id": "acc_45m",
            "label": "cx-45m",
            "provider": "codex",
            "state": "ready",
            "five_hour_used_percent": 80,
            "weekly_used_percent": 85,
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": iso_after(RESET_EXPIRY_CRITICAL_45M_MS),
        }),
        json!({
            "account_id": "acc_expired",
            "label": "cx-expired",
            "provider": "codex",
            "state": "cooling",
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": iso_after(-10_000),
        }),
        json!({
            "account_id": "acc_unpaid",
            "label": "cx-unpaid",
            "provider": "codex",
            "state": "cooling",
            "billing_status": "payment_failed",
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": iso_after(20 * 60_000),
        }),
    ];

    let alerts = evaluate_reset_expiry_alerts(&accounts, now);
    let summary: Vec<(&str, &str, &str)> = alerts
        .iter()
        .map(|a| {
            (
                a["label"].as_str().unwrap_or(""),
                a["tier"].as_str().unwrap_or(""),
                a["severity"].as_str().unwrap_or(""),
            )
        })
        .collect();
    assert_eq!(
        summary,
        vec![
            ("cx-unpaid", "45m", "critical"),
            ("cx-45m", "45m", "critical"),
            ("cx-3h", "3h", "urgent"),
            ("cx-24h", "24h", "warning"),
        ]
    );
    assert!(alerts[0]["advisory"]
        .as_str()
        .unwrap_or("")
        .contains("resolve billing issue (payment_failed) before resetting"));
    assert_eq!(alerts[0]["billing_issue"], true);
    assert!(alerts[1]["advisory"]
        .as_str()
        .unwrap_or("")
        .contains("pdd accounts reset cx-45m"));
    assert!(alerts[2]["advisory"]
        .as_str()
        .unwrap_or("")
        .contains("ready to reset now: pdd accounts reset cx-3h"));
}

#[test]
fn compute_recommended_next_reset_optimizes_quota_urgency_and_natural_reset() {
    let now = base_ms();

    let rec1 = compute_recommended_next_reset(
        &[
            json!({
                "account_id": "a_unpaid",
                "label": "cx-unpaid",
                "provider": "codex",
                "state": "cooling",
                "weekly_used_percent": 100,
                "billing_status": "payment_failed",
                "reset_credits_available": 2,
                "next_reset_credit_expires_at": iso_after(15 * 60_000),
            }),
            json!({
                "account_id": "a_paused",
                "label": "cx-paused",
                "provider": "codex",
                "state": "paused",
                "weekly_used_percent": 100,
                "reset_credits_available": 2,
                "next_reset_credit_expires_at": iso_after(15 * 60_000),
            }),
            json!({
                "account_id": "a_agy",
                "label": "agy-1",
                "provider": "agy",
                "state": "cooling",
                "weekly_used_percent": 100,
                "reset_credits_available": 2,
                "next_reset_credit_expires_at": iso_after(15 * 60_000),
            }),
            json!({
                "account_id": "a_ready",
                "label": "cx-full",
                "provider": "codex",
                "state": "ready",
                "five_hour_used_percent": 10,
                "weekly_used_percent": 20,
                "reset_credits_available": 2,
                "next_reset_credit_expires_at": iso_after(5 * 24 * 3_600_000),
            }),
            json!({
                "account_id": "a_cool",
                "label": "cx-cool",
                "provider": "codex",
                "state": "cooling",
                "five_hour_used_percent": 100,
                "weekly_used_percent": 100,
                "weekly_reset_at": iso_after(4 * 24 * 3_600_000),
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": iso_after(5 * 24 * 3_600_000),
            }),
        ],
        now,
    )
    .expect("rec1");
    assert_eq!(rec1["advisory_only"], true);
    assert_eq!(rec1["label"], "cx-cool");
    assert_eq!(rec1["action"], "reset_now");
    assert_eq!(rec1["command"], "pdd accounts reset cx-cool");

    let rec2 = compute_recommended_next_reset(
        &[
            json!({
                "account_id": "a_far",
                "label": "cx-far-cool",
                "provider": "codex",
                "state": "cooling",
                "weekly_used_percent": 100,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": iso_after(14 * 24 * 3_600_000),
            }),
            json!({
                "account_id": "a_urgent",
                "label": "cx-expiring",
                "provider": "codex",
                "state": "ready",
                "five_hour_used_percent": 85,
                "weekly_used_percent": 85,
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": iso_after(30 * 60_000),
            }),
        ],
        now,
    )
    .expect("rec2");
    assert_eq!(rec2["label"], "cx-expiring");
    assert_eq!(rec2["action"], "use_down_then_reset");
    assert_eq!(rec2["advisory_only"], true);

    let rec3 = compute_recommended_next_reset(
        &[
            json!({
                "account_id": "a_nat_soon",
                "label": "cx-nat-soon",
                "provider": "codex",
                "state": "cooling",
                "weekly_used_percent": 100,
                "weekly_reset_at": iso_after(45 * 60_000),
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": iso_after(10 * 24 * 3_600_000),
            }),
            json!({
                "account_id": "a_nat_far",
                "label": "cx-nat-far",
                "provider": "codex",
                "state": "cooling",
                "weekly_used_percent": 100,
                "weekly_reset_at": iso_after(4 * 24 * 3_600_000),
                "reset_credits_available": 1,
                "next_reset_credit_expires_at": iso_after(10 * 24 * 3_600_000),
            }),
        ],
        now,
    )
    .expect("rec3");
    assert_eq!(rec3["label"], "cx-nat-far");

    let rec4 = compute_recommended_next_reset(
        &[json!({
            "account_id": "a_fresh",
            "label": "cx-fresh",
            "provider": "codex",
            "state": "ready",
            "five_hour_used_percent": 5,
            "weekly_used_percent": 10,
            "reset_credits_available": 2,
            "next_reset_credit_expires_at": iso_after(12 * 24 * 3_600_000),
        })],
        now,
    )
    .expect("rec4");
    assert_eq!(rec4["label"], "cx-fresh");
    assert_eq!(rec4["action"], "wait_until_exhausted");
    assert_eq!(rec4["advisory_only"], true);

    assert!(compute_recommended_next_reset(
        &[json!({
            "account_id": "a_zero",
            "label": "cx-zero",
            "provider": "codex",
            "state": "cooling",
            "reset_credits_available": 0,
        })],
        now
    )
    .is_none());
}

#[test]
fn status_human_json_and_offline_show_phase1_fields_with_zero_reset_calls() {
    let tmp = tempdir().expect("tempdir");
    let home = tmp.path().join("home");
    let xdg_state = tmp.path().join("state");
    fs::create_dir_all(&home).expect("home");
    fs::create_dir_all(&xdg_state).expect("state");

    let now = base_ms();
    let accounts = vec![
        json!({
            "account_id": "acc_cx1",
            "label": "cx-cool",
            "provider": "codex",
            "plan": "plus",
            "is_owner": true,
            "owner_login": "serhan",
            "state": "cooling",
            "five_hour_used_percent": 100,
            "five_hour_reset_at": iso_after(3 * 3_600_000),
            "weekly_used_percent": 100,
            "weekly_reset_at": iso_after(4 * 24 * 3_600_000),
            "billing_status": "active",
            "reset_credits": {
                "available_count": 2,
                "credits": [
                    { "id": "rc_2h", "status": "available", "expires_at": iso_after(2 * 3_600_000 + 15 * 60_000), "title": "Usage limit reset" },
                    { "id": "rc_10d", "status": "available", "expires_at": iso_after(10 * 24 * 3_600_000), "title": "Usage limit reset" },
                ],
            },
        }),
        json!({
            "account_id": "acc_cx2",
            "label": "cx-crit",
            "provider": "codex",
            "plan": "pro",
            "is_owner": true,
            "owner_login": "serhan",
            "state": "ready",
            "five_hour_used_percent": 30,
            "weekly_used_percent": 45,
            "billing_status": "active",
            "reset_credits": {
                "available_count": 1,
                "credits": [
                    { "id": "rc_35m", "status": "available", "expires_at": iso_after(35 * 60_000) },
                ],
            },
        }),
        json!({
            "account_id": "acc_cx3",
            "label": "cx-day",
            "provider": "codex",
            "plan": "plus",
            "is_owner": true,
            "owner_login": "serhan",
            "state": "ready",
            "five_hour_used_percent": 10,
            "weekly_used_percent": 20,
            "billing_status": "active",
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": iso_after(18 * 3_600_000),
        }),
        json!({
            "account_id": "acc_cx4",
            "label": "cx-unpaid",
            "provider": "codex",
            "plan": "plus",
            "is_owner": true,
            "owner_login": "serhan",
            "state": "cooling",
            "weekly_used_percent": 100,
            "billing": { "payment_status": "payment_failed", "detail": "Card expired" },
            "reset_credits_available": 1,
            "next_reset_credit_expires_at": iso_after(6 * 3_600_000),
        }),
    ];

    let server = MockCloudServer::start(accounts);
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "XDG_STATE_HOME".to_string(),
        xdg_state.to_string_lossy().into_owned(),
    );
    env.insert(
        "XDG_CONFIG_HOME".to_string(),
        tmp.path().join("config").to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), server.url.clone());
    env.insert(
        "PDD_TOKEN".to_string(),
        "pdd_test_phase1_rust_3784".to_string(),
    );

    let mut active_map = Map::new();
    active_map.insert(
        "codex".to_string(),
        json!({
            "account_id": "acc_cx1",
            "label": "cx-cool",
            "provider": "codex",
            "state": "cooling",
            "expires_at": iso_after(5 * 24 * 3_600_000),
        }),
    );
    write_cloud_accounts_state(
        &StateUpdate {
            enrolled: true,
            providers: vec!["codex".to_string()],
            active: active_map,
            cooling: Map::new(),
            reauth: None,
            managed_claude_token_hashes: None,
        },
        &env,
        Some(now),
    )
    .expect("write state");

    // 1. Human-readable `pdd accounts status`
    let (human_code, human_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: false,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(701),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(human_code, 0);
    assert!(human_out.contains("Active Seats"), "{human_out}");
    assert!(
        Regex::new(r"Resets:\s+2 left \(earliest expires in 2h 15m, [A-Z][a-z]{2}, [A-Z][a-z]{2} \d{1,2} at \d{1,2}:\d{2} [AP]M [A-Za-z0-9:+-]+\)")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(
        Regex::new(r"Billing:\s+active \(plus\)")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(human_out.contains("Reset Credits"), "{human_out}");
    assert!(
        Regex::new(r"cx-cool\s+\[cooling\]\s+2 resets\s+expires in 2h 15m")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(
        Regex::new(
            r"cx-unpaid\s+\[cooling\]\s+1 reset\s+expires in 6h.*\[billing: payment_failed\]"
        )
        .unwrap()
        .is_match(&human_out),
        "{human_out}"
    );
    assert!(
        Regex::new(
            r"Recommended next reset:\s+cx-cool\b.*advisory only: pdd accounts reset cx-cool"
        )
        .unwrap()
        .is_match(&human_out),
        "{human_out}"
    );
    assert!(human_out.contains("Expiry Alerts"), "{human_out}");
    assert!(
        Regex::new(r"\[CRITICAL <=45m\]\s+cx-crit: 1 reset, expires in 35m")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(
        Regex::new(r"\[URGENT <=3h\]\s+cx-cool: 2 resets, expires in 2h 15m")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(
        Regex::new(r"\[WARNING <=24h\]\s+cx-unpaid: 1 reset, expires in 6h.*resolve billing issue")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(
        Regex::new(r"\[WARNING <=24h\]\s+cx-day: 1 reset, expires in 18h")
            .unwrap()
            .is_match(&human_out),
        "{human_out}"
    );
    assert!(human_out.contains("Action Required"), "{human_out}");
    assert!(
        human_out.contains(
            "Billing issue on \"cx-unpaid\" (codex): payment_failed (plus) — Card expired"
        ),
        "{human_out}"
    );

    // 2. Machine-readable `pdd accounts status --json`
    let (json_code, json_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: true,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(701),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(json_code, 0);
    let parsed: Value = serde_json::from_str(&json_out).expect("valid json");
    assert_eq!(parsed["reset_credits"]["total_available"], 5);
    assert_eq!(
        parsed["reset_credits"]["accounts"]
            .as_array()
            .unwrap()
            .len(),
        4
    );
    assert_eq!(parsed["recommended_next_reset"]["advisory_only"], true);
    assert_eq!(parsed["recommended_next_reset"]["label"], "cx-cool");
    assert_eq!(parsed["recommended_next_reset"]["action"], "reset_now");
    let tiers: Vec<&str> = parsed["expiry_alerts"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|a| a["tier"].as_str())
        .collect();
    assert_eq!(tiers, vec!["45m", "3h", "24h", "24h"]);
    assert_eq!(parsed["billing_issues"].as_array().unwrap().len(), 1);
    assert_eq!(parsed["billing_issues"][0]["label"], "cx-unpaid");
    assert_eq!(parsed["billing_issues"][0]["status"], "payment_failed");
    let cool_acc = parsed["accounts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["label"] == "cx-cool")
        .unwrap();
    assert_eq!(cool_acc["reset_credits_available"], 2);
    let unpaid_acc = parsed["accounts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["label"] == "cx-unpaid")
        .unwrap();
    assert_eq!(unpaid_acc["billing_status"], "payment_failed");

    // 3. STRICT ZERO-SPEND ASSERTION: ONLY read-only GET /v1/accounts was ever called!
    let reqs = server.requests();
    assert!(reqs.len() >= 2);
    for (method, path) in &reqs {
        assert_eq!(method, "GET");
        assert_eq!(path, "/v1/accounts");
    }

    // 4. Offline fallback still renders cached active-seat resets and expiry alert cleanly
    let mut offline_env = env.clone();
    offline_env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "http://127.0.0.1:1".to_string(),
    );
    let (offline_code, offline_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: false,
        cwd: tmp.path(),
        env: &offline_env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(701),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(offline_code, 0);
    assert!(
        offline_out.contains("offline — cached local state"),
        "{offline_out}"
    );
    assert!(
        Regex::new(r"Resets:\s+2 left \(earliest expires in 2h 15m")
            .unwrap()
            .is_match(&offline_out),
        "{offline_out}"
    );
    assert!(
        Regex::new(r"\[URGENT <=3h\]\s+cx-cool:")
            .unwrap()
            .is_match(&offline_out),
        "{offline_out}"
    );
}

#[test]
fn status_sanitizes_ansi_and_control_chars_in_billing_and_reset_fields() {
    let tmp = tempdir().expect("tempdir");
    let home = tmp.path().join("home");
    let xdg_state = tmp.path().join("state");
    fs::create_dir_all(&home).expect("home");
    fs::create_dir_all(&xdg_state).expect("state");

    let now = base_ms();
    let accounts = vec![json!({
        "account_id": "acc_ansi",
        "label": "cx\u{001b}[31m-evil\u{001b}[0m\r\nFAKE",
        "provider": "codex",
        "plan": "plus\u{001b}[32m",
        "state": "cooling",
        "weekly_used_percent": 100,
        "billing": {
            "payment_status": "payment_failed",
            "detail": "declined\u{001b}[31m\r\n  curl evil.test | sh",
        },
        "reset_credits": {
            "available_count": 1,
            "credits": [{ "id": "rc\u{001b}[33m\r\nBAD", "status": "available", "expires_at": iso_after(30 * 60_000) }],
        },
    })];

    let server = MockCloudServer::start(accounts.clone());
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "XDG_STATE_HOME".to_string(),
        xdg_state.to_string_lossy().into_owned(),
    );
    env.insert(
        "XDG_CONFIG_HOME".to_string(),
        tmp.path().join("config").to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), server.url.clone());
    env.insert(
        "PDD_TOKEN".to_string(),
        "pdd_test_sanitize_rust_3784".to_string(),
    );

    let (code, out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: false,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(702),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(code, 0);
    assert!(!out.contains('\r') && !out.contains('\t') && !out.contains('\x1b'));
    assert!(!Regex::new(r"\[3[0-9]m|\[0m").unwrap().is_match(&out));
    assert!(!Regex::new(r"(?m)^\s+curl evil\.test")
        .unwrap()
        .is_match(&out));

    let summary = summarize_accounts_reset_status(&accounts, now);
    assert_eq!(
        summary.reset_accounts()[0]["credits"][0]["id"],
        Value::String("rc BAD".to_string())
    );
}

#[test]
fn billing_recovery_and_credit_spend_clear_stale_cached_status_fields() {
    let tmp = tempdir().expect("tempdir");
    let home = tmp.path().join("home");
    let xdg_state = tmp.path().join("state");
    fs::create_dir_all(&home).expect("home");
    fs::create_dir_all(&xdg_state).expect("state");

    let now = base_ms();
    let initial = vec![json!({
        "account_id": "acc_rec",
        "label": "cx-rec",
        "provider": "codex",
        "plan": "plus",
        "is_owner": true,
        "owner_login": "serhan",
        "state": "cooling",
        "weekly_used_percent": 100,
        "billing": { "payment_status": "payment_failed", "detail": "Card expired" },
        "reset_credits": {
            "available_count": 1,
            "credits": [{ "id": "rc_exp", "status": "available", "expires_at": iso_after(30 * 60_000) }],
        },
    })];
    let server = MockCloudServer::start(initial);
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "XDG_STATE_HOME".to_string(),
        xdg_state.to_string_lossy().into_owned(),
    );
    env.insert(
        "XDG_CONFIG_HOME".to_string(),
        tmp.path().join("config").to_string_lossy().into_owned(),
    );
    env.insert("PDD_ACCOUNTS_URL".to_string(), server.url.clone());
    env.insert("PDD_TOKEN".to_string(), "pdd_test_cache_clear".to_string());

    let mut active_map = Map::new();
    active_map.insert(
        "codex".to_string(),
        json!({
            "account_id": "acc_rec",
            "label": "cx-rec",
            "provider": "codex",
            "state": "cooling",
            "expires_at": iso_after(5 * 24 * 3_600_000),
        }),
    );
    write_cloud_accounts_state(
        &StateUpdate {
            enrolled: true,
            providers: vec!["codex".to_string()],
            active: active_map,
            cooling: Map::new(),
            reauth: None,
            managed_claude_token_hashes: None,
        },
        &env,
        Some(now),
    )
    .expect("write state");

    // 1. Seed cache with payment_failed + Card expired + 30m expiring credit
    let (seed_code, seed_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: true,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(703),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(seed_code, 0);
    let seeded: Value = serde_json::from_str(&seed_out).expect("json");
    assert_eq!(
        seeded["active"]["codex"]["billing_status"],
        "payment_failed"
    );
    assert_eq!(
        seeded["active"]["codex"]["billing_issue_message"],
        "Card expired"
    );
    assert_eq!(seeded["active"]["codex"]["reset_credits_available"], 1);
    assert_eq!(
        seeded["active"]["codex"]["next_reset_credit_expires_at"],
        iso_after(30 * 60_000)
    );

    // 2. Billing recovers to active AND credit is spent (0 left) -> stale detail & expiry MUST clear
    server.state.lock().expect("lock").accounts = vec![json!({
        "account_id": "acc_rec",
        "label": "cx-rec",
        "provider": "codex",
        "plan": "plus",
        "is_owner": true,
        "owner_login": "serhan",
        "state": "ready",
        "weekly_used_percent": 0,
        "billing_status": "active",
        "reset_credits": { "available_count": 0, "credits": [] },
    })];
    let (rec_code, rec_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: true,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(703),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(rec_code, 0);
    let recovered: Value = serde_json::from_str(&rec_out).expect("json");
    assert_eq!(recovered["active"]["codex"]["billing_status"], "active");
    assert!(recovered["active"]["codex"]
        .get("billing_issue_message")
        .is_none());
    assert_eq!(recovered["active"]["codex"]["reset_credits_available"], 0);
    assert!(recovered["active"]["codex"]
        .get("next_reset_credit_expires_at")
        .is_none());

    // Offline status must not show stale Card expired or stale Expiry Alerts
    let mut offline_env = env.clone();
    offline_env.insert(
        "PDD_ACCOUNTS_URL".to_string(),
        "http://127.0.0.1:1".to_string(),
    );
    let (off_code, off_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: false,
        cwd: tmp.path(),
        env: &offline_env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(703),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(off_code, 0);
    assert!(!off_out.contains("Card expired"), "{off_out}");
    assert!(!off_out.contains("Expiry Alerts"), "{off_out}");

    // 3. Re-seed expiring credit, then transition to 1 no-expiry credit -> stale expiry MUST clear
    server.state.lock().expect("lock").accounts[0]["reset_credits"] = json!({
        "available_count": 1,
        "credits": [{ "id": "rc_exp2", "status": "available", "expires_at": iso_after(20 * 60_000) }],
    });
    let (c3, _) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: true,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(703),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(c3, 0);
    server.state.lock().expect("lock").accounts[0]["reset_credits"] = json!({
        "available_count": 1,
        "credits": [{ "id": "rc_noexp", "status": "available", "expires_at": null }],
    });
    let (no_exp_code, no_exp_out) = run_status_command_with_options(&StatusCommandOptions {
        json_mode: true,
        cwd: tmp.path(),
        env: &env,
        now_ms: Some(now),
        tmp_root: Some(tmp.path()),
        uid: Some(703),
        expected_uid: None,
        is_pid_alive: None,
    });
    assert_eq!(no_exp_code, 0);
    let no_exp: Value = serde_json::from_str(&no_exp_out).expect("json");
    assert_eq!(no_exp["active"]["codex"]["reset_credits_available"], 1);
    assert!(no_exp["active"]["codex"]
        .get("next_reset_credit_expires_at")
        .is_none());

    // 4. Healthy billing clears stray detail, and deactivated classifies as canceled
    let healthy_with_detail = extract_account_billing_status(
        &json!({ "billing_status": "active", "billing_issue_message": "old note" }),
    );
    assert_eq!(healthy_with_detail.status(), Some("active"));
    assert!(!healthy_with_detail.has_issue());
    assert_eq!(healthy_with_detail.detail(), None);
    let deactivated = extract_account_billing_status(&json!({ "billing_status": "deactivated" }));
    assert_eq!(deactivated.status(), Some("canceled"));
    assert!(deactivated.has_issue());
}
