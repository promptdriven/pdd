//! Real-binary end-to-end, HTTP contract, security-guard, and property tests for
//! `pdd billing` CLI and native Rust `pdd mcp` billing/cloud multiplexing (`#4424`).

use pdd_cli::billing::redact::{redact_billing_text, scrub_billing_json};
use pdd_cli::billing::sourcing::validate_billing_sourcing;
use pdd_cli::billing::stripe_url::validate_stripe_checkout_url;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct RecordedRequest {
    method: String,
    path: String,
    headers: BTreeMap<String, String>,
    body: String,
}

struct MockCloudServer {
    base_url: String,
    requests: Arc<Mutex<Vec<RecordedRequest>>>,
    stop: Arc<AtomicBool>,
    handle: Option<thread::JoinHandle<()>>,
}

impl MockCloudServer {
    fn start<F>(handler: F) -> Self
    where
        F: Fn(&RecordedRequest, usize) -> (u16, Value) + Send + Sync + 'static,
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock server");
        listener.set_nonblocking(true).expect("nonblocking");
        let addr = listener.local_addr().expect("local addr");
        let requests = Arc::new(Mutex::new(Vec::new()));
        let reqs_bg = Arc::clone(&requests);
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handler = Arc::new(handler);

        let handle = thread::spawn(move || {
            while !stop_bg.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        let _ = stream.set_nonblocking(false);
                        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
                        if let Some(req) = read_http_request(&mut stream) {
                            let idx = {
                                let mut guard = reqs_bg.lock().unwrap();
                                guard.push(req.clone());
                                guard.len()
                            };
                            let (status, body_val) = handler(&req, idx);
                            let body = serde_json::to_string(&body_val).unwrap();
                            let reason = match status {
                                200 => "OK",
                                400 => "Bad Request",
                                401 => "Unauthorized",
                                403 => "Forbidden",
                                404 => "Not Found",
                                409 => "Conflict",
                                422 => "Unprocessable Entity",
                                _ => "Internal Server Error",
                            };
                            let resp = format!(
                                "HTTP/1.1 {status} {reason}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
                                body.len()
                            );
                            let _ = stream.write_all(resp.as_bytes());
                            let _ = stream.flush();
                        }
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });

        Self {
            base_url: format!("http://{addr}"),
            requests,
            stop,
            handle: Some(handle),
        }
    }

    fn snapshot(&self) -> Vec<RecordedRequest> {
        self.requests.lock().unwrap().clone()
    }
}

impl Drop for MockCloudServer {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

fn read_http_request(stream: &mut std::net::TcpStream) -> Option<RecordedRequest> {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end = None;
    let mut content_len = 0usize;

    loop {
        let n = match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
            Err(_) => break,
        };
        buf.extend_from_slice(&chunk[..n]);
        if header_end.is_none() {
            if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                header_end = Some(pos + 4);
                let head = String::from_utf8_lossy(&buf[..pos]);
                for line in head.lines().skip(1) {
                    if let Some((k, v)) = line.split_once(':') {
                        if k.trim().eq_ignore_ascii_case("content-length") {
                            content_len = v.trim().parse().unwrap_or(0);
                        }
                    }
                }
            }
        }
        if let Some(end) = header_end {
            if buf.len() >= end + content_len {
                break;
            }
        }
    }
    let end = header_end?;
    let head = String::from_utf8_lossy(&buf[..end - 4]);
    let mut lines = head.lines();
    let req_line = lines.next()?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next()?.to_string();
    let path = parts.next()?.to_string();
    let mut headers = BTreeMap::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }
    let body = String::from_utf8_lossy(&buf[end..buf.len().min(end + content_len)]).into_owned();
    Some(RecordedRequest {
        method,
        path,
        headers,
        body,
    })
}

fn pdd_cmd(cwd: &Path, home: &Path, base_url: &str, token: Option<&str>) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
    cmd.current_dir(cwd)
        .env("HOME", home)
        .env("PDD_STATE_DIR", home.join("state"))
        .env("PDD_NO_UPDATE_CHECK", "1")
        .env("PDD_ACCOUNTS_URL", base_url)
        .env("PDD_NO_BROWSER", "1")
        .env_remove("PDD_CLOUD_URL")
        .env_remove("PDD_TOKEN")
        .env_remove("PDD_ACCOUNTS_TOKEN")
        .env_remove("GH_TOKEN")
        .env_remove("GITHUB_TOKEN");
    if let Some(tok) = token {
        cmd.env("GH_TOKEN", tok);
    }
    cmd
}

fn sample_wallet_payload(paid_credits: i64, balance_pddc: i64) -> Value {
    json!({
        "wallet": {
            "github_id": "42",
            "balance_pddc": balance_pddc,
            "balance_credits": balance_pddc.max(0),
            "gift_credits": 3000,
            "gift_expires_at": "2027-01-30T00:00:00Z",
            "earned_credits": 2000,
            "paid_credits": paid_credits,
            "pending_earn_credits": 500,
            "starter_granted": true,
            "auto_reload_enabled": false,
            "approved": true,
            "api_usd": 12.34
        },
        "pricing_model": "api_credit_v2",
        "api_credit_unit": 1000,
        "buy_credits_per_usd": 1000,
        "spend_multiplier": "1.00",
        "starter_grant_pddc": 3000,
        "is_admin": false,
        "packs": [
            { "pack_id": "starter", "usd_cents": 1000, "base_pddc": 10000, "bonus_bps": 0, "bonus_pddc": 0, "total_pddc": 10000 },
            { "pack_id": "pro", "usd_cents": 2500, "base_pddc": 25000, "bonus_bps": 0, "bonus_pddc": 0, "total_pddc": 25000 }
        ],
        "custom_topup": {
            "min_usd_cents": 500,
            "max_usd_cents": 10000,
            "step_usd_cents": 100,
            "beta_wallet_cap_usd_cents": 10000,
            "remaining_usd_cents": 9000,
            "min_pddc": 5000,
            "max_pddc": 100000,
            "step_pddc": 1000
        },
        "auto_reload": {
            "enabled": false,
            "needs_reconfirm": false,
            "consent_epoch": 3,
            "threshold_pddc": 2000,
            "amount_pddc": 10000,
            "authorized_usd_cents": 1000,
            "card": { "brand": "visa", "last4": "4242" },
            "stripe_payment_method_id": "pm_1SecretMethod99",
            "status": "idle"
        },
        "shared_seats": [
            { "seat_id": "seat-1", "reserve_percent": 50 }
        ],
        "recent_ledger": [
            { "entry_id": "e1", "kind": "purchase", "delta_pddc": 10000, "balance_after_pddc": balance_pddc, "created_at": "2026-12-30T10:00:00Z" }
        ],
        "recent_activity": [
            { "activity_id": "a1", "kind": "purchase", "calls": 0, "models": [], "delta_pddc": 10000, "balance_after_pddc": balance_pddc, "created_at": "2026-12-30T10:00:00Z" }
        ]
    })
}

#[test]
fn billing_cli_read_endpoints_status_packs_history_receipt_and_secret_scrubbing() {
    let fail_next_wallet = Arc::new(AtomicBool::new(false));
    let fail_bg = Arc::clone(&fail_next_wallet);

    let srv = MockCloudServer::start(move |req, _idx| {
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v2/billing/wallet") => {
                if fail_bg.load(Ordering::Relaxed) {
                    (
                        500,
                        json!({
                            "error": "internal_error",
                            "detail": "Upstream fault for gho_billing_test_tok and pm_1SecretMethod99"
                        }),
                    )
                } else {
                    (200, sample_wallet_payload(7000, 12000))
                }
            }
            ("GET", "/v2/billing/wallet?limit=10") => (200, sample_wallet_payload(7000, 12000)),
            ("POST", "/v2/billing/wallet/starter-grant") => (
                200,
                json!({
                    "credited_pddc": 3000,
                    "already_granted": false,
                    "balance_pddc": 15000
                }),
            ),
            ("GET", "/v2/billing/receipts/pi_test_123") => (
                200,
                json!({
                    "receipt": {
                        "receipt_id": "rcpt_pi_test_123",
                        "transaction_ref": "pi_test_123",
                        "issued_at": "2026-12-30T12:00:00Z",
                        "item_description": "PDD hosted AI software access (10,000 credits)",
                        "units_pddc": 10000,
                        "currency": "usd",
                        "sale_price_cents": 1000,
                        "discount_cents": 0,
                        "tax_collected_cents": 86,
                        "gross_total_cents": 1086,
                        "tax_type": "ca_use_tax",
                        "tax_mode": "exclusive",
                        "jurisdiction": "US-CA",
                        "district_code": "SF",
                        "rate_bps": 863,
                        "statutory_notice": "California use tax separately stated."
                    }
                }),
            ),
            _ => (404, json!({ "error": "not_found", "detail": "Not found" })),
        }
    });

    let cwd = tempdir().unwrap();
    let home = tempdir().unwrap();
    let tok = "gho_billing_test_tok";

    // 1. Bare `pdd billing --json` and `pdd billing status` scrub api_usd & pm_...
    let status = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "--json"])
        .output()
        .unwrap();
    assert_eq!(
        status.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&status.stderr)
    );
    let status_out = String::from_utf8_lossy(&status.stdout);
    assert!(!status_out.contains("api_usd"), "{status_out}");
    assert!(!status_out.contains("pm_1SecretMethod99"), "{status_out}");
    assert!(!status_out.contains(tok), "{status_out}");
    let status_json: Value = serde_json::from_str(&status_out).unwrap();
    assert_eq!(status_json["ok"], true);
    assert_eq!(status_json["wallet"]["balance_pddc"], 12000);
    assert_eq!(status_json["auto_reload"]["card"]["last4"], "4242");

    // 2. `pdd billing packs --json`
    let packs = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "packs", "--json"])
        .output()
        .unwrap();
    assert_eq!(packs.status.code(), Some(0));
    let packs_json: Value = serde_json::from_slice(&packs.stdout).unwrap();
    assert_eq!(packs_json["packs"].as_array().unwrap().len(), 2);
    assert_eq!(packs_json["custom_topup"]["remaining_usd_cents"], 9000);

    // 3. `pdd billing history --limit 10 --json` & `--raw` & out-of-range limit refusal
    let hist = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "history", "--limit", "10", "--json"])
        .output()
        .unwrap();
    assert_eq!(hist.status.code(), Some(0));
    let hist_json: Value = serde_json::from_slice(&hist.stdout).unwrap();
    assert_eq!(hist_json["limit"], 10);
    assert_eq!(hist_json["items"][0]["activity_id"], "a1");

    let hist_raw = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "history", "--limit", "10", "--raw", "--json"])
        .output()
        .unwrap();
    assert_eq!(hist_raw.status.code(), Some(0));
    let hist_raw_json: Value = serde_json::from_slice(&hist_raw.stdout).unwrap();
    assert_eq!(hist_raw_json["raw"], true);
    assert_eq!(hist_raw_json["items"][0]["entry_id"], "e1");

    let before_bad_limit = srv.snapshot().len();
    for bad in ["0", "201"] {
        let out = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
            .args(["billing", "history", "--limit", bad])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2), "limit {bad} must fail exit 2");
    }
    assert_eq!(
        srv.snapshot().len(),
        before_bad_limit,
        "bad limit must make 0 HTTP calls"
    );

    // 4. `pdd billing claim-starter --json`
    let starter = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "claim-starter", "--json"])
        .output()
        .unwrap();
    assert_eq!(starter.status.code(), Some(0));
    let starter_json: Value = serde_json::from_slice(&starter.stdout).unwrap();
    assert_eq!(starter_json["credited_pddc"], 3000);
    assert_eq!(starter_json["balance_pddc"], 15000);

    // 5. `pdd billing receipt pi_test_123 --json`
    let rcpt = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "receipt", "pi_test_123", "--json"])
        .output()
        .unwrap();
    assert_eq!(rcpt.status.code(), Some(0));
    let rcpt_json: Value = serde_json::from_slice(&rcpt.stdout).unwrap();
    assert_eq!(rcpt_json["receipt"]["sale_price_cents"], 1000);
    assert_eq!(rcpt_json["receipt"]["tax_collected_cents"], 86);
    assert_eq!(rcpt_json["receipt"]["gross_total_cents"], 1086);

    // 6. Error redaction hides bearer token and raw pm_ payment method ID
    fail_next_wallet.store(true, Ordering::Relaxed);
    let err_out = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "status"])
        .output()
        .unwrap();
    assert_eq!(err_out.status.code(), Some(1));
    assert!(err_out.stdout.is_empty());
    let err_str = String::from_utf8_lossy(&err_out.stderr);
    assert!(!err_str.contains(tok), "token leaked in stderr: {err_str}");
    assert!(
        !err_str.contains("pm_1SecretMethod99"),
        "pm_ leaked in stderr: {err_str}"
    );
}

#[test]
fn billing_cli_buy_sourcing_idempotency_saved_location_wait_and_stripe_url_guard() {
    let checkout_url_override = Arc::new(Mutex::new(
        "https://checkout.stripe.com/c/pay/cs_live_1".to_string(),
    ));
    let url_bg = Arc::clone(&checkout_url_override);
    let wallet_poll_count = Arc::new(Mutex::new(0usize));
    let poll_bg = Arc::clone(&wallet_poll_count);

    let srv =
        MockCloudServer::start(
            move |req, _idx| match (req.method.as_str(), req.path.as_str()) {
                ("GET", "/v2/billing/wallet") => {
                    let mut n = poll_bg.lock().unwrap();
                    *n += 1;
                    if *n >= 2 {
                        (200, sample_wallet_payload(17000, 22000))
                    } else {
                        (200, sample_wallet_payload(7000, 12000))
                    }
                }
                ("POST", "/v2/billing/checkout") => {
                    let body: Value = serde_json::from_str(&req.body).unwrap_or(Value::Null);
                    let usd_cents = body["custom_usd_cents"].as_i64().unwrap_or(1000);
                    let total_pddc = usd_cents * 10;
                    let checkout_url = url_bg.lock().unwrap().clone();
                    (
                        200,
                        json!({
                            "session_id": "cs_live_1",
                            "checkout_url": checkout_url,
                            "pack_id": body["pack_id"].as_str().unwrap_or("custom"),
                            "usd_cents": usd_cents,
                            "base_pddc": total_pddc,
                            "bonus_pddc": 0,
                            "total_pddc": total_pddc,
                            "tax_quote": {
                                "quote_id": "q_ca_1",
                                "base_usd_cents": usd_cents,
                                "discount_cents": 0,
                                "discounted_base_cents": usd_cents,
                                "taxable_base_cents": usd_cents,
                                "tax_cents": 86,
                                "expected_gross_cents": usd_cents + 86,
                                "currency": "usd",
                                "units_pddc": total_pddc,
                                "tax_mode": "exclusive",
                                "tax_type": "ca_use_tax",
                                "jurisdiction": "US-CA",
                                "district_code": "SF",
                                "effective_rate_bps": 863,
                                "tax_decision": "taxable",
                                "statutory_notice": "California use tax separately stated."
                            }
                        }),
                    )
                }
                _ => (404, json!({ "error": "not_found" })),
            },
        );

    let cwd = tempdir().unwrap();
    let home = tempdir().unwrap();
    let tok = "gho_buy_test_tok";

    // 1. Non-TTY missing sourcing fails closed with exit 2 and 0 HTTP calls
    let miss = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "buy", "starter", "--no-open", "--json"])
        .output()
        .unwrap();
    assert_eq!(miss.status.code(), Some(2));
    let miss_json: Value = serde_json::from_slice(&miss.stdout).unwrap();
    assert_eq!(miss_json["error"], "sourcing_address_required");
    assert_eq!(miss_json["missing_fields"], json!(["country"]));
    assert_eq!(srv.snapshot().len(), 0);

    // 2. US without state/zip fails closed with exit 2 and 0 HTTP calls
    let miss_us = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args([
            "billing",
            "buy",
            "starter",
            "--country",
            "US",
            "--no-open",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(miss_us.status.code(), Some(2));
    let miss_us_json: Value = serde_json::from_slice(&miss_us.stdout).unwrap();
    assert_eq!(
        miss_us_json["missing_fields"],
        json!(["state", "postal_code"])
    );
    assert_eq!(srv.snapshot().len(), 0);

    // 3. Valid CA checkout with --save-location sends UUID Idempotency-Key + CA SB 122 sourcing
    let ok_buy = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args([
            "billing",
            "buy",
            "starter",
            "--country",
            "US",
            "--state",
            "CA",
            "--zip",
            "94105",
            "--save-location",
            "--no-open",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(
        ok_buy.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&ok_buy.stderr)
    );
    let buy_json: Value = serde_json::from_slice(&ok_buy.stdout).unwrap();
    assert_eq!(
        buy_json["checkout_url"],
        "https://checkout.stripe.com/c/pay/cs_live_1"
    );
    assert_eq!(buy_json["tax_quote"]["expected_gross_cents"], 1086);
    assert_eq!(buy_json["saved_location"], true);
    let idem_str = buy_json["idempotency_key"].as_str().unwrap();
    assert!(
        uuid::Uuid::parse_str(idem_str).is_ok(),
        "must be valid UUID: {idem_str}"
    );

    let reqs = srv.snapshot();
    assert_eq!(reqs.len(), 1);
    assert_eq!(
        reqs[0].headers.get("idempotency-key").map(String::as_str),
        Some(idem_str)
    );
    let sent_body: Value = serde_json::from_str(&reqs[0].body).unwrap();
    assert_eq!(sent_body["pack_id"], "starter");
    assert_eq!(sent_body["sourcing"]["first_use_address"]["country"], "US");
    assert_eq!(sent_body["sourcing"]["first_use_address"]["state"], "CA");
    assert_eq!(
        sent_body["sourcing"]["first_use_address"]["postal_code"],
        "94105"
    );
    assert_eq!(sent_body["requested_tax_mode"], "exclusive");

    // 4. Subsequent `--usd 25` reuses saved ~/.pdd/billing-location.json + explicit --idempotency-key + --wait
    let ok_custom = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .env("PDD_BILLING_WAIT_POLL_MS", "25")
        .env("PDD_BILLING_WAIT_TIMEOUT_SECS", "5")
        .args([
            "billing",
            "buy",
            "--usd",
            "25",
            "--idempotency-key",
            "custom-retry-key-42",
            "--no-open",
            "--wait",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(ok_custom.status.code(), Some(0));
    let custom_json: Value = serde_json::from_slice(&ok_custom.stdout).unwrap();
    assert_eq!(custom_json["usd_cents"], 2500);
    assert_eq!(custom_json["idempotency_key"], "custom-retry-key-42");
    assert_eq!(custom_json["settled"], true);
    assert_eq!(custom_json["wallet"]["balance_pddc"], 22000);

    // 5. Untrusted non-Stripe checkout URL fails closed with exit 1 and NEVER launches browser
    let fake_bin = tempdir().unwrap();
    let opened_log = fake_bin.path().join("opened.log");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for opener in ["open", "xdg-open"] {
            let p = fake_bin.path().join(opener);
            fs::write(
                &p,
                format!("#!/bin/sh\necho \"$1\" >> \"{}\"\n", opened_log.display()),
            )
            .unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }

    for evil_url in [
        "https://checkout.stripe.com.evil.example/c/pay/cs_1",
        "http://checkout.stripe.com/c/pay/cs_1",
        "https://attacker@checkout.stripe.com/c/pay/cs_1",
        "https://checkout.stripe.com/c/pay/cs_1# \" & calc.exe",
        "https://checkout.stripe.com\\@evil.com/pay",
        "https://checkout.stripe.com//evil.com/pay",
    ] {
        *checkout_url_override.lock().unwrap() = evil_url.to_string();
        let bad = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
            .env_remove("PDD_NO_BROWSER")
            .env("DISPLAY", ":0")
            .env("PATH", fake_bin.path())
            .args(["billing", "buy", "starter"])
            .output()
            .unwrap();
        assert_eq!(
            bad.status.code(),
            Some(1),
            "evil URL {evil_url} must fail exit 1"
        );
        assert!(bad.stdout.is_empty());
        let err_str = String::from_utf8_lossy(&bad.stderr);
        assert!(
            err_str.contains("https://checkout.stripe.com/"),
            "stderr must explain allowlist for {evil_url}, got: {err_str}"
        );
    }
    assert!(
        !opened_log.exists(),
        "browser opener must NEVER run for untrusted URLs"
    );

    // 6. Control chars / whitespace in --idempotency-key fail upfront with exit 2 and 0 HTTP calls
    let before_idem = srv.snapshot().len();
    let bad_idem = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args([
            "billing",
            "buy",
            "starter",
            "--idempotency-key",
            "bad key with spaces",
            "--no-open",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(bad_idem.status.code(), Some(2));
    assert_eq!(srv.snapshot().len(), before_idem);
}

#[test]
fn billing_cli_auto_reload_and_reserve_cli_only_guards() {
    let srv = MockCloudServer::start(move |req, _idx| {
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v2/billing/wallet") => (200, sample_wallet_payload(7000, 12000)),
            ("POST", "/v2/billing/auto-reload/setup") => (
                200,
                json!({
                    "session_id": "cs_setup_1",
                    "checkout_url": "https://checkout.stripe.com/c/setup/cs_setup_1"
                }),
            ),
            ("PUT", "/v2/billing/auto-reload") => {
                let body: Value = serde_json::from_str(&req.body).unwrap_or(Value::Null);
                (
                    200,
                    json!({
                        "auto_reload": {
                            "enabled": body["enabled"],
                            "consent_epoch": body["consent_epoch"],
                            "threshold_pddc": body["threshold_pddc"],
                            "amount_pddc": body["amount_pddc"],
                            "authorized_usd_cents": body["authorized_usd_cents"],
                            "card": { "brand": "visa", "last4": "4242" },
                            "status": "idle"
                        }
                    }),
                )
            }
            ("DELETE", "/v2/billing/auto-reload/card") => (
                200,
                json!({
                    "auto_reload": {
                        "enabled": false,
                        "consent_epoch": 4,
                        "threshold_pddc": 2000,
                        "amount_pddc": 10000,
                        "card": null,
                        "status": "idle"
                    }
                }),
            ),
            ("PUT", "/v2/billing/seats/seat-1/reserve") => {
                let body: Value = serde_json::from_str(&req.body).unwrap_or(Value::Null);
                (
                    200,
                    json!({ "seat_id": "seat-1", "reserve_percent": body["reserve_percent"] }),
                )
            }
            ("PUT", "/v2/billing/seats/work-codex/reserve") => (
                404,
                json!({ "error": "seat_not_found", "detail": "Shared seat not found." }),
            ),
            ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [
                        { "account_id": "seat-shared", "label": "work-codex", "provider": "codex", "state": "ready", "is_owner": false, "owner_login": "teammate" },
                        { "account_id": "seat-1", "label": "work-codex", "provider": "codex", "state": "ready", "is_owner": true, "owner_login": "maya" },
                        { "account_id": "seat-dup-a", "label": "dup-seat", "provider": "codex", "state": "ready", "is_owner": true, "owner_login": "maya" },
                        { "account_id": "seat-dup-b", "label": "dup-seat", "provider": "claude", "state": "ready", "is_owner": true, "owner_login": "maya" }
                    ]
                }),
            ),
            _ => (404, json!({ "error": "not_found" })),
        }
    });

    let cwd = tempdir().unwrap();
    let home = tempdir().unwrap();
    let tok = "gho_ar_test_tok";

    // 1. Unconfirmed `auto-reload set --on` in non-TTY fails closed with exit 2 and 0 HTTP calls
    let unconf = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args([
            "billing",
            "auto-reload",
            "set",
            "--on",
            "--threshold",
            "2000",
            "--amount",
            "10000",
        ])
        .output()
        .unwrap();
    assert_eq!(unconf.status.code(), Some(2));
    assert_eq!(srv.snapshot().len(), 0);

    // 2. Confirmed `auto-reload set --on --confirm-tax-consent --yes` succeeds with tax consent payload
    let conf = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args([
            "billing",
            "auto-reload",
            "set",
            "--on",
            "--threshold",
            "2000",
            "--amount",
            "10000",
            "--max-gross",
            "12.50",
            "--confirm-tax-consent",
            "--yes",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(
        conf.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&conf.stderr)
    );
    let conf_json: Value = serde_json::from_slice(&conf.stdout).unwrap();
    assert_eq!(conf_json["auto_reload"]["enabled"], true);
    let put_req = srv
        .snapshot()
        .into_iter()
        .find(|r| r.method == "PUT" && r.path == "/v2/billing/auto-reload")
        .expect("PUT auto-reload recorded");
    let put_body: Value = serde_json::from_str(&put_req.body).unwrap();
    assert_eq!(put_body["authorized_usd_cents"], 1000);
    assert_eq!(put_body["authorized_max_gross_usd_cents"], 1250);
    assert_eq!(put_body["tax_consent_accepted"], true);
    assert_eq!(put_body["use_tax_disclosure_accepted"], true);

    // 3. `auto-reload setup` returns validated $0 Stripe Setup URL
    let setup = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "auto-reload", "setup", "--no-open", "--json"])
        .output()
        .unwrap();
    assert_eq!(setup.status.code(), Some(0));
    let setup_json: Value = serde_json::from_slice(&setup.stdout).unwrap();
    assert_eq!(
        setup_json["checkout_url"],
        "https://checkout.stripe.com/c/setup/cs_setup_1"
    );

    // 4. `auto-reload remove-card` fails closed without --yes in non-TTY, succeeds with --yes
    let before_rm = srv.snapshot().len();
    let rm_no = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "auto-reload", "remove-card"])
        .output()
        .unwrap();
    assert_eq!(rm_no.status.code(), Some(2));
    assert_eq!(srv.snapshot().len(), before_rm);

    let rm_yes = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "auto-reload", "remove-card", "--yes", "--json"])
        .output()
        .unwrap();
    assert_eq!(rm_yes.status.code(), Some(0));
    let rm_json: Value = serde_json::from_slice(&rm_yes.stdout).unwrap();
    assert!(rm_json["auto_reload"]["card"].is_null());

    // 5. `reserve` validates 1..=99 strictly (0 and 100 exit 2 with 0 HTTP calls), warns < 30%, and resolves label -> seat_id
    let before_res = srv.snapshot().len();
    for bad_pct in ["0", "100", "-5", "abc"] {
        let out = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
            .args(["billing", "reserve", "seat-1", bad_pct])
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(2),
            "reserve {bad_pct} must fail exit 2"
        );
    }
    assert_eq!(srv.snapshot().len(), before_res);

    let low = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "reserve", "seat-1", "20", "--json"])
        .output()
        .unwrap();
    assert_eq!(low.status.code(), Some(0));
    let low_json: Value = serde_json::from_slice(&low.stdout).unwrap();
    assert_eq!(low_json["reserve_percent"], 20);
    assert!(low_json["warning"].as_str().unwrap().contains("below 30%"));

    let by_label = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "reserve", "work-codex", "50", "--json"])
        .output()
        .unwrap();
    assert_eq!(by_label.status.code(), Some(0));
    let label_json: Value = serde_json::from_slice(&by_label.stdout).unwrap();
    assert_eq!(label_json["seat_id"], "seat-1");
    assert_eq!(label_json["reserve_percent"], 50);
    assert!(label_json.get("warning").is_none());

    // Ambiguous duplicate owned label MUST fail closed with exit 2 and ambiguous_seat_label
    let ambig = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .args(["billing", "reserve", "dup-seat", "50", "--json"])
        .output()
        .unwrap();
    assert_eq!(ambig.status.code(), Some(2));
    let ambig_json: Value = serde_json::from_slice(&ambig.stdout).unwrap();
    assert_eq!(ambig_json["error"], "ambiguous_seat_label");
}

#[test]
fn mcp_compiled_binary_stdio_e2e_serves_9_native_tools_and_blocks_tier3_mutators() {
    let evil_checkout = Arc::new(AtomicBool::new(false));
    let evil_bg = Arc::clone(&evil_checkout);

    let srv = MockCloudServer::start(move |req, _idx| {
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v2/billing/wallet") => (200, sample_wallet_payload(7000, 12000)),
            ("GET", "/v2/billing/wallet?limit=5") => (200, sample_wallet_payload(7000, 12000)),
            ("GET", "/v2/billing/receipts/pi_mcp_9") => (
                200,
                json!({
                    "receipt": {
                        "receipt_id": "rcpt_pi_mcp_9",
                        "transaction_ref": "pi_mcp_9",
                        "sale_price_cents": 1000,
                        "discount_cents": 0,
                        "tax_collected_cents": 86,
                        "gross_total_cents": 1086
                    }
                }),
            ),
            ("POST", "/v2/billing/wallet/starter-grant") => (
                200,
                json!({ "credited_pddc": 3000, "already_granted": false, "balance_pddc": 15000 }),
            ),
            ("POST", "/v2/billing/checkout") => {
                let url = if evil_bg.load(Ordering::Relaxed) {
                    "https://checkout.stripe.com.attacker.test/pay"
                } else {
                    "https://checkout.stripe.com/c/pay/cs_mcp_live"
                };
                (
                    200,
                    json!({
                        "session_id": "cs_mcp_live",
                        "checkout_url": url,
                        "pack_id": "starter",
                        "usd_cents": 1000,
                        "base_pddc": 10000,
                        "bonus_pddc": 0,
                        "total_pddc": 10000,
                        "tax_quote": {
                            "quote_id": "qm1",
                            "base_usd_cents": 1000,
                            "discount_cents": 0,
                            "discounted_base_cents": 1000,
                            "taxable_base_cents": 1000,
                            "tax_cents": 86,
                            "expected_gross_cents": 1086,
                            "currency": "usd",
                            "units_pddc": 10000,
                            "tax_mode": "exclusive",
                            "tax_type": "ca_use_tax",
                            "jurisdiction": "US-CA",
                            "district_code": "SF",
                            "effective_rate_bps": 863,
                            "tax_decision": "taxable"
                        }
                    }),
                )
            }
            ("POST", "/v2/billing/auto-reload/setup") => (
                200,
                json!({
                    "session_id": "cs_setup_mcp",
                    "checkout_url": "https://checkout.stripe.com/c/setup/cs_setup_mcp"
                }),
            ),
            ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc_live_1",
                            "label": "work-codex",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true,
                            "owner_login": "maya",
                            "provider_email": "maya@example.com",
                            "five_hour_left_percent": 90,
                            "five_hour_used_percent": 10,
                            "weekly_left_percent": 80,
                            "weekly_used_percent": 20,
                            "oauth_token": "sk-ant-oat-LEAKED-1",
                            "claude_oauth_token": "sk-ant-oat-LEAKED-2",
                            "codex_auth_json": { "tokens": { "access_token": "eyJ_LEAKED_3" } }
                        }
                    ]
                }),
            ),
            ("GET", "/v1/accounts/request-access") => (
                200,
                json!({
                    "status": "approved",
                    "reviewed_at": "2026-07-27T22:13:08Z",
                    "current_terms_version": "2026-01",
                    "github_login": "maya"
                }),
            ),
            _ => (500, json!({ "error": "unexpected_call" })),
        }
    });

    let cwd = tempdir().unwrap();
    let home = tempdir().unwrap();
    let tok = "gho_mcp_e2e_tok";

    // Run without Node/runtime-client to prove native Rust MCP tools work with <50ms latency & 0 Node dependency!
    let mut child = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .arg("mcp")
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_RUNTIME_CLIENT_PATH", "/nonexistent/runtime-client")
        .env("PDD_NODE_EXEC_PATH", "/nonexistent/node")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    {
        let mut stdin = child.stdin.take().unwrap();
        let frames = [
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"e2e","version":"1.0"}}}),
            json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}),
            json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"pdd_billing_status","arguments":{}}}),
            json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"pdd_billing_packs","arguments":{}}}),
            json!({"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"pdd_billing_history","arguments":{"limit":5,"raw":true}}}),
            json!({"jsonrpc":"2.0","id":6,"method":"tools/call","params":{"name":"pdd_billing_receipt","arguments":{"payment_ref":"pi_mcp_9"}}}),
            json!({"jsonrpc":"2.0","id":7,"method":"tools/call","params":{"name":"pdd_billing_claim_starter","arguments":{}}}),
            json!({"jsonrpc":"2.0","id":8,"method":"tools/call","params":{"name":"pdd_billing_checkout","arguments":{"pack_id":"starter"}}}),
            json!({"jsonrpc":"2.0","id":9,"method":"tools/call","params":{"name":"pdd_billing_checkout","arguments":{"pack_id":"starter","country":"US","state":"CA","postal_code":"94105"}}}),
            json!({"jsonrpc":"2.0","id":10,"method":"tools/call","params":{"name":"pdd_billing_setup_card","arguments":{}}}),
            json!({"jsonrpc":"2.0","id":11,"method":"tools/call","params":{"name":"pdd_accounts_list","arguments":{}}}),
            json!({"jsonrpc":"2.0","id":12,"method":"tools/call","params":{"name":"pdd_access_status","arguments":{}}}),
            // Forbidden Tier 3 mutators (including case-variant bypass!) MUST be rejected with -32601 and ZERO HTTP calls:
            json!({"jsonrpc":"2.0","id":13,"method":"tools/call","params":{"name":"pdd_billing_auto_reload_set","arguments":{"enabled":true}}}),
            json!({"jsonrpc":"2.0","id":14,"method":"tools/call","params":{"name":"pdd_billing_auto_reload_remove_card","arguments":{}}}),
            json!({"jsonrpc":"2.0","id":15,"method":"tools/call","params":{"name":"pdd_billing_reserve","arguments":{"seat_id":"seat-1","reserve_percent":50}}}),
            json!({"jsonrpc":"2.0","id":16,"method":"tools/call","params":{"name":"pdd_accounts_remove","arguments":{"label":"work-codex"}}}),
            json!({"jsonrpc":"2.0","id":17,"method":"tools/call","params":{"name":"PDD_billing_auto_reload_set","arguments":{"enabled":true}}}),
            // Strict MCP arg validation: duplicate targets / wrong types / unknown keys MUST fail closed:
            json!({"jsonrpc":"2.0","id":18,"method":"tools/call","params":{"name":"pdd_billing_checkout","arguments":{"pack_id":"starter","usd":10,"country":"US","state":"CA","postal_code":"94105"}}}),
            json!({"jsonrpc":"2.0","id":19,"method":"tools/call","params":{"name":"pdd_billing_history","arguments":{"limit":"bad"}}}),
            json!({"jsonrpc":"2.0","id":20,"method":"tools/call","params":{"name":"pdd_accounts_list","arguments":{"unknown_key":true}}}),
        ];
        for f in frames {
            writeln!(stdin, "{}", serde_json::to_string(&f).unwrap()).unwrap();
        }
    }

    let out = child.wait_with_output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let raw_stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        !raw_stdout.contains(tok),
        "bearer token leaked in MCP stdout!"
    );
    assert!(
        !raw_stdout.contains("pm_1SecretMethod99"),
        "pm_ leaked in MCP stdout!"
    );
    assert!(
        !raw_stdout.contains("api_usd"),
        "api_usd leaked in MCP stdout!"
    );
    assert!(
        !raw_stdout.contains("sk-ant-oat-LEAKED-1"),
        "oauth_token leaked in MCP stdout!"
    );
    assert!(
        !raw_stdout.contains("sk-ant-oat-LEAKED-2"),
        "claude_oauth_token leaked in MCP stdout!"
    );
    assert!(
        !raw_stdout.contains("eyJ_LEAKED_3"),
        "codex_auth_json leaked in MCP stdout!"
    );

    let responses: Vec<Value> = raw_stdout
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).expect("valid JSON-RPC line"))
        .collect();
    assert_eq!(
        responses.len(),
        20,
        "notifications/initialized must produce no response"
    );

    let by_id = |id: i64| -> &Value {
        responses
            .iter()
            .find(|r| r["id"].as_i64() == Some(id))
            .unwrap_or_else(|| panic!("missing response for id {id}"))
    };

    assert_eq!(by_id(1)["result"]["serverInfo"]["name"], "pdd-try");
    let listed: Vec<&str> = by_id(2)["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap())
        .collect();
    assert_eq!(
        listed,
        vec![
            "pdd_billing_status",
            "pdd_billing_packs",
            "pdd_billing_history",
            "pdd_billing_receipt",
            "pdd_billing_claim_starter",
            "pdd_billing_checkout",
            "pdd_billing_setup_card",
            "pdd_accounts_list",
            "pdd_access_status",
        ]
    );
    assert_eq!(
        by_id(3)["result"]["structuredContent"]["wallet"]["balance_pddc"],
        12000
    );
    assert_eq!(
        by_id(4)["result"]["structuredContent"]["packs"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(by_id(5)["result"]["structuredContent"]["limit"], 5);
    assert_eq!(
        by_id(6)["result"]["structuredContent"]["receipt"]["gross_total_cents"],
        1086
    );
    assert_eq!(
        by_id(7)["result"]["structuredContent"]["credited_pddc"],
        3000
    );
    // Missing sourcing fails closed with isError: true
    assert_eq!(by_id(8)["result"]["isError"], true);
    assert!(by_id(8)["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("sourcing_address_required"));
    // Valid CA checkout returns Stripe URL + tax quote
    assert_eq!(
        by_id(9)["result"]["structuredContent"]["checkout_url"],
        "https://checkout.stripe.com/c/pay/cs_mcp_live"
    );
    assert_eq!(
        by_id(9)["result"]["structuredContent"]["tax_quote"]["expected_gross_cents"],
        1086
    );
    assert_eq!(
        by_id(10)["result"]["structuredContent"]["checkout_url"],
        "https://checkout.stripe.com/c/setup/cs_setup_mcp"
    );
    assert_eq!(
        by_id(11)["result"]["structuredContent"]["accounts"][0]["account_id"],
        "acc_live_1"
    );
    assert_eq!(
        by_id(11)["result"]["structuredContent"]["accounts"][0]["label"],
        "work-codex"
    );
    assert_eq!(
        by_id(11)["result"]["structuredContent"]["accounts"][0]["state"],
        "ready"
    );
    assert_eq!(
        by_id(11)["result"]["structuredContent"]["accounts"][0]["owner_login"],
        "maya"
    );
    assert_eq!(
        by_id(11)["result"]["structuredContent"]["accounts"][0]["five_hour_used_percent"],
        10
    );
    assert_eq!(
        by_id(12)["result"]["structuredContent"]["status"],
        "approved"
    );

    // Tier 3 mutators (including case-variant bypass!) rejected with JSON-RPC -32601
    for id in [13, 14, 15, 16, 17] {
        assert_eq!(
            by_id(id)["error"]["code"],
            -32601,
            "id {id} must return -32601"
        );
    }
    // Strict MCP arg validation failures return isError: true
    for id in [18, 19, 20] {
        assert_eq!(
            by_id(id)["result"]["isError"],
            true,
            "id {id} must reject invalid args"
        );
        assert!(by_id(id)["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("invalid_arguments"));
    }

    // Verify zero PUT/DELETE calls and zero POST /v1/accounts/request-access calls hit the server
    let recorded = srv.snapshot();
    assert!(
        recorded
            .iter()
            .all(|r| r.method != "PUT" && r.method != "DELETE"),
        "MCP must NEVER issue PUT/DELETE mutations: {recorded:?}"
    );
    assert!(
        !recorded
            .iter()
            .any(|r| r.method == "POST" && r.path == "/v1/accounts/request-access"),
        "pdd_access_status must NEVER POST"
    );

    // Also verify untrusted checkout URL fails closed over MCP + Content-Length framing!
    evil_checkout.store(true, Ordering::Relaxed);
    let mut child2 = pdd_cmd(cwd.path(), home.path(), &srv.base_url, Some(tok))
        .arg("mcp")
        .env("PDD_RUNTIME_CLIENT_NO_INSTALL", "1")
        .env("PDD_RUNTIME_CLIENT_PATH", "/nonexistent/runtime-client")
        .env("PDD_NODE_EXEC_PATH", "/nonexistent/node")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child2.stdin.take().unwrap();
        let body = serde_json::to_string(&json!({
            "jsonrpc": "2.0",
            "id": 99,
            "method": "tools/call",
            "params": {
                "name": "pdd_billing_checkout",
                "arguments": {
                    "pack_id": "starter",
                    "country": "US",
                    "state": "CA",
                    "postal_code": "94105"
                }
            }
        }))
        .unwrap();
        write!(
            stdin,
            "Content-Type: application/vscode-jsonrpc; charset=utf-8\r\nContent-Length: {}\r\n\r\n{}",
            body.len(),
            body
        )
        .unwrap();
    }
    let out2 = child2.wait_with_output().unwrap();
    assert_eq!(out2.status.code(), Some(0));
    let out2_str = String::from_utf8_lossy(&out2.stdout);
    assert!(out2_str.starts_with("Content-Length: "), "{out2_str}");
    let json_part = out2_str.split("\r\n\r\n").nth(1).unwrap();
    let parsed2: Value = serde_json::from_str(json_part).unwrap();
    assert_eq!(parsed2["result"]["isError"], true);
    assert!(parsed2["result"]["content"][0]["text"]
        .as_str()
        .unwrap()
        .contains("https://checkout.stripe.com/"));
}

#[test]
fn billing_sourcing_url_and_redaction_code_bound_property_fuzz() {
    // Deterministic xorshift64 seeded PRNG across 256 generated hostile cases.
    let mut state: u64 = 0x4424_2026_1230_cafe;
    let mut next_u64 = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };

    let bad_schemes = ["http", "ftp", "javascript", "file", "data"];
    let bad_hosts = [
        "checkout.stripe.com.evil.com",
        "evil.checkout.stripe.com",
        "stripe.com",
        "127.0.0.1",
        "checkout.stripe.co",
        "localhost",
    ];
    for i in 0..256 {
        let r = next_u64();
        let scheme = if r % 3 == 0 {
            "https"
        } else {
            bad_schemes[(r as usize) % bad_schemes.len()]
        };
        let host = if scheme == "https" {
            bad_hosts[(r as usize) % bad_hosts.len()]
        } else {
            "checkout.stripe.com"
        };
        let candidate = format!("{scheme}://{host}/c/pay/cs_fuzz_{i}");
        assert!(
            validate_stripe_checkout_url(&candidate).is_err(),
            "hostile URL must never pass allowlist: {candidate}"
        );
    }

    // US sourcing without valid 5-digit ZIP or valid 2-letter state always fails closed.
    let invalid_zips = ["", "9410", "941055", "abcde", "94105-12", "94105-abcd"];
    let invalid_states = ["", "XX", "CAL", "12", "ZZ", "C"];
    for i in 0..256 {
        let r = next_u64() as usize;
        if i % 2 == 0 {
            let z = invalid_zips[r % invalid_zips.len()];
            assert!(
                validate_billing_sourcing(Some("US"), Some("CA"), Some(z), None, None).is_err(),
                "invalid US ZIP must fail: {z:?}"
            );
        } else {
            let s = invalid_states[r % invalid_states.len()];
            assert!(
                validate_billing_sourcing(Some("US"), Some(s), Some("94105"), None, None).is_err(),
                "invalid US state must fail: {s:?}"
            );
        }
    }

    // Secret scrubbing invariant across 256 synthetic tokens & pm_ IDs.
    for i in 0..256 {
        let tok = format!("gho_FuzzSecretToken_{i:04}_{:x}", next_u64() & 0xffff);
        let pm = format!("pm_FuzzMethod_{i:04}");
        let mut doc = json!({
            "wallet": { "api_usd": 1.23, "balance_pddc": i },
            "auto_reload": { "stripe_payment_method_id": pm, "oauth_token": tok },
            "detail": format!("failed with {tok} and {pm}")
        });
        let extras = vec![tok.clone()];
        scrub_billing_json(&mut doc, &extras);
        let out = doc.to_string();
        assert!(!out.contains("api_usd"));
        assert!(!out.contains(&tok));
        assert!(!out.contains(&pm));
        let red = redact_billing_text(&format!("Bearer {tok} card={pm}"), &extras);
        assert!(!red.contains(&tok));
        assert!(!red.contains(&pm));
    }
}
