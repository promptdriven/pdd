// `pdd accounts policy --all --reset-credits MODE` and
// `pdd accounts policy LABEL --free-credits-until WHEN`, against a local fake Cloud.
// Expected values come from user_stories/accounts-policy-switches.md and the accounts prompt.

use super::extra_credits_policy_why::{base_env, spawn_mock_cloud, RecordedReq};
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsCliResult};
use pdd_accounts::cli::{AccountsOptionValue, AccountsOptionValue::Flag};
use pdd_accounts::core::types::{now_epoch_ms, parse_iso_to_epoch_ms};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::sync::{Arc, Mutex};
use tempfile::{tempdir, TempDir};

const HOUR_MS: i64 = 3_600_000;
const DAY_MS: i64 = 24 * HOUR_MS;
const UNSUPPORTED: &str =
    "This PDD Cloud does not support --free-credits-until yet. The free credits end was not saved.";
const NOT_CONFIRMED: &str = "PDD Cloud did not confirm the free credits end.";
const USAGE_ALL: &str = "--all works only with --reset-credits auto|expiring|manual and --json.";
const USAGE_TARGET: &str = "Specify either LABEL or --all on pdd accounts policy, not both.";

struct Cloud {
    dir: TempDir,
    env: BTreeMap<String, String>,
    recorded: Arc<Mutex<Vec<RecordedReq>>>,
}

impl Cloud {
    fn start(handler: impl Fn(&str, &str, &Value) -> (u16, Value) + Send + Sync + 'static) -> Self {
        let dir = tempdir().unwrap();
        fs::create_dir_all(dir.path().join("home")).unwrap();
        fs::create_dir_all(dir.path().join("repo")).unwrap();
        let (url, recorded) = spawn_mock_cloud(handler);
        let env = base_env(&dir.path().join("home"), &url);
        Self { dir, env, recorded }
    }

    fn policy(&self, operands: &[&str], options: &[(&str, &str)]) -> AccountsCliResult {
        let options: BTreeMap<String, AccountsOptionValue> = options
            .iter()
            .map(|(key, value)| {
                let value = match *value {
                    "" => Flag(true),
                    text => AccountsOptionValue::Text(text.to_string()),
                };
                (key.to_string(), value)
            })
            .collect();
        let operands: Vec<String> = operands.iter().map(|s| s.to_string()).collect();
        run_accounts_cli(&AccountsCliInput {
            command_id: "accounts.policy",
            operands: &operands,
            options: &options,
            cwd: &self.dir.path().join("repo"),
            env: &self.env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stdin_text: None,
        })
    }

    /// `METHOD path` and the body of each request, in order.
    fn requests(&self) -> Vec<(String, Value)> {
        let recorded = self.recorded.lock().unwrap();
        recorded
            .iter()
            .map(|r| (format!("{} {}", r.method, r.path), r.body.clone()))
            .collect()
    }

    fn patches(&self) -> Vec<(String, Value)> {
        let mut requests = self.requests();
        requests.retain(|(line, _)| line.starts_with("PATCH "));
        requests
    }
}

fn seat(id: &str, label: &str, provider: &str) -> Value {
    json!({
        "account_id": id,
        "label": label,
        "provider": provider,
        "state": "ready",
        "is_owner": true,
        "reset_credits_mode": "manual",
        "paid_credits_policy": {"enabled": false, "allow_shared_overage": false,
            "free_until": null},
    })
}

fn borrowed(id: &str, label: &str, owner: Option<&str>) -> Value {
    let mut seat = seat(id, label, "codex");
    seat["is_owner"] = json!(false);
    if let Some(owner) = owner {
        seat["owner_login"] = json!(owner);
    }
    seat
}

fn is_list(method: &str, path: &str) -> bool {
    method == "GET" && path.starts_with("/v1/accounts")
}

/// Replies like Cloud: the full seat summary with the changed policy.
fn saved(seats: &[Value], path: &str, body: &Value) -> (u16, Value) {
    let Some(mut account) = seats
        .iter()
        .find(|s| {
            path == format!(
                "/v1/accounts/{}/policy",
                s["account_id"].as_str().unwrap_or("")
            )
        })
        .cloned()
    else {
        return (404, json!({ "error": "not_found" }));
    };
    if let Some(mode) = body.get("reset_credits_mode") {
        account["reset_credits_mode"] = mode.clone();
    }
    if let Some(paid) = body.get("paid_credits_policy").and_then(Value::as_object) {
        for (key, value) in paid {
            account["paid_credits_policy"][key] = value.clone();
        }
    }
    (200, json!({ "account": account }))
}

fn healthy(seats: Vec<Value>) -> Cloud {
    Cloud::start(move |method, path, body| match (method, path) {
        (m, p) if is_list(m, p) => (200, json!({ "accounts": seats })),
        ("PATCH", path) => saved(&seats, path, body),
        _ => (404, json!({ "error": "not_found" })),
    })
}

fn maya_seats() -> Vec<Value> {
    let mut revoked = seat("acc_old", "maya-old", "codex");
    revoked["revoked"] = json!(true);
    vec![
        seat("acc_work", "maya-work", "codex"),
        borrowed("acc_team", "team-seat", Some("owner-b")),
        seat("acc_claude", "maya-claude", "claude"),
        revoked,
        seat("acc_home", "maya-home", "codex"),
    ]
}

#[test]
fn all_sets_every_owned_codex_seat_and_names_the_borrowed_one() {
    for (typed, mode) in [
        ("auto", "auto"),
        ("expiring", "expiring_only"),
        ("manual", "manual"),
    ] {
        let cloud = healthy(maya_seats());
        let result = cloud.policy(&[], &[("--all", ""), ("--reset-credits", typed)]);
        assert_eq!(
            result.message(),
            format!(
                "\"maya-work\": reset credits mode {mode}\n\
                 \"team-seat\": skipped, owned by owner-b\n\
                 \"maya-home\": reset credits mode {mode}\n\
                 Set 2 of 2 owned Codex accounts to {mode}. Skipped 1 shared account."
            )
        );
        assert_eq!(result.exit_code(), 0);
        // Only the list and one policy request for each owned seat: no saved reset is used.
        let body = json!({ "reset_credits_mode": mode });
        let requests = cloud.requests();
        assert_eq!(requests.len(), 3, "{requests:?}");
        assert!(requests[0].0.starts_with("GET /v1/accounts"));
        assert_eq!(
            requests[1..],
            [
                (
                    "PATCH /v1/accounts/acc_work/policy".to_string(),
                    body.clone()
                ),
                ("PATCH /v1/accounts/acc_home/policy".to_string(), body),
            ]
        );
    }
}

#[test]
fn all_reports_a_partial_failure_and_goes_on() {
    let seats = vec![
        seat("acc_home", "maya-home", "codex"),
        seat("acc_quiet", "maya-quiet", "codex"),
        seat("acc_work", "maya-work", "codex"),
        borrowed("acc_team", "team-seat", None),
        borrowed("acc_team2", "team-seat-2", Some("owner-b")),
    ];
    let cloud = Cloud::start(move |method, path, body| match (method, path) {
        (m, p) if is_list(m, p) => (200, json!({ "accounts": seats })),
        ("PATCH", "/v1/accounts/acc_home/policy") => (
            500,
            json!({ "error": "internal_error", "message": "Internal\nerror" }),
        ),
        // Accepted, but the reply does not show the new mode.
        ("PATCH", "/v1/accounts/acc_quiet/policy") => (200, json!({ "account": seats[1] })),
        ("PATCH", path) => saved(&seats, path, body),
        _ => (404, json!({ "error": "not_found" })),
    });

    let result = cloud.policy(&[], &[("--all", ""), ("--reset-credits", "auto")]);
    assert_eq!(result.exit_code(), 1);
    let lines: Vec<&str> = result.message().lines().collect();
    assert_eq!(lines.len(), 6, "{lines:?}");
    assert!(lines[0].starts_with("\"maya-home\": failed, "), "{lines:?}");
    assert!(lines[0].contains("500"), "{lines:?}");
    assert_eq!(
        lines[1],
        "\"maya-quiet\": failed, PDD Cloud did not confirm the mode"
    );
    assert_eq!(lines[2], "\"maya-work\": reset credits mode auto");
    assert_eq!(lines[3], "\"team-seat\": skipped, owned by unknown owner");
    assert_eq!(
        lines[5],
        "Set 1 of 3 owned Codex accounts to auto. 2 failed. Skipped 2 shared accounts."
    );
    assert_eq!(cloud.patches().len(), 3);

    let result = cloud.policy(
        &[],
        &[("--all", ""), ("--reset-credits", "auto"), ("--json", "")],
    );
    assert_eq!(result.exit_code(), 1);
    let report: Value = serde_json::from_str(result.message()).expect("json");
    assert_eq!(report["reset_credits_mode"], "auto");
    assert_eq!(
        [&report["set"], &report["failed"], &report["skipped"]],
        [&json!(1), &json!(2), &json!(2)]
    );
    let rows = report["accounts"].as_array().unwrap();
    assert_eq!(rows[0]["label"], "maya-home");
    assert_eq!(rows[0]["result"], "failed");
    assert!(rows[0]["error"].as_str().unwrap().contains("500"));
    assert_eq!(
        rows[2],
        json!({"account_id": "acc_work", "label": "maya-work", "provider": "codex", "result": "set"})
    );
    assert_eq!(
        rows[3],
        json!({"account_id": "acc_team", "label": "team-seat", "provider": "codex",
            "result": "skipped", "owner_login": null})
    );
    assert_eq!(rows[4]["owner_login"], "owner-b");
}

#[test]
fn all_without_an_owned_codex_seat_changes_nothing() {
    let cloud = healthy(vec![
        borrowed("acc_team", "team-seat", Some("owner-b")),
        seat("acc_claude", "maya-claude", "claude"),
    ]);
    let result = cloud.policy(&[], &[("--all", ""), ("--reset-credits", "auto")]);
    assert_eq!(result.exit_code(), 1);
    assert_eq!(result.message(), "No owned codex Cloud accounts found.");
    assert!(cloud.patches().is_empty());
}

#[test]
fn wrong_use_of_all_is_refused_before_any_request() {
    let cloud = healthy(maya_seats());
    let all = ("--all", "");
    let auto = ("--reset-credits", "auto");
    for (operands, options, message) in [
        (vec!["maya-work"], vec![all, auto], USAGE_TARGET),
        (vec![], vec![auto], USAGE_TARGET),
        (vec![], vec![], USAGE_TARGET),
        (vec![], vec![all], USAGE_ALL),
        (vec![], vec![all, auto, ("--provider", "codex")], USAGE_ALL),
        (
            vec![],
            vec![all, auto, ("--extra-credits", "on")],
            USAGE_ALL,
        ),
        (
            vec![],
            vec![all, auto, ("--shared-extra-credits", "off")],
            USAGE_ALL,
        ),
        (
            vec![],
            vec![all, auto, ("--free-credits-until", "18d")],
            USAGE_ALL,
        ),
    ] {
        let result = cloud.policy(&operands, &options);
        assert_eq!(result.exit_code(), 2, "{options:?}");
        assert_eq!(result.message(), message, "{options:?}");
    }
    for removed in ["--daily-cap", "--balance-floor"] {
        let result = cloud.policy(&[], &[all, auto, (removed, "5")]);
        assert_eq!(result.exit_code(), 2, "{removed}");
        assert!(result.message().contains(removed), "{}", result.message());
    }
    let result = cloud.policy(&[], &[all, ("--reset-credits", "always")]);
    assert_eq!(result.exit_code(), 2);
    assert!(result
        .message()
        .starts_with("Invalid --reset-credits value"));
    assert!(cloud.requests().is_empty(), "{:?}", cloud.requests());
}

#[test]
fn free_credits_until_sends_one_utc_time_and_shows_it() {
    for (when, from_now) in [
        ("18d", 18 * DAY_MS),
        ("36h", 36 * HOUR_MS),
        ("2mo", 60 * DAY_MS),
        ("1d6h", 30 * HOUR_MS),
        (" 1MO2D3H ", 32 * DAY_MS + 3 * HOUR_MS),
    ] {
        let cloud = healthy(maya_seats());
        let before = now_epoch_ms();
        let result = cloud.policy(&["maya-work"], &[("--free-credits-until", when)]);
        let after = now_epoch_ms();
        assert_eq!(result.exit_code(), 0, "{when}: {}", result.message());

        let patches = cloud.patches();
        assert_eq!(patches.len(), 1);
        assert_eq!(patches[0].0, "PATCH /v1/accounts/acc_work/policy");
        let sent = patches[0].1["paid_credits_policy"]["free_until"]
            .as_str()
            .unwrap()
            .to_string();
        assert_eq!(
            patches[0].1,
            json!({ "paid_credits_policy": { "free_until": sent } })
        );
        assert!(sent.ends_with('Z'), "{sent}");
        let sent_ms = parse_iso_to_epoch_ms(&sent).unwrap();
        assert!(
            (before + from_now - 1000..=after + from_now).contains(&sent_ms),
            "{when}: {sent}"
        );
        assert!(
            result.message().contains("Free credits end:      ")
                && result.message().contains("left)")
                && !result.message().contains(&sent),
            "{}",
            result.message()
        );
    }

    for (when, sent) in [
        ("2099-01-02T03:04:05Z", "2099-01-02T03:04:05.000Z"),
        ("2099-01-02T03:04:05+02:00", "2099-01-02T01:04:05.000Z"),
        ("2099-01-02T03:04:05+0200", "2099-01-02T01:04:05.000Z"),
        ("2099-01-02T03:04Z", "2099-01-02T03:04:00.000Z"),
        ("2099-01-02T03:04+02:00", "2099-01-02T01:04:00.000Z"),
        ("2099-01-02T03:04-0130", "2099-01-02T04:34:00.000Z"),
        ("2099-01-02T03:04", "2099-01-02T03:04:00.000Z"),
        ("2099-01-02", "2099-01-02T00:00:00.000Z"),
        ("9999-12-31T23:59:59Z", "9999-12-31T23:59:59.000Z"),
    ] {
        let cloud = healthy(maya_seats());
        let result = cloud.policy(&["maya-work"], &[("--free-credits-until", when)]);
        assert_eq!(result.exit_code(), 0, "{when}: {}", result.message());
        assert_eq!(
            cloud.patches()[0].1["paid_credits_policy"]["free_until"],
            sent,
            "{when}"
        );
    }
}

#[test]
fn free_credits_off_sends_null_and_removes_the_line() {
    let mut set = seat("acc_work", "maya-work", "codex");
    set["paid_credits_policy"]["free_until"] = json!("2099-01-01T12:00:00Z");
    let cloud = healthy(vec![set]);

    let shown = cloud.policy(&["maya-work"], &[]);
    assert_eq!(shown.exit_code(), 0);
    assert!(
        shown.message().contains("  Free credits end:      ")
            && shown.message().contains("2099 at ")
            && shown.message().contains("left)"),
        "{}",
        shown.message()
    );
    let as_json = cloud.policy(&["maya-work"], &[("--json", "")]);
    let shown: Value = serde_json::from_str(as_json.message()).unwrap();
    assert_eq!(shown["policy"]["free_until"], "2099-01-01T12:00:00Z");
    assert!(cloud.patches().is_empty());

    let result = cloud.policy(&["maya-work"], &[("--free-credits-until", "off")]);
    assert_eq!(result.exit_code(), 0, "{}", result.message());
    assert!(!result.message().contains("Free credits end"));
    assert_eq!(
        cloud.patches()[0].1,
        json!({ "paid_credits_policy": { "free_until": null } })
    );

    let unset = healthy(maya_seats());
    let shown = unset.policy(&["maya-work"], &[]);
    assert!(!shown.message().contains("Free credits end"));
    let as_json = unset.policy(&["maya-work"], &[("--json", "")]);
    let shown: Value = serde_json::from_str(as_json.message()).unwrap();
    assert_eq!(shown["policy"]["free_until"], Value::Null);
}

#[test]
fn a_past_or_unreadable_time_is_refused_before_any_request() {
    let cloud = healthy(maya_seats());
    for when in ["2020-01-01", "2020-01-01T00:00:00Z", "0d", "0mo0d0h"] {
        let result = cloud.policy(&["maya-work"], &[("--free-credits-until", when)]);
        assert_eq!(result.exit_code(), 2, "{when}");
        assert_eq!(
            result.message(),
            format!(
                "Invalid --free-credits-until value \"{when}\": the time must be in the future."
            )
        );
    }
    for when in [
        "soon",
        "18",
        "18m",
        "18 days",
        "6h1d",
        "1d1d",
        "-3d",
        "1.5d",
        "d",
        "99999999999999999999d",
        "999999999999d",
        // After the year 9999.
        "3000000d",
        "99999999d",
        "2099-13-01",
        "2099-01-02 03:04",
        "2099-01-02T03",
        "2099-01-02T03:04+",
        "tomorrow",
    ] {
        let result = cloud.policy(&["maya-work"], &[("--free-credits-until", when)]);
        assert_eq!(result.exit_code(), 2, "{when}");
        assert_eq!(
            result.message(),
            format!(
                "Invalid --free-credits-until value \"{when}\": use a time such as 18d, 36h, \
                 2mo or 1d6h, an ISO date, or off."
            )
        );
    }
    assert!(cloud.requests().is_empty(), "{:?}", cloud.requests());
}

#[test]
fn free_credits_until_is_for_codex_only() {
    let cloud = healthy(maya_seats());
    let result = cloud.policy(&["maya-claude"], &[("--free-credits-until", "18d")]);
    assert_eq!(result.exit_code(), 2);
    assert_eq!(
        result.message(),
        "--free-credits-until works only for Codex accounts."
    );
    assert!(cloud.patches().is_empty());
}

#[test]
fn an_older_cloud_never_looks_like_a_success() {
    // It accepts the request and drops the field.
    let without_field = |mut seat: Value| {
        seat["paid_credits_policy"]
            .as_object_mut()
            .unwrap()
            .remove("free_until");
        seat
    };
    let old = without_field(seat("acc_work", "maya-work", "codex"));
    let cloud = {
        let old = old.clone();
        Cloud::start(move |method, path, _| match method {
            "PATCH" => (200, json!({ "account": old })),
            _ if is_list(method, path) => (200, json!({ "accounts": [old] })),
            _ => (404, json!({ "error": "not_found" })),
        })
    };
    for when in ["18d", "off"] {
        for json_flag in [vec![], vec![("--json", "")]] {
            let mut options = vec![("--free-credits-until", when)];
            options.extend(json_flag);
            let result = cloud.policy(&["maya-work"], &options);
            assert_eq!(result.exit_code(), 1, "{options:?}");
            assert_eq!(result.message(), UNSUPPORTED, "{options:?}");
        }
    }
    // It refuses the unknown field.
    for refusal in [
        (
            422,
            json!({ "detail": [{ "type": "extra_forbidden",
                "loc": ["body", "paid_credits_policy", "free_until"],
                "msg": "Extra inputs are not permitted" }] }),
        ),
        (
            400,
            json!({ "detail": { "error": "invalid_request",
                "message": "Unknown paid_credits_policy fields: free_until" } }),
        ),
    ] {
        let old = old.clone();
        let cloud = Cloud::start(move |method, path, _| match method {
            "PATCH" => refusal.clone(),
            _ if is_list(method, path) => (200, json!({ "accounts": [old] })),
            _ => (404, json!({ "error": "not_found" })),
        });
        let result = cloud.policy(&["maya-work"], &[("--free-credits-until", "18d")]);
        assert_eq!(result.exit_code(), 1);
        assert_eq!(result.message(), UNSUPPORTED);
        // One refused request saves nothing.
        let result = cloud.policy(
            &["maya-work"],
            &[
                ("--free-credits-until", "18d"),
                ("--shared-extra-credits", "on"),
            ],
        );
        assert_eq!(result.exit_code(), 1);
        assert_eq!(
            result.message(),
            format!("{UNSUPPORTED} The other settings were not saved either.")
        );
    }
}

/// `free_until` in the reply: missing, or this value.
fn reply_with(free_until: Option<Value>, applies_others: bool) -> Cloud {
    let work = seat("acc_work", "maya-work", "codex");
    Cloud::start(move |method, path, body| {
        if is_list(method, path) {
            return (200, json!({ "accounts": [work] }));
        }
        let seats = [work.clone()];
        let nothing = json!({});
        let (status, mut reply) = saved(&seats, path, if applies_others { body } else { &nothing });
        let paid = reply["account"]["paid_credits_policy"]
            .as_object_mut()
            .unwrap();
        match &free_until {
            Some(value) => paid.insert("free_until".to_string(), value.clone()),
            None => paid.remove("free_until"),
        };
        (status, reply)
    })
}

#[test]
fn the_other_settings_count_as_saved_only_when_the_reply_shows_them() {
    let others = [
        ("--free-credits-until", "2099-01-01T00:00:00Z"),
        ("--shared-extra-credits", "on"),
        ("--extra-credits", "on"),
        ("--reset-credits", "expiring"),
    ];
    for (free_until, problem) in [
        (None, UNSUPPORTED),
        (Some(json!("2098-01-01T00:00:00Z")), NOT_CONFIRMED),
    ] {
        for (applies_others, rest) in [
            (true, "The other settings were saved."),
            (
                false,
                "PDD Cloud did not confirm the other settings either.",
            ),
        ] {
            let cloud = reply_with(free_until.clone(), applies_others);
            let result = cloud.policy(&["maya-work"], &others);
            assert_eq!(result.exit_code(), 1);
            assert_eq!(result.message(), format!("{problem} {rest}"));
        }
    }
}

#[test]
fn one_other_setting_that_the_reply_does_not_show_is_enough_for_doubt() {
    for missing in [
        "/account/reset_credits_mode",
        "/account/paid_credits_policy/allow_shared_overage",
        "/account/paid_credits_policy/enabled",
    ] {
        let work = seat("acc_work", "maya-work", "codex");
        let cloud = Cloud::start(move |method, path, body| {
            if is_list(method, path) {
                return (200, json!({ "accounts": [work] }));
            }
            let (status, mut reply) = saved(std::slice::from_ref(&work), path, body);
            *reply.pointer_mut(missing).unwrap() = work
                .pointer(missing.trim_start_matches("/account"))
                .unwrap()
                .clone();
            reply["account"]["paid_credits_policy"]["free_until"] = Value::Null;
            (status, reply)
        });
        let result = cloud.policy(
            &["maya-work"],
            &[
                ("--free-credits-until", "18d"),
                ("--shared-extra-credits", "on"),
                ("--extra-credits", "on"),
                ("--reset-credits", "expiring"),
            ],
        );
        assert_eq!(result.exit_code(), 1, "{missing}");
        assert_eq!(
            result.message(),
            format!("{NOT_CONFIRMED} PDD Cloud did not confirm the other settings either."),
            "{missing}"
        );
    }
}

#[test]
fn a_time_counts_as_saved_only_when_the_reply_has_the_same_one() {
    for (when, reply) in [
        ("2099-01-01T00:00:00Z", json!("2098-01-01T00:00:00Z")),
        ("2099-01-01T00:00:00Z", Value::Null),
        ("2099-01-01T00:00:00Z", json!("soon")),
        ("off", json!("2099-01-01T00:00:00Z")),
        ("off", json!("soon")),
    ] {
        let cloud = reply_with(Some(reply.clone()), true);
        let result = cloud.policy(&["maya-work"], &[("--free-credits-until", when)]);
        assert_eq!(result.exit_code(), 1, "{when} and {reply}");
        assert_eq!(result.message(), NOT_CONFIRMED, "{when} and {reply}");
    }
    // The same moment in another zone is the same time.
    let cloud = reply_with(Some(json!("2099-01-01T02:00:00+02:00")), true);
    let result = cloud.policy(
        &["maya-work"],
        &[("--free-credits-until", "2099-01-01T00:00:00Z")],
    );
    assert_eq!(result.exit_code(), 0, "{}", result.message());
}

#[test]
fn another_refusal_keeps_the_words_of_the_server() {
    let work = seat("acc_work", "maya-work", "codex");
    let cloud = Cloud::start(move |method, path, _| match method {
        "PATCH" => (
            422,
            json!({ "detail": { "error": "invalid_request",
                "message": "free_until is too far away" } }),
        ),
        _ if is_list(method, path) => (200, json!({ "accounts": [work] })),
        _ => (404, json!({ "error": "not_found" })),
    });
    let result = cloud.policy(&["maya-work"], &[("--free-credits-until", "18d")]);
    assert_eq!(result.exit_code(), 1);
    assert!(
        result.message().contains("free_until is too far away"),
        "{}",
        result.message()
    );
    assert!(!result.message().contains("does not support"));
}
