use super::{before_checked, seat, FakeCloud, TableFixture};
use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::sync::{Arc, Mutex};

#[test]
fn cooling_pin_survives_sign_in_and_newer_quota_clears_the_mark() {
    let account = Arc::new(Mutex::new(seat(
        "cooling-seat",
        json!({
            "provider": "agy", "state": "cooling", "last_refresh_error": "agy_oauth_invalid_grant",
            "last_refresh_at": "2026-12-12T10:00:00Z", "quota_as_of": "2026-12-12T11:45:00Z"
        }),
    )));
    let served = Arc::clone(&account);
    let fx = TableFixture::with_cloud(FakeCloud::start(move |req, _| {
        assert_eq!(req.path, "/v1/accounts?refresh=true");
        (200, json!({ "accounts": [*served.lock().unwrap()] }))
    }));
    let path = Path::new(&fx.env["PDD_STATE_DIR"]).join("accounts-state.json");
    fs::write(
        &path,
        json!({
            "enrolled": true, "providers": ["agy"],
            "active": { "agy": {
                "account_id": "cooling-seat", "state": "cooling",
                "auto_rotate": false, "pinned_while_cooling": true
            }},
            "reauth": { "cooling-seat": { "marked_at": "2026-12-12T11:30:00Z" } }
        })
        .to_string(),
    )
    .unwrap();
    let saved = || serde_json::from_slice::<Value>(&fs::read(&path).unwrap()).unwrap();

    let rejected = fx.invoke(&["accounts"], &[]);
    assert!(
        rejected.lines().map(before_checked).any(|line| {
            line.trim_start().starts_with("cooling-seat") && line.ends_with("sign in")
        }),
        "{rejected}"
    );
    let while_rejected = saved();
    assert_eq!(while_rejected["active"]["agy"]["state"], "reauth_required");
    assert_eq!(
        while_rejected["active"]["agy"]["pinned_while_cooling"],
        true
    );
    assert!(while_rejected["reauth"].get("cooling-seat").is_some());

    account.lock().unwrap()["last_refresh_error"] = Value::Null;
    let recovered = fx.invoke(&["accounts"], &[]);
    assert!(
        recovered
            .lines()
            .map(before_checked)
            .any(|line| { line.starts_with("* cooling-seat") && line.ends_with("cooling") }),
        "{recovered}"
    );
    let after_recovery = saved();
    assert_eq!(
        after_recovery["active"]["agy"]["pinned_while_cooling"],
        true
    );
    assert_eq!(after_recovery["active"]["agy"]["state"], "cooling");
    assert!(after_recovery["reauth"].get("cooling-seat").is_none());
    fx.assert_only_refresh_gets(2);
}
