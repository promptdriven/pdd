use base64::{engine::general_purpose::STANDARD, Engine};
use pdd_accounts::cli::agy_auth::decode_agy_bundle;
use serde_json::json;

#[test]
fn agy_enrollment_accepts_only_consumer_bundles_with_nonempty_refresh() {
    for method in [
        json!("consumer"),
        json!(""),
        json!("enterprise"),
        json!(null),
        json!(1),
    ] {
        for refresh in [
            json!("refresh-fixture-123"),
            json!(""),
            json!(" \t"),
            json!(null),
            json!(1),
        ] {
            let payload = json!({
                "auth_method": method,
                "id_token_email": "probe@example.invalid",
                "token": { "refresh_token": refresh },
            });
            let json = payload.to_string();
            let accepted = method == "consumer" && refresh == "refresh-fixture-123";
            let keychain = format!("go-keyring-base64:{}", STANDARD.encode(&json));
            for input in [json.as_bytes(), keychain.as_bytes()] {
                let decoded = decode_agy_bundle(input);
                assert_eq!(decoded.is_ok(), accepted);
                if accepted {
                    assert_eq!(decoded.unwrap(), payload);
                }
            }
        }
    }
}
