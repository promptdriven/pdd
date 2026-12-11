//! Permanent regression tests for Fix Wave A (`pdd-infra`):
//! - [P1-1] Malformed URL credential & sensitive query param redaction
//! - [P1-2] Recursive JSON secret registration with depth cap
//! - [P1-15 / R-15] `resolve_package_root` never falls back to `cwd` or `CARGO_MANIFEST_DIR`
//! - Atomic `0o700` private directory creation

use pdd_infra::fs_safe::create_private_dir_atomic;
use pdd_infra::path::{resolve_package_root_from, resolve_package_root_with_fallback};
use pdd_infra::redact::{
    known_secret_values, redact_json_value, redact_secrets, remember_secret,
    remember_secrets_from_json,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::process::Command;
use tempfile::tempdir;

#[test]
fn env_token_storage_flag_is_not_a_secret() {
    const FLAG: &str = "AGY_CLI_FORCE_FILE_TOKEN_STORAGE";
    const CHILD: &str = "PDD_REDACTION_TEST_CHILD";
    if std::env::var_os(CHILD).is_some() {
        assert_eq!(redact_secrets("true", &[]), "true");
        assert_eq!(redact_secrets("true", &["true".into()]), "[redacted]");
        let payload = json!({"is_supported_by_plan": true, "text": "true"});
        let output = serde_json::to_string_pretty(&redact_json_value(&payload, &[])).unwrap();
        assert_eq!(serde_json::from_str::<Value>(&output).unwrap(), payload);
        remember_secret("true");
        assert_eq!(redact_secrets("true", &[]), "[redacted]");
        return;
    }

    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "env_token_storage_flag_is_not_a_secret"])
        .env_clear()
        .env(CHILD, "1")
        .env(FLAG, "true")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );

    for flag in ["true", "false", "0", "1", "yes", "no", "on", "off"] {
        let value = format!(" {} ", flag.to_ascii_uppercase());
        let env = BTreeMap::from([(FLAG.into(), value.clone())]);
        assert!(!known_secret_values(&env, &[]).contains(&value));
    }
}

#[test]
fn redact_json_preserves_types_keys_and_valid_json() {
    let expires_at = "2030-01-09T00:00:00Z";
    let payload = json!({
        "access_token_expires_at": expires_at,
        "token_type": "bearer",
        "id_token_email": "user@example.com",
        "token": "opaque-test-value",
        "key": "opaque-bare-key",
        "password": 123456,
        "ghp_example123456": "nested-val",
        "items": [true, false, 1, 0, null, {
            "message": "Bearer opaque-bearer",
            "jwt": "eyJheader.eyJpayload.signature",
            "openai": "sk-example123456789",
            "github": "ghp_example123456789",
            "extra": "before test\"extra\nvalue after"
        }],
        "token_count": 17,
        "secret_null": null,
    });

    let output =
        serde_json::to_string_pretty(&redact_json_value(&payload, &["test\"extra\nvalue".into()]))
            .unwrap();
    assert_eq!(
        serde_json::from_str::<Value>(&output).unwrap(),
        json!({
            "access_token_expires_at": "[redacted]",
            "token_type": "bearer",
            "id_token_email": "user@example.com",
            "token": "[redacted]",
            "key": "[redacted]",
            "password": "[redacted]",
            "[redacted]": "nested-val",
            "items": [true, false, 1, 0, null, {
                "message": "[redacted]",
                "jwt": "[redacted]",
                "openai": "[redacted]",
                "github": "[redacted]",
                "extra": "before [redacted] after"
            }],
            "token_count": 17,
            "secret_null": null,
        })
    );
}

#[test]
fn p1_1_malformed_url_credentials_and_query_params_are_redacted() {
    let diag = "failed connecting to https://alice:malformedpass456@badhost:badport/v1/lease";
    let redacted = redact_secrets(diag, &[]);
    assert!(
        !redacted.contains("malformedpass456"),
        "password leaked in malformed URL: {redacted}"
    );
    assert_eq!(
        redacted,
        "failed connecting to https://[redacted]@badhost:badport/v1/lease"
    );

    let empty_user = redact_secrets("https://:onlypass789@badhost:99999/v1/ping", &[]);
    assert!(!empty_user.contains("onlypass789"), "leaked: {empty_user}");
    assert_eq!(empty_user, "https://[redacted]@badhost:99999/v1/ping");

    let at_in_pass = redact_secrets("https://alice:p@ssword123@badhost:badport/v1/lease", &[]);
    assert!(!at_in_pass.contains("p@ssword123"), "leaked: {at_in_pass}");
    assert_eq!(at_in_pass, "https://[redacted]@badhost:badport/v1/lease");

    let malformed_with_query = redact_secrets(
        "http://bob:secretpass@badhost:badport/path?access_token=topsecret999&safe=ok&sig=sigval123#frag",
        &[],
    );
    assert!(
        !malformed_with_query.contains("secretpass")
            && !malformed_with_query.contains("topsecret999")
            && !malformed_with_query.contains("sigval123"),
        "leaked secret in malformed query URL: {malformed_with_query}"
    );
    assert_eq!(
        malformed_with_query,
        "http://[redacted]@badhost:badport/path?access_token=[redacted]&safe=ok&sig=[redacted]#frag"
    );

    // Email in path without authority credentials must not corrupt the path.
    let path_email = redact_secrets("https://badhost:badport/users/bob@example.com", &[]);
    assert_eq!(path_email, "https://badhost:badport/users/bob@example.com");
}

#[test]
fn p1_2_remember_secrets_from_json_walks_nested_objects_and_arrays_with_depth_cap() {
    let payload = json!({
        "detail": {
            "provider": "codex",
            "nested_token": "UNPREFIXED_NESTED_SECRET_XYZ_P1_2",
            "credential": {
                "api_key": "UNPREFIXED_DEEP_KEY_ABC_P1_2"
            }
        },
        "leases": [
            {
                "lease_id": "lse_1",
                "gateway_secret": "UNPREFIXED_ARRAY_SECRET_999_P1_2"
            }
        ]
    });
    remember_secrets_from_json(&payload);

    let msg = "upstream failed with UNPREFIXED_NESTED_SECRET_XYZ_P1_2, UNPREFIXED_DEEP_KEY_ABC_P1_2, UNPREFIXED_ARRAY_SECRET_999_P1_2 for codex";
    let redacted = redact_secrets(msg, &[]);
    assert!(!redacted.contains("UNPREFIXED_NESTED_SECRET_XYZ_P1_2"));
    assert!(!redacted.contains("UNPREFIXED_DEEP_KEY_ABC_P1_2"));
    assert!(!redacted.contains("UNPREFIXED_ARRAY_SECRET_999_P1_2"));
    assert!(
        redacted.contains("for codex"),
        "non-secret metadata must not be redacted: {redacted}"
    );

    // Deeply nested JSON (> 16 levels) must terminate safely without overflow.
    let mut deep = json!({ "token": "BEYOND_DEPTH_CAP_TOKEN_P1_2" });
    for _ in 0..40 {
        deep = json!({ "wrap": deep });
    }
    remember_secrets_from_json(&deep);
}

#[test]
fn p1_15_resolve_package_root_never_falls_back_to_cwd_or_manifest_dir() {
    let tmp = tempdir().unwrap();
    let bin_dir = tmp.path().join("standalone/bin");
    let fake_exe = bin_dir.join("pdd");
    let home = tmp.path().join("home");
    let unrelated_cwd = tmp.path().join("cwd-with-skills");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::write(&fake_exe, b"\x7fELF").unwrap();
    fs::create_dir_all(unrelated_cwd.join("skills/pdd")).unwrap();
    fs::write(unrelated_cwd.join("skills/pdd/SKILL.md"), "# cwd skill\n").unwrap();
    fs::create_dir_all(&home).unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());

    // 1. No skills adjacent to exe or in HOME -> resolve_package_root_from returns None,
    // fallback resolves to ~/.agents (never cwd and never CARGO_MANIFEST_DIR).
    assert_eq!(resolve_package_root_from(Some(&fake_exe), &env), None);
    let fallback = resolve_package_root_with_fallback(Some(&fake_exe), &env);
    assert_eq!(fallback, home.join(".agents"));
    assert_ne!(fallback, unrelated_cwd);
    assert!(
        !fallback.to_string_lossy().contains("pdd-infra"),
        "must never leak compile-time CARGO_MANIFEST_DIR: {}",
        fallback.display()
    );

    // 1b. Installed in ~/.gemini/skills/pdd -> resolves ~/.gemini
    fs::create_dir_all(home.join(".gemini/skills/pdd")).unwrap();
    fs::write(home.join(".gemini/skills/pdd/SKILL.md"), "# gemini\n").unwrap();
    assert_eq!(
        resolve_package_root_from(Some(&fake_exe), &env),
        Some(home.join(".gemini"))
    );

    // 2. Installed in ~/.claude/skills/pdd -> resolves ~/.claude (precedence over ~/.gemini)
    fs::create_dir_all(home.join(".claude/skills/pdd")).unwrap();
    fs::write(home.join(".claude/skills/pdd/SKILL.md"), "# claude\n").unwrap();
    assert_eq!(
        resolve_package_root_from(Some(&fake_exe), &env),
        Some(home.join(".claude"))
    );

    // 3. Installed in ~/.agents/skills/pdd -> takes precedence over ~/.claude
    fs::create_dir_all(home.join(".agents/skills/pdd")).unwrap();
    fs::write(home.join(".agents/skills/pdd/SKILL.md"), "# agents\n").unwrap();
    assert_eq!(
        resolve_package_root_from(Some(&fake_exe), &env),
        Some(home.join(".agents"))
    );

    // 4. Next-to-binary skills/pdd takes precedence over user home installs
    fs::create_dir_all(bin_dir.join("skills/pdd")).unwrap();
    fs::write(bin_dir.join("skills/pdd/SKILL.md"), "# bin skill\n").unwrap();
    let expected_bin = fs::canonicalize(&bin_dir).unwrap();
    assert_eq!(
        resolve_package_root_from(Some(&fake_exe), &env),
        Some(expected_bin)
    );
}

#[test]
fn atomic_private_dir_is_private_and_idempotent() {
    let tmp = tempdir().unwrap();
    let private_dir = tmp.path().join("priv-atomic");
    create_private_dir_atomic(&private_dir, false).unwrap();
    assert!(private_dir.is_dir());

    // Re-creating must stay safe on every platform: the second non-recursive
    // create reports AlreadyExists (callers decide whether that is contention or
    // an error) and a recursive create is a no-op.
    let second = create_private_dir_atomic(&private_dir, false);
    assert!(
        matches!(&second, Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists),
        "unexpected second create: {second:?}"
    );
    create_private_dir_atomic(&private_dir, true).unwrap();

    // 0o700 bits are Unix-only: Windows ignores the mode (fs_safe.rs sets it under cfg(unix)).
    #[cfg(unix)]
    {
        let mode = fs::metadata(&private_dir).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700);
    }
}
