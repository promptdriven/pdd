//! Credentials replacement and legacy fallback against the loopback Cloud.

#[path = "support/js_accounts_fixture.rs"]
pub mod js_accounts_fixture;

use js_accounts_fixture::{claude_seat, write_json, FakeCloud, Sandbox};
use pdd_accounts::cloud::state::{mark_local_account_reauth_required, read_cloud_accounts_state};
use pdd_accounts::wrappers::claude::shared_claude_runtime_dir;
use serde_json::json;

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

#[cfg(unix)]
#[test]
fn replace_add_copies_sanitized_email_before_login_across_all_providers() {
    use std::fs;
    const TOKEN_PATH: &str = ".gemini/antigravity-cli/antigravity-oauth-token";

    let seats = vec![
        json!({
            "account_id": "acc_codex",
            "label": "maya-work",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "\u{001b}[31mMaya@Example.COM\u{001b}[0m\n",
        }),
        json!({
            "account_id": "acc_claude",
            "label": "maya-claude",
            "provider": "claude",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "maya-claude@example.com",
        }),
        json!({
            "account_id": "acc_agy",
            "label": "maya-agy",
            "provider": "agy",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "maya-agy@example.com",
        }),
    ];
    let cloud = FakeCloud::start(seats);
    let mut sb = Sandbox::new(&cloud);
    sb.env.remove("CI");
    sb.env.remove("WAYLAND_DISPLAY");

    let clip_file = sb.root.join("clipboard.txt");
    let seen_file = sb.root.join("seen_during_login.txt");

    #[cfg(target_os = "macos")]
    let clip_bin = "pbcopy";
    #[cfg(not(target_os = "macos"))]
    let clip_bin = "xclip";

    sb.bin(
        clip_bin,
        &format!(
            "#!/bin/sh\nIFS= read -r line; printf '%s' \"$line\" > '{}'\n",
            clip_file.display()
        ),
    );

    let fake_codex = sb.bin(
        "fake-codex",
        &format!(
            r#"#!/bin/sh
if [ "$1" = "login" ]; then
  if [ -f '{clip}' ]; then
    cp '{clip}' '{seen}'
  fi
  cat > "$CODEX_HOME/auth.json" <<'EOF'
{{"tokens":{{"access_token":"syn-access","refresh_token":"syn-refresh","id_token":"syn-id","account_id":"subj-1"}}}}
EOF
  exit 0
fi
exit 0
"#,
            clip = clip_file.display(),
            seen = seen_file.display(),
        ),
    );
    let claude_token = format!("sk-ant-oat01-{}Zz9988", "A1b2C3d4_E5f6-G7h8".repeat(5));
    let fake_claude = sb.bin(
        "fake-claude",
        &format!(
            r#"#!/bin/sh
if [ -f '{clip}' ]; then
  cp '{clip}' '{seen}'
fi
printf '%s\n' '{token}'
"#,
            clip = clip_file.display(),
            seen = seen_file.display(),
            token = claude_token,
        ),
    );
    let fake_agy = sb.bin(
        "fake-agy",
        &format!(
            r#"#!/bin/sh
if [ -f '{clip}' ]; then
  cp '{clip}' '{seen}'
fi
mkdir -p "$HOME/.gemini/antigravity-cli"
printf '%s\n' '{{"auth_method":"consumer","token":{{"refresh_token":"syn-agy-refresh"}}}}' > "$HOME/{token_path}"
"#,
            clip = clip_file.display(),
            seen = seen_file.display(),
            token_path = TOKEN_PATH,
        ),
    );

    sb.env
        .insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());
    sb.env
        .insert("PDD_CLAUDE_BIN".into(), fake_claude.display().to_string());
    sb.env
        .insert("PDD_AGY_BIN".into(), fake_agy.display().to_string());

    for (provider, label, expected_email) in [
        ("codex", "maya-work", "maya@example.com"),
        ("claude", "maya-claude", "maya-claude@example.com"),
        ("agy", "maya-agy", "maya-agy@example.com"),
    ] {
        let _ = fs::remove_file(&clip_file);
        let _ = fs::remove_file(&seen_file);
        let before_gets = cloud
            .requests()
            .into_iter()
            .filter(|r| r.method == "GET" && r.path == "/v1/accounts")
            .count();

        let (code, msg) = sb.cli_tty(
            "accounts.add",
            &[],
            &[
                ("--provider", provider),
                ("--label", label),
                ("--replace", ""),
            ],
            true,
            None,
        );
        assert_eq!(code, 0, "{provider} replace failed: {msg}");
        assert_eq!(
            fs::read_to_string(&seen_file).unwrap_or_default(),
            expected_email,
            "{provider} should copy sanitized email BEFORE provider login starts"
        );
        let after_gets = cloud
            .requests()
            .into_iter()
            .filter(|r| r.method == "GET" && r.path == "/v1/accounts")
            .count();
        assert_eq!(
            after_gets - before_gets,
            1,
            "{provider} should reuse pre-login account list without double-fetching GET /v1/accounts"
        );
    }
}

#[cfg(unix)]
#[test]
fn replace_add_skips_clipboard_on_ci_non_tty_borrowed_secret_or_clip_failure() {
    use std::fs;

    let seats = vec![
        json!({
            "account_id": "acc_owned",
            "label": "maya-work",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "maya@example.com",
        }),
        json!({
            "account_id": "acc_borrowed",
            "label": "team-codex",
            "provider": "codex",
            "state": "ready",
            "is_owner": false,
            "shared": true,
            "provider_email": "owner@example.com",
        }),
        json!({
            "account_id": "acc_revoked",
            "label": "old-codex",
            "provider": "codex",
            "state": "ready",
            "is_owner": true,
            "revoked": true,
            "provider_email": "old@example.com",
        }),
        json!({
            "account_id": "acc_secret",
            "label": "bad-email",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true,
            "provider_email": "sk-ant-oat01-secret@example.com",
        }),
        json!({
            "account_id": "acc_no_email",
            "label": "empty-email",
            "provider": "codex",
            "state": "reauth_required",
            "is_owner": true,
        }),
    ];
    let cloud = FakeCloud::start(seats);
    let mut sb = Sandbox::new(&cloud);
    sb.env.remove("CI");
    sb.env.remove("WAYLAND_DISPLAY");

    let clip_file = sb.root.join("clipboard.txt");
    #[cfg(target_os = "macos")]
    let clip_bin = "pbcopy";
    #[cfg(not(target_os = "macos"))]
    let clip_bin = "xclip";

    sb.bin(
        clip_bin,
        &format!(
            "#!/bin/sh\nIFS= read -r line; printf '%s' \"$line\" > '{}'\n",
            clip_file.display()
        ),
    );
    let fake_codex = sb.bin(
        "fake-codex",
        r#"#!/bin/sh
if [ -n "$FAKE_CODEX_EXIT" ]; then
  exit "$FAKE_CODEX_EXIT"
fi
if [ "$1" = "login" ]; then
  cat > "$CODEX_HOME/auth.json" <<'EOF'
{"tokens":{"access_token":"syn-access","refresh_token":"syn-refresh","id_token":"syn-id","account_id":"subj-2"}}
EOF
fi
exit 0
"#,
    );
    sb.env
        .insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());

    // 1. CI=true skips clipboard even on TTY.
    sb.env.insert("CI".into(), "true".into());
    let (code, msg) = sb.cli_tty(
        "accounts.add",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "maya-work"),
            ("--replace", ""),
        ],
        true,
        None,
    );
    assert_eq!(code, 0, "CI replace failed: {msg}");
    assert!(!clip_file.exists(), "CI=true must not write clipboard");
    sb.env.remove("CI");

    // 2. Non-TTY skips clipboard.
    let (code, msg) = sb.cli_tty(
        "accounts.add",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "maya-work"),
            ("--replace", ""),
        ],
        false,
        None,
    );
    assert_eq!(code, 0, "non-TTY replace failed: {msg}");
    assert!(!clip_file.exists(), "non-TTY must not write clipboard");

    // 3. Borrowed and revoked seats never copy (exit login cleanly before interactive 409 prompt).
    sb.env.insert("FAKE_CODEX_EXIT".into(), "1".into());
    for label in ["team-codex", "old-codex"] {
        let _ = fs::remove_file(&clip_file);
        let _ = sb.cli_tty(
            "accounts.add",
            &[],
            &[
                ("--provider", "codex"),
                ("--label", label),
                ("--replace", ""),
            ],
            true,
            None,
        );
        assert!(
            !clip_file.exists(),
            "label {label} must never write clipboard"
        );
    }
    sb.env.remove("FAKE_CODEX_EXIT");

    // 4. Secret-like email, missing email, and unknown seat never copy and complete cleanly.
    for label in ["bad-email", "empty-email", "brand-new-seat"] {
        let _ = fs::remove_file(&clip_file);
        let (code, msg) = sb.cli_tty(
            "accounts.add",
            &[],
            &[
                ("--provider", "codex"),
                ("--label", label),
                ("--replace", ""),
            ],
            true,
            None,
        );
        assert_eq!(code, 0, "label {label} failed: {msg}");
        assert!(
            !clip_file.exists(),
            "label {label} must never write clipboard"
        );
    }

    // 5. Failing clipboard binary degrades cleanly and replacement still completes.
    sb.bin(clip_bin, "#!/bin/sh\nexit 1\n");
    #[cfg(not(target_os = "macos"))]
    sb.bin("xsel", "#!/bin/sh\nexit 1\n");
    let (code, msg) = sb.cli_tty(
        "accounts.add",
        &[],
        &[
            ("--provider", "codex"),
            ("--label", "maya-work"),
            ("--replace", ""),
        ],
        true,
        None,
    );
    assert_eq!(code, 0, "clipboard failure must not block replace: {msg}");
}
