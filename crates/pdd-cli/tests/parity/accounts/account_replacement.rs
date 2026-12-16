use super::{env_map, pdd, run, seat, write_exec, FakeCloud};
use pdd_accounts::core::pty::PtyHandle;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn replacement_test_env(root: &Path, cloud: &FakeCloud) -> BTreeMap<String, String> {
    let home = root.join("home");
    let state = root.join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    env_map(&[
        ("HOME", home.display().to_string()),
        ("PDD_STATE_DIR", state.display().to_string()),
        ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
        (
            "PDD_TOKEN",
            "ghp_synthetic_fixture_for_cli_test".to_string(),
        ),
        ("NO_COLOR", "1".to_string()),
    ])
}

#[test]
fn claude_cleanup_warning_keeps_the_cloud_mutation_successful() {
    let cloud = FakeCloud::start(|req, _| match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/v1/accounts") => (
            200,
            json!({
                "accounts": [seat("fixture-claude", json!({"provider":"claude"}))],
                "pending_invites": []
            }),
        ),
        ("POST", "/v1/accounts/fixture-claude/pause") => (200, json!({})),
        _ => (404, json!({"detail":"Not Found"})),
    });
    let tmp = tempdir().unwrap();
    let mut env = replacement_test_env(tmp.path(), &cloud);
    let actual_runtime = tmp.path().join("fixture-runtime-target");
    fs::create_dir(&actual_runtime).unwrap();
    let path = tmp.path().join("synthetic-private-path");
    std::os::unix::fs::symlink(&actual_runtime, &path).unwrap();
    env.insert("PDD_CLAUDE_RUNTIME_ROOT".into(), path.display().to_string());
    let out = run(
        &[
            "accounts",
            "pause",
            "fixture-claude",
            "--provider",
            "claude",
        ],
        tmp.path(),
        &env,
    );
    assert_eq!(out.code, 0);
    assert!(out.stdout.contains("Paused account"));
    assert_eq!(
        out.stderr,
        "Warning: could not clear the shared claude lease cache.\n"
    );
    assert!(path.is_symlink());
    assert!(cloud
        .requests()
        .iter()
        .any(|req| req.path.ends_with("/pause")));
}

fn respond_on_accounts_pty(
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    prompt: &str,
    response: &[u8],
) {
    run_accounts_pty_dialog(args, cwd, env, &[(prompt, response)], 0);
}

fn run_accounts_pty_dialog(
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    replies: &[(&str, &[u8])],
    expected_exit: i32,
) -> String {
    let mut pty = PtyHandle::spawn(pdd(), args, cwd, env, 40, 100).unwrap();
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut output = Vec::new();
    let mut reply_index = 0;
    let mut search_start = 0;
    loop {
        output.extend(pty.read_available(100).unwrap_or_default());
        if let Some((prompt, response)) = replies.get(reply_index) {
            if let Some(position) = output[search_start..]
                .windows(prompt.len())
                .position(|window| window == prompt.as_bytes())
            {
                pty.write_all(response).unwrap();
                search_start += position + prompt.len();
                reply_index += 1;
            }
        }
        if pty.try_wait().unwrap().is_some() {
            while let Ok(rest) = pty.read_available(50) {
                if rest.is_empty() {
                    break;
                }
                output.extend(rest);
            }
            break;
        }
        assert!(
            Instant::now() < deadline,
            "{}",
            String::from_utf8_lossy(&output)
        );
    }
    let output = String::from_utf8_lossy(&output).into_owned();
    assert_eq!(reply_index, replies.len(), "{output}");
    assert_eq!(pty.wait_exit().unwrap(), expected_exit, "{output}");
    output
}

#[test]
fn interactive_replace_refreshes_the_existing_seat_and_only_sends_new_invites() {
    let account = seat(
        "fixture-claude",
        json!({"provider":"claude","org_shares":["fixture-existing-org"]}),
    );
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
            ("GET", "/v1/accounts") => (200, json!({"accounts":[account],"pending_invites":[]})),
            ("POST", "/v1/accounts") => (
                409,
                json!({"detail":{"code":"duplicate_label","message":"label already exists"}}),
            ),
            ("POST", "/v1/accounts/fixture-claude/credentials") => {
                (200, json!({"account":account,"replaced":true}))
            }
            ("POST", "/v1/accounts/fixture-claude/share") => {
                (200, json!({"invite_id":"inv_fixture"}))
            }
            ("POST", "/v1/accounts/lease") => (200, json!({"state":"all_cooling"})),
            _ => (404, json!({"detail":"Not Found"})),
        },
    );
    let tmp = tempdir().unwrap();
    let env = replacement_test_env(tmp.path(), &cloud);
    let source = tmp.path().join(".credentials.json");
    let oauth = "sk-ant-oat01-syntheticInteractiveFixture";
    fs::write(
        &source,
        json!({"claudeAiOauth":{"accessToken":oauth,"expiresAt":4_102_444_800_000_i64}})
            .to_string(),
    )
    .unwrap();
    let cache =
        pdd_accounts::wrappers::claude::shared_claude_runtime_dir(&env, None).join("v2/lease.json");
    fs::create_dir_all(cache.parent().unwrap()).unwrap();
    fs::write(&cache, "{}").unwrap();
    pdd_accounts::cloud::state::mark_local_account_reauth_required("fixture-claude", &env, None)
        .unwrap();
    let args = [
        "accounts",
        "import",
        "--provider",
        "claude",
        "--from",
        source.to_str().unwrap(),
        "--label",
        "fixture-claude",
        "--with",
        "fixture-org/fixture-team",
    ]
    .map(String::from);
    respond_on_accounts_pty(&args, tmp.path(), &env, "[r]eplace existing", b"r\n");
    let calls = cloud.requests();
    let replacement = calls
        .iter()
        .find(|req| req.path.ends_with("/credentials"))
        .unwrap();
    assert_eq!(replacement.body["provider"], "claude");
    assert_eq!(replacement.body["bundle"]["oauth_token"], oauth);
    assert!(!calls.iter().any(|req| req.method == "DELETE"));
    let invites: Vec<_> = calls
        .iter()
        .filter(|req| req.path.ends_with("/share"))
        .collect();
    assert_eq!(invites.len(), 1);
    assert_eq!(
        invites[0].body,
        json!({"org":"fixture-org","team":"fixture-team"})
    );
    assert!(!cache.exists());
    assert!(!pdd_accounts::cloud::state::read_cloud_accounts_state(&env)
        .reauth()
        .contains_key("fixture-claude"));
}

#[test]
fn agy_in_place_replacement_retries_setup_approval_and_clears_local_reauth() {
    let account = seat(
        "fixture-agy",
        json!({"provider": "agy", "org_shares": ["fixture-existing-org"]}),
    );
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
            ("GET", "/v1/accounts") => (200, json!({"accounts":[account],"pending_invites":[]})),
            ("POST", "/v1/accounts/fixture-agy/credentials") => {
                if req.body["approve_agy_setup"] == true {
                    (200, json!({"account":account,"replaced":true}))
                } else {
                    (
                        400,
                        json!({"detail":{"code":"agy_setup_required","message":"Setup approval required"}}),
                    )
                }
            }
            _ => (404, json!({"detail":"Not Found"})),
        },
    );
    let tmp = tempdir().unwrap();
    let env = replacement_test_env(tmp.path(), &cloud);
    let source = tmp.path().join("fixture-agy-token.json");
    let bundle = json!({
        "auth_method":"consumer",
        "token":{
            "access_token":"synthetic-fixture-access",
            "refresh_token":"synthetic-fixture-refresh",
            "token_type":"Bearer",
            "expiry":"2099-01-01T00:00:00Z"
        }
    });
    fs::write(&source, bundle.to_string()).unwrap();
    let cache = tmp.path().join("state/agy-runtime/shared.json");
    fs::create_dir_all(cache.parent().unwrap()).unwrap();
    fs::write(&cache, "{}").unwrap();
    pdd_accounts::cloud::state::mark_local_account_reauth_required("fixture-agy", &env, None)
        .unwrap();
    let args = [
        "accounts",
        "import",
        "--provider",
        "agy",
        "--from",
        source.to_str().unwrap(),
        "--label",
        "fixture-agy",
        "--replace",
    ]
    .map(String::from);
    respond_on_accounts_pty(
        &args,
        tmp.path(),
        &env,
        "Let Google finish setting up Antigravity",
        b"y\n",
    );
    let requests = cloud.requests();
    let updates: Vec<_> = requests
        .iter()
        .filter(|req| req.path.ends_with("/credentials"))
        .collect();
    assert_eq!(updates.len(), 2);
    assert!(updates[0].body.get("approve_agy_setup").is_none());
    assert_eq!(updates[1].body["approve_agy_setup"], true);
    assert_eq!(updates[1].body["bundle"], bundle);
    assert!(!requests
        .iter()
        .any(|req| req.method == "DELETE" || req.path.ends_with("/share")));
    assert!(!cache.exists());
    assert!(!pdd_accounts::cloud::state::read_cloud_accounts_state(&env)
        .reauth()
        .contains_key("fixture-agy"));
}

fn install_repeating_claude_login(cwd: &Path, env: &mut BTreeMap<String, String>) {
    let binary = cwd.join("claude-fixture");
    write_exec(
        &binary,
        r#"#!/bin/sh
count=0
if [ -f "$FIXTURE_COUNTER" ]; then read -r count < "$FIXTURE_COUNTER"; fi
count=$((count + 1))
printf '%s\n' "$count" > "$FIXTURE_COUNTER"
if [ "$count" -lt 3 ]; then
    printf '%s\n' 'Your OAuth token:' 'sk-ant-oat01-syntheticFixtureFirstLogin'
else
    printf '%s\n' 'Your OAuth token:' 'sk-ant-oat01-syntheticFixtureSecondLogin'
fi
"#,
    );
    env.insert("PDD_CLAUDE_BIN".into(), binary.display().to_string());
    env.insert(
        "FIXTURE_COUNTER".into(),
        cwd.join("count").display().to_string(),
    );
}

#[test]
fn claude_loop_replace_advances_after_first_replacement_and_keeps_repeat_login_on_its_seat() {
    let first = seat("fixture-1", json!({"provider":"claude"}));
    let second = seat("fixture-2", json!({"provider":"claude"}));
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
            ("GET", "/v1/accounts") => {
                (200, json!({"accounts":[first,second],"pending_invites":[]}))
            }
            ("POST", "/v1/accounts/fixture-1/credentials") => {
                (200, json!({"account":first,"replaced":true}))
            }
            ("POST", "/v1/accounts/fixture-2/credentials") => {
                (200, json!({"account":second,"replaced":true}))
            }
            ("POST", "/v1/accounts/lease") => (200, json!({"state":"all_cooling"})),
            _ => (404, json!({"detail":"Not Found"})),
        },
    );
    let tmp = tempdir().unwrap();
    let mut env = replacement_test_env(tmp.path(), &cloud);
    install_repeating_claude_login(tmp.path(), &mut env);
    let args = [
        "accounts",
        "add",
        "--provider",
        "claude",
        "--label",
        "fixture",
        "--loop",
        "--replace",
    ]
    .map(String::from);
    let output = run_accounts_pty_dialog(
        &args,
        tmp.path(),
        &env,
        &[
            ("Enroll another claude account?", b"y\n"),
            ("Enroll another claude account?", b"y\n"),
            ("Enroll another claude account?", b"n\n"),
        ],
        0,
    );
    assert!(
        output.contains("refreshed 2 existing (fixture-1, fixture-2)"),
        "{output}"
    );
    let requests = cloud.requests();
    let replacements: Vec<_> = requests
        .iter()
        .filter(|req| req.path.ends_with("/credentials"))
        .map(|req| req.path.as_str())
        .collect();
    assert_eq!(
        replacements,
        [
            "/v1/accounts/fixture-1/credentials",
            "/v1/accounts/fixture-1/credentials",
            "/v1/accounts/fixture-2/credentials",
        ]
    );
    assert!(!requests.iter().any(|req| req.method == "DELETE"));
}

fn agy_bundle(email: Option<&str>) -> serde_json::Value {
    let mut bundle = json!({
        "auth_method": "consumer",
        "token": {
            "access_token": "synthetic-fixture-access",
            "refresh_token": "synthetic-fixture-refresh",
            "token_type": "Bearer",
            "expiry": "2099-01-01T00:00:00Z"
        }
    });
    if let Some(email) = email {
        bundle["id_token_email"] = json!(email);
    }
    bundle
}

#[test]
fn agy_add_replace_uses_id_token_email_without_an_explicit_label() {
    let email = ["fixture-agy", "example.invalid"].join("@");
    let account = seat(
        &email,
        json!({"provider":"agy","account_id":"fixture-agy-id"}),
    );
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
            ("GET", "/v1/accounts") => (200, json!({"accounts":[account],"pending_invites":[]})),
            ("POST", "/v1/accounts/fixture-agy-id/credentials") => {
                (200, json!({"account":account,"replaced":true}))
            }
            _ => (404, json!({"detail":"Not Found"})),
        },
    );
    let tmp = tempdir().unwrap();
    let mut env = replacement_test_env(tmp.path(), &cloud);
    let binary = tmp.path().join("agy-fixture");
    let source = tmp.path().join("agy-token");
    let bundle = agy_bundle(Some(&email));
    fs::write(&source, bundle.to_string()).unwrap();
    write_exec(
        &binary,
        r#"#!/bin/sh
/bin/mkdir -p "$HOME/.gemini/antigravity-cli"
/bin/cp "$FIXTURE_BUNDLE" "$HOME/.gemini/antigravity-cli/antigravity-oauth-token"
"#,
    );
    env.insert("PDD_AGY_BIN".into(), binary.display().to_string());
    env.insert("FIXTURE_BUNDLE".into(), source.display().to_string());
    let out = run(
        &["accounts", "add", "--provider", "agy", "--replace"],
        tmp.path(),
        &env,
    );
    assert_eq!(out.code, 0, "{}", out.stderr);
    let calls = cloud.requests();
    let update = calls
        .iter()
        .find(|req| req.path.ends_with("/credentials"))
        .unwrap();
    assert_eq!(update.body["bundle"], bundle);
    assert!(update.body.get("label").is_none());
    assert!(!calls
        .iter()
        .any(|req| req.method == "DELETE" || req.method == "POST" && req.path == "/v1/accounts"));
}

#[test]
fn legacy_agy_recreation_always_reports_the_deleted_seat_after_setup_decisions() {
    for (answer, expected_code, expected_detail) in [
        (&b"n\n"[..], 0, "Setup approval required"),
        (&b"y\n"[..], 1, "Setup still pending"),
    ] {
        let account = seat("fixture-agy", json!({"provider":"agy"}));
        let cloud = FakeCloud::start(move |req, _| {
            match (req.method.as_str(), req.path.as_str()) {
                ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
                ("GET", "/v1/accounts") => {
                    (200, json!({"accounts":[account],"pending_invites":[]}))
                }
                ("POST", "/v1/accounts/fixture-agy/credentials") => {
                    (405, json!({"detail":"Method Not Allowed"}))
                }
                ("DELETE", "/v1/accounts/fixture-agy") => (200, json!({})),
                ("POST", "/v1/accounts") if req.body["approve_agy_setup"] == true => (
                    400,
                    json!({"detail":{"code":"agy_setup_pending","message":"Setup still pending"}}),
                ),
                ("POST", "/v1/accounts") => (
                    400,
                    json!({"detail":{"code":"agy_setup_required","message":"Setup approval required"}}),
                ),
                _ => (404, json!({"detail":"Not Found"})),
            }
        });
        let tmp = tempdir().unwrap();
        let env = replacement_test_env(tmp.path(), &cloud);
        let source = tmp.path().join("agy-token.json");
        fs::write(&source, agy_bundle(None).to_string()).unwrap();
        let cache = tmp.path().join("state/agy-runtime/shared.json");
        fs::create_dir_all(cache.parent().unwrap()).unwrap();
        fs::write(&cache, "{}").unwrap();
        let args = [
            "accounts",
            "import",
            "--provider",
            "agy",
            "--from",
            source.to_str().unwrap(),
            "--label",
            "fixture-agy",
            "--replace",
        ]
        .map(String::from);
        let output = run_accounts_pty_dialog(
            &args,
            tmp.path(),
            &env,
            &[("Let Google finish setting up Antigravity", answer)],
            expected_code,
        );
        assert!(output.contains("was removed"), "{output}");
        assert!(output.contains("fixture-agy"), "{output}");
        assert!(output.contains(expected_detail), "{output}");
        assert!(!cache.exists());
        assert_eq!(
            cloud
                .requests()
                .iter()
                .filter(|req| req.method == "DELETE")
                .count(),
            1
        );
    }
}

#[test]
fn claude_loop_replace_reuses_the_recreated_account_id_on_legacy_servers() {
    use std::sync::Mutex;

    let account = Mutex::new(Some(seat(
        "fixture-1",
        json!({"provider":"claude", "account_id":"fixture-old"}),
    )));
    let recreated = seat(
        "fixture-1",
        json!({"provider":"claude", "account_id":"fixture-recreated"}),
    );
    let cloud = FakeCloud::start(move |req, _| {
        let mut current = account.lock().unwrap();
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
            ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": current.iter().collect::<Vec<_>>(), "pending_invites": [],
                }),
            ),
            (
                "POST",
                "/v1/accounts/fixture-old/credentials"
                | "/v1/accounts/fixture-recreated/credentials",
            ) => (405, json!({"detail":"Method Not Allowed"})),
            ("DELETE", path)
                if current.as_ref().is_some_and(|row| {
                    path.strip_prefix("/v1/accounts/") == row["account_id"].as_str()
                }) =>
            {
                *current = None;
                (200, json!({}))
            }
            ("POST", "/v1/accounts") if current.is_none() => {
                *current = Some(recreated.clone());
                (201, json!({"account":recreated}))
            }
            ("POST", "/v1/accounts/lease") => (200, json!({"state":"all_cooling"})),
            _ => (
                404,
                json!({"detail":{"code":"account_not_found","message":"Account not found"}}),
            ),
        }
    });
    let tmp = tempdir().unwrap();
    let mut env = replacement_test_env(tmp.path(), &cloud);
    install_repeating_claude_login(tmp.path(), &mut env);
    let args = [
        "accounts",
        "add",
        "--provider",
        "claude",
        "--label",
        "fixture",
        "--loop",
        "--replace",
    ]
    .map(String::from);
    run_accounts_pty_dialog(
        &args,
        tmp.path(),
        &env,
        &[
            ("Enroll another claude account?", b"y\n"),
            ("Enroll another claude account?", b"n\n"),
        ],
        0,
    );
    let requests = cloud.requests();
    let mutations: Vec<_> = requests
        .iter()
        .filter(|req| {
            req.method == "DELETE"
                || req.path.ends_with("/credentials")
                || req.method == "POST" && req.path == "/v1/accounts"
        })
        .map(|req| (req.method.as_str(), req.path.as_str()))
        .collect();
    assert_eq!(
        mutations,
        [
            ("POST", "/v1/accounts/fixture-old/credentials"),
            ("DELETE", "/v1/accounts/fixture-old"),
            ("POST", "/v1/accounts"),
            ("POST", "/v1/accounts/fixture-recreated/credentials"),
            ("DELETE", "/v1/accounts/fixture-recreated"),
            ("POST", "/v1/accounts"),
        ]
    );
}

#[test]
fn claude_loop_replace_preserves_restored_legacy_shares_on_repeat_login() {
    use std::sync::Mutex;

    for list_refresh_fails in [false, true] {
        let current = Mutex::new((
            "fixture-old",
            vec![
                json!({"org":"fixture-org"}),
                json!({
                    "github_login":"fixture-user", "github_user_id":123,
                }),
            ],
        ));
        let cloud = FakeCloud::start(move |req, _| {
            let mut current = current.lock().unwrap();
            let (id, shares) = &mut *current;
            match (req.method.as_str(), req.path.as_str()) {
                ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
                ("GET", "/v1/accounts") if list_refresh_fails && *id != "fixture-old" => {
                    (403, json!({"detail":"Fixture list unavailable"}))
                }
                ("GET", "/v1/accounts") => {
                    let org_shares: Vec<_> = shares
                        .iter()
                        .filter(|share| share["org"].is_string())
                        .collect();
                    let pending_invites: Vec<_> = shares
                        .iter()
                        .filter(|share| share["github_login"].is_string())
                        .map(|share| {
                            json!({
                                "account_id": id, "github_login": share["github_login"],
                                "github_user_id": share["github_user_id"],
                            })
                        })
                        .collect();
                    let account = seat(
                        "fixture-1",
                        json!({
                            "provider":"claude", "account_id":id, "shares":org_shares,
                        }),
                    );
                    (
                        200,
                        json!({"accounts":[account],"pending_invites":pending_invites}),
                    )
                }
                ("POST", path) if path == format!("/v1/accounts/{id}/credentials") => {
                    (405, json!({"detail":"Method Not Allowed"}))
                }
                ("DELETE", path) if path == format!("/v1/accounts/{id}") => {
                    shares.clear();
                    (200, json!({}))
                }
                ("POST", "/v1/accounts") => {
                    *id = if *id == "fixture-old" {
                        "fixture-first"
                    } else {
                        "fixture-second"
                    };
                    let account = seat("fixture-1", json!({"provider":"claude", "account_id":id}));
                    (201, json!({"account":account}))
                }
                ("POST", path) if path == format!("/v1/accounts/{id}/share") => {
                    shares.push(req.body.clone());
                    (200, json!({"invite_id":"fixture-invite"}))
                }
                ("POST", "/v1/accounts/lease") => (200, json!({"state":"all_cooling"})),
                _ => (404, json!({"detail":"Account not found"})),
            }
        });

        run_legacy_claude_loop(
            &cloud,
            &[
                ("Enroll another claude account?", b"y\n"),
                ("Enroll another claude account?", b"n\n"),
            ],
        );
        let requests = cloud.requests();
        for id in ["fixture-first", "fixture-second"] {
            let share_path = format!("/v1/accounts/{id}/share");
            let bodies: Vec<_> = requests
                .iter()
                .filter(|req| req.path == share_path)
                .map(|req| req.body.clone())
                .collect();
            assert_eq!(
                bodies,
                [
                    json!({"org":"fixture-org"}),
                    json!({"github_login":"fixture-user","github_user_id":123}),
                ],
                "share restoration for {id}, refresh fails: {list_refresh_fails}"
            );
        }
        let (first_share_end, second_replacement) = (
            requests
                .iter()
                .rposition(|req| req.path == "/v1/accounts/fixture-first/share")
                .unwrap(),
            requests
                .iter()
                .position(|req| req.path == "/v1/accounts/fixture-first/credentials")
                .unwrap(),
        );
        assert!(requests[first_share_end + 1..second_replacement]
            .iter()
            .any(|req| req.method == "GET" && req.path == "/v1/accounts"));
    }
}

#[test]
fn claude_loop_replace_forgets_the_deleted_legacy_account_after_skip() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    let uploads = AtomicUsize::new(0);
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (200, json!({"enabled": false})),
            ("GET", "/v1/accounts") => (
                200,
                json!({"accounts":[seat("fixture-1", json!({
                "provider":"claude", "account_id":"fixture-old",
                    "org_shares":["fixture-org"],
            }))],"pending_invites":[]}),
            ),
            ("POST", "/v1/accounts/fixture-old/credentials") => {
                (405, json!({"detail":"Method Not Allowed"}))
            }
            ("DELETE", "/v1/accounts/fixture-old") if uploads.load(Ordering::Relaxed) == 0 => {
                (200, json!({}))
            }
            ("POST", "/v1/accounts") if uploads.fetch_add(1, Ordering::Relaxed) == 0 => {
                (500, json!({"detail":"Fixture create failure"}))
            }
            ("POST", "/v1/accounts") => (
                201,
                json!({"account":seat("fixture-1", json!({
                    "provider":"claude", "account_id":"fixture-recovered",
                }))}),
            ),
            ("POST", "/v1/accounts/fixture-recovered/share") => (200, json!({})),
            ("POST", "/v1/accounts/lease") => (200, json!({"state":"all_cooling"})),
            _ => (404, json!({"detail":"Account not found"})),
        },
    );

    let output = run_legacy_claude_loop(
        &cloud,
        &[
            ("[R/s]", b"s\n"),
            ("Enroll another claude account?", b"y\n"),
            ("Enroll another claude account?", b"n\n"),
        ],
    );
    assert!(output.contains("was removed"), "{output}");
    assert!(
        output.contains("Enrolled Claude account \"fixture-1\""),
        "{output}"
    );
    let requests = cloud.requests();
    let restored_shares: Vec<_> = requests
        .iter()
        .filter(|req| req.method == "POST" && req.path == "/v1/accounts/fixture-recovered/share")
        .map(|req| &req.body)
        .collect();
    assert_eq!(restored_shares, [&json!({"org":"fixture-org"})]);
    assert_eq!(
        requests
            .iter()
            .filter(|req| req.path == "/v1/accounts/fixture-old/credentials")
            .count(),
        1,
    );
    assert_eq!(
        requests.iter().filter(|req| req.method == "DELETE").count(),
        1
    );
}

fn run_legacy_claude_loop(cloud: &FakeCloud, replies: &[(&str, &[u8])]) -> String {
    let tmp = tempdir().unwrap();
    let mut env = replacement_test_env(tmp.path(), cloud);
    install_repeating_claude_login(tmp.path(), &mut env);
    let args = [
        "accounts",
        "add",
        "--provider",
        "claude",
        "--label",
        "fixture",
        "--loop",
        "--replace",
    ]
    .map(String::from);
    run_accounts_pty_dialog(&args, tmp.path(), &env, replies, 0)
}
