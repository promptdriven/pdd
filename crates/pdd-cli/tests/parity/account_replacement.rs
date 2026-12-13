use super::{env_map, pdd, run, seat, FakeCloud};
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
    let mut pty = PtyHandle::spawn(pdd(), args, cwd, env, 40, 100).unwrap();
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut output = Vec::new();
    let mut replied = false;
    loop {
        output.extend(pty.read_available(100).unwrap_or_default());
        if !replied && String::from_utf8_lossy(&output).contains(prompt) {
            pty.write_all(response).unwrap();
            replied = true;
        }
        if pty.try_wait().unwrap().is_some() {
            break;
        }
        assert!(
            Instant::now() < deadline,
            "{}",
            String::from_utf8_lossy(&output)
        );
    }
    assert!(replied, "{}", String::from_utf8_lossy(&output));
    assert_eq!(
        pty.wait_exit().unwrap(),
        0,
        "{}",
        String::from_utf8_lossy(&output)
    );
}

#[test]
fn interactive_replace_refreshes_the_existing_seat_and_only_sends_new_invites() {
    let account = seat(
        "fixture-claude",
        json!({"provider":"claude","org_shares":["fixture-existing-org"]}),
    );
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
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
        pdd_accounts::wrappers::claude::shared_claude_runtime_dir(&env, None).join("lease.json");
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
