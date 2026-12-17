//! Native Rust tests for scrypt fingerprint parity, local login pool (`pool.json`),
//! TOML codec, Codex/Claude gateway configs, and per-step isolation overlays.

use pdd_accounts::cloud::state::{
    claude_token_fingerprint, managed_claude_settings_path, managed_codex_auth_path,
    managed_codex_config_path, strip_codex_auth_bundle,
};
use pdd_accounts::config::claude_gateway::{
    build_claude_gateway_settings_overlay, build_claude_step_env,
    create_claude_step_settings_overlay, materialize_local_claude_auth,
    restore_local_claude_gateway_config,
};
use pdd_accounts::config::codex_gateway::{
    build_codex_gateway_cli_args, build_gateway_auth_json, materialize_local_codex_auth,
    resolve_codex_gateway_endpoints, restore_local_codex_gateway_config,
    strip_codex_cli_env_exclude_args, CodexGatewayCliArgsInput,
};
use pdd_accounts::config::codex_mirror::normalize_codex_config_writeback;
use pdd_accounts::config::local_pool::{
    clear_pool_cooldowns, load_login_pool, mark_login_exhausted, parse_agent_auth_status,
    read_pool_cooldowns, resolve_pool_path, select_pool_login, SelectPoolOptions,
};
use pdd_accounts::config::step_overlay::prepare_cloud_step_execution;
use pdd_accounts::core::toml_codec::{
    parse_codex_toml_quiet, serialize_toml_config, strip_gateway_from_toml_object, toml_string,
};
use pdd_accounts::core::types::{base64url_decode, login_environment, LoginSpec};
use pdd_infra::subprocess::run_direct_command;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use tempfile::tempdir;

fn make_base_env(home: &std::path::Path, state: &std::path::Path) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    env.insert(
        "PDD_STATE_DIR".to_string(),
        state.to_string_lossy().into_owned(),
    );
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );
    env
}

#[test]
fn scrypt_claude_token_fingerprint_matches_nodejs_crypto_scrypt_sync_bit_for_bit() {
    // Verified against:
    // node -e "console.log(require('node:crypto').scryptSync('sk-ant-oat01-test-token-12345', 'pdd-managed-claude-token-v1', 32).toString('hex'))"
    assert_eq!(
        claude_token_fingerprint("sk-ant-oat01-test-token-12345"),
        "a3d7e5f8692e62361b957cf3e45d4e9f7e26cb40c03c827e4f760d74c2de22ce"
    );
    assert_eq!(claude_token_fingerprint("   "), "");
}

#[test]
fn toml_codec_round_trips_and_strips_gateway_blocks() {
    assert_eq!(
        toml_string("hello \"world\"\n\\"),
        "\"hello \\\"world\\\"\\n\\\\\""
    );
    let raw = r#"
model = "gpt-5"
model_provider = "pdd_codex_gateway"
openai_base_url = "https://pdd.example/v1/accounts/codex-gateway/backend-api/codex"
chatgpt_base_url = "https://pdd.example/v1/accounts/codex-gateway/backend-api"

[features]
responses_websockets = false
keep_me = true

[model_providers.pdd_codex_gateway]
name = "PDD Codex Gateway"
base_url = "https://pdd.example/v1/accounts/codex-gateway"

[model_providers.custom]
name = "Custom"
base_url = "https://custom.example/v1"
"#;
    let parsed = parse_codex_toml_quiet(Some(raw)).expect("parse toml");
    let stripped = strip_gateway_from_toml_object(&parsed, Some("custom"));
    assert!(stripped.changed());
    let next = stripped.next_data();
    assert_eq!(
        next.get("model_provider").and_then(|v| v.as_str()),
        Some("custom")
    );
    assert!(next.get("openai_base_url").is_none());
    assert!(next.get("chatgpt_base_url").is_none());
    assert!(next
        .get("model_providers")
        .and_then(|v| v.get("pdd_codex_gateway"))
        .is_none());
    assert!(next
        .get("model_providers")
        .and_then(|v| v.get("custom"))
        .is_some());

    let serialized = serialize_toml_config(next, "config.toml").expect("serialize");
    let reparsed = parse_codex_toml_quiet(Some(&serialized)).expect("reparse");
    assert_eq!(
        reparsed.get("model").and_then(|v| v.as_str()),
        Some("gpt-5")
    );
}

#[test]
fn local_login_pool_validates_isolates_env_rotates_and_honors_cooldowns_and_guards() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    let cx_a = tmp.path().join("cx-a");
    let cx_b = tmp.path().join("cx-b");
    let cl_a = tmp.path().join("cl-a");
    fs::create_dir_all(&cx_a).unwrap();
    fs::create_dir_all(&cx_b).unwrap();
    fs::create_dir_all(&cl_a).unwrap();

    // Fake codex binary that responds to `login status` and `app-server`
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let fake_codex = bin_dir.join("fake-codex");
    fs::write(
        &fake_codex,
        r#"#!/bin/sh
if [ "$1" = "login" ] && [ "$2" = "status" ]; then
  echo "Logged in using ChatGPT"
  exit 0
fi
if [ "$1" = "app-server" ]; then
  while IFS= read -r line; do
    case "$line" in
      *'"initialize"'*) printf '%s\n' '{"id":1,"result":{"ok":true}}' ;;
      *'"account/rateLimits/read"'*)
        if [ "$CODEX_HOME" = "LIMITED_HOME" ]; then
          printf '%s\n' '{"id":2,"result":{"rateLimits":{"primary":{"usedPercent":100,"windowDurationMins":300,"resetsAt":4102444800}}}}'
        else
          printf '%s\n' '{"id":2,"result":{"rateLimits":{"primary":{"usedPercent":10,"windowDurationMins":300,"resetsAt":4102444800},"secondary":{"usedPercent":20,"windowDurationMins":10080,"resetsAt":4102444800}}}}'
        fi
        ;;
    esac
  done
  exit 0
fi
exit 0
"#
        .replace("LIMITED_HOME", &cx_a.to_string_lossy()),
    )
    .unwrap();
    fs::set_permissions(&fake_codex, fs::Permissions::from_mode(0o755)).unwrap();

    let fake_claude = bin_dir.join("fake-claude");
    fs::write(
        &fake_claude,
        "#!/bin/sh\necho '{\"loggedIn\":true}'\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&fake_claude, fs::Permissions::from_mode(0o755)).unwrap();

    let pool_file = tmp.path().join("pool.json");
    fs::write(
        &pool_file,
        serde_json::to_string_pretty(&json!({
            "logins": [
                { "id": "cx-a", "kind": "codex", "command": fake_codex.to_str().unwrap(), "codexHome": cx_a.to_str().unwrap() },
                { "id": "cx-credits", "kind": "codex", "command": fake_codex.to_str().unwrap(), "codexHome": cx_b.to_str().unwrap(), "credits": true },
                { "id": "cl-a", "kind": "claude", "command": fake_claude.to_str().unwrap(), "claudeConfigDir": cl_a.to_str().unwrap() }
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    let mut env = make_base_env(&home, &state);
    env.insert("CLAUDECODE".to_string(), "1".to_string());
    env.insert(
        "PDD_CODEX_GATEWAY_GRANT".to_string(),
        "pddg_leaked".to_string(),
    );
    env.insert(
        "ANTHROPIC_BASE_URL".to_string(),
        "https://pdd.example/v1/accounts/claude-gateway".to_string(),
    );
    env.insert("KEEP_ME".to_string(), "ok".to_string());

    let pool_str = pool_file.to_string_lossy().into_owned();
    assert_eq!(
        resolve_pool_path(tmp.path(), &env, Some(&pool_str))
            .unwrap()
            .as_deref(),
        Some(pool_file.as_path())
    );
    let pool = load_login_pool(tmp.path(), &env, Some(&pool_str), None).expect("valid pool");
    assert_eq!(pool.logins().len(), 3);

    let cx_env = login_environment(&env, Some(&pool.logins()[0]));
    assert_eq!(
        cx_env.get("CODEX_HOME").map(String::as_str),
        Some(cx_a.to_str().unwrap())
    );
    assert!(!cx_env.contains_key("CLAUDECODE"));
    assert!(!cx_env.contains_key("PDD_CODEX_GATEWAY_GRANT"));
    assert!(!cx_env.contains_key("ANTHROPIC_BASE_URL"));
    assert_eq!(cx_env.get("KEEP_ME").map(String::as_str), Some("ok"));

    // cx-a is 100% limited, cx-credits is guarded when allow_credits=false -> cl-a is selected!
    let now_ms = 1_750_000_000_000i64;
    let sel = select_pool_login(
        &SelectPoolOptions {
            cwd: tmp.path(),
            env: &env,
            pool_path: Some(&pool_str),
            fallback_agent: None,
            state_root: Some(&state),
            allow_limited: false,
            allow_credits: false,
            allowed_kinds: None,
            now_ms: Some(now_ms),
        },
        None,
        None,
    )
    .expect("select ready");
    assert_eq!(sel.state(), "ready");
    assert_eq!(sel.login().map(LoginSpec::id), Some("cl-a"));
    assert!(!sel.cooling().is_empty());
    assert!(sel.unavailable().iter().any(|(id, _)| id == "cx-credits"));

    // Marking cl-a exhausted persists cooldown and makes claude-only selection wait!
    mark_login_exhausted(
        Some(&state),
        "cl-a",
        Some(now_ms + 60_000),
        "rate limit",
        now_ms,
    );
    assert!(read_pool_cooldowns(&state, now_ms).contains_key("cl-a"));

    let sel2 = select_pool_login(
        &SelectPoolOptions {
            cwd: tmp.path(),
            env: &env,
            pool_path: Some(&pool_str),
            fallback_agent: None,
            state_root: Some(&state),
            allow_limited: false,
            allow_credits: false,
            allowed_kinds: Some(&["claude"]),
            now_ms: Some(now_ms),
        },
        None,
        None,
    )
    .expect("select cooling");
    assert_eq!(sel2.state(), "exhausted");

    clear_pool_cooldowns(&state);
    assert!(read_pool_cooldowns(&state, now_ms).is_empty());

    // Auth status parser checks against real ExecResult from fake binaries
    let cl_ok = run_direct_command(fake_claude.to_str().unwrap(), &[], tmp.path(), &env, 5000);
    assert_eq!(parse_agent_auth_status("claude", &cl_ok), "ready");
    let cx_ok = run_direct_command(
        fake_codex.to_str().unwrap(),
        &["login".to_string(), "status".to_string()],
        tmp.path(),
        &env,
        5000,
    );
    assert_eq!(parse_agent_auth_status("codex", &cx_ok), "ready");
}

#[test]
fn codex_and_claude_gateway_materialization_overlays_and_restore_work_cleanly() {
    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let state = tmp.path().join("state");
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::create_dir_all(home.join(".claude")).unwrap();
    fs::write(
        home.join(".codex/config.toml"),
        "model = \"gpt-5\"\nmodel_provider = \"openai\"\n",
    )
    .unwrap();
    fs::write(
        home.join(".codex/auth.json"),
        r#"{"tokens":{"access_token":"personal-at","refresh_token":"personal-rt"}}"#,
    )
    .unwrap();

    let env = make_base_env(&home, &state);

    // 1. Canonical #3531 Codex gateway endpoints + CLI args + synthetic JWT
    let lease = json!({
        "delivery_mode": "gateway_grant",
        "lease_id": "lse_test1",
        "codex_gateway_token": "pddg_lse_test1_secret",
        "codex_gateway_url": "https://pdd.example/v1/accounts/codex-gateway/lse_test1",
        "codex_backend_api_url": "https://pdd.example/v1/accounts/codex-gateway/backend-api",
        "plan_type": "pro"
    });
    let ep = resolve_codex_gateway_endpoints(&lease, None, true).expect("endpoints");
    assert!(ep.embedded_lease_grant());
    assert!(ep.native_backend_api());
    assert_eq!(
        ep.gateway_url(),
        Some("https://pdd.example/v1/accounts/codex-gateway")
    );
    assert_eq!(
        ep.codex_api_url(),
        Some("https://pdd.example/v1/accounts/codex-gateway/backend-api/codex")
    );

    let auth_json = build_gateway_auth_json(ep.grant_token(), Some("pro"), Some(1_750_000_000_000));
    let id_tok = auth_json
        .pointer("/tokens/id_token")
        .and_then(|v| v.as_str())
        .unwrap();
    let jwt_payload: serde_json::Value =
        serde_json::from_slice(&base64url_decode(id_tok.split('.').nth(1).unwrap()).unwrap())
            .unwrap();
    assert_eq!(
        jwt_payload
            .pointer("/https:~1~1api.openai.com~1auth/chatgpt_plan_type")
            .and_then(|v| v.as_str()),
        Some("pro")
    );

    let cli_args = build_codex_gateway_cli_args(&CodexGatewayCliArgsInput {
        backend_api_url: ep.backend_api_url().unwrap(),
        user_codex_home: Some(&home.join(".codex")),
        runtime_codex_home: Some(&tmp.path().join("rt")),
        empty_subshell_codex_home: None,
        user_config_text: Some("model = \"gpt-5\"\n"),
        native_backend_api: true,
        features_apps: false,
        codex_args: &[],
        cwd: Some(tmp.path()),
        env: &env,
    });
    let joined = cli_args.join(" ");
    assert!(joined.contains("chatgpt_base_url="));
    assert!(joined.contains("openai_base_url="));
    assert!(joined.contains("features.daemon_auto_start=false"));
    assert!(!joined.contains("features.shell_snapshot=false"));
    assert!(joined.contains("features.apps=false"));
    assert!(joined.contains("shell_environment_policy.filters="));

    // Strip legacy CLI exclude args
    let stripped_args = strip_codex_cli_env_exclude_args(&[
        "-c".to_string(),
        "shell_environment_policy.exclude=[\"FOO\"]".to_string(),
        "hello".to_string(),
    ]);
    assert_eq!(stripped_args, vec!["hello".to_string()]);

    // Materialize Codex gateway locally -> personal ~/.codex/auth.json untouched
    let mat_cx = materialize_local_codex_auth(&lease, &env, false, None, None).unwrap();
    assert!(mat_cx.managed_codex_gateway());
    assert!(managed_codex_auth_path(&env).is_file());
    assert!(managed_codex_config_path(&env).is_file());
    let managed_cfg = fs::read_to_string(managed_codex_config_path(&env)).unwrap();
    assert!(
        managed_cfg.contains("apps = false"),
        "expected materialized gateway config to disable codex_apps: {managed_cfg}"
    );
    let personal_auth = fs::read_to_string(home.join(".codex/auth.json")).unwrap();
    assert!(personal_auth.contains("personal-rt"));

    // Restore Codex gateway config cleans managed auth.json
    let rest_cx = restore_local_codex_gateway_config(&env, None, true).unwrap();
    assert!(rest_cx.removed_auth());
    assert!(!managed_codex_auth_path(&env).exists());

    // Verify strip_codex_auth_bundle wipes refresh_token
    let stripped = strip_codex_auth_bundle(&json!({
        "tokens": { "access_token": "at", "refresh_token": "rt-secret", "id_token": "it", "account_id": "acc1" }
    }));
    assert_eq!(
        stripped
            .pointer("/tokens/refresh_token")
            .and_then(|v| v.as_str()),
        Some("")
    );

    // Writeback normalization rewrites runtime path back to user home
    let rt_dir = tmp.path().join("rt-wb");
    fs::create_dir_all(&rt_dir).unwrap();
    let cfg_p = home.join(".codex/config.toml");
    fs::write(
        &cfg_p,
        format!(
            "[marketplaces.local]\nsource = \"{}/plugins/local\"\n",
            rt_dir.display()
        ),
    )
    .unwrap();
    assert!(normalize_codex_config_writeback(
        &home.join(".codex"),
        &rt_dir,
        &cfg_p,
        None,
        &env
    ));
    let fixed_cfg = fs::read_to_string(&cfg_p).unwrap();
    assert!(fixed_cfg.contains(
        &home
            .join(".codex/plugins/local")
            .to_string_lossy()
            .to_string()
    ));

    // 2. Claude gateway settings overlay, RAII cleanup, materialization, and scrypt restore
    let claude_lease = json!({
        "delivery_mode": "gateway_grant",
        "claude_oauth_token": "pddg_cl_secret_token",
        "anthropic_base_url": "https://pdd.example/v1/accounts/claude-gateway"
    });
    let built_cl = build_claude_gateway_settings_overlay(&claude_lease, &env, None).unwrap();
    assert!(built_cl.managed_base_url());
    assert_eq!(
        built_cl
            .settings()
            .pointer("/env/CLAUDE_CODE_OAUTH_TOKEN")
            .and_then(|v| v.as_str()),
        Some("pddg_cl_secret_token")
    );

    let step_env = build_claude_step_env(&env, &claude_lease).unwrap();
    assert_eq!(
        step_env.get("ANTHROPIC_BASE_URL").map(String::as_str),
        Some("https://pdd.example/v1/accounts/claude-gateway")
    );

    let overlay_dir_path;
    {
        let ov =
            create_claude_step_settings_overlay(&claude_lease, &env, Some(tmp.path()), None, false)
                .unwrap();
        overlay_dir_path = ov.overlay_dir().to_path_buf();
        assert!(ov.settings_path().is_file());
    }
    assert!(
        !overlay_dir_path.exists(),
        "RAII guard should clean overlay dir on drop"
    );

    let mat_cl = materialize_local_claude_auth(&claude_lease, &env).unwrap();
    assert!(mat_cl.managed_base_url());
    assert!(managed_claude_settings_path(&env).is_file());

    // Legacy ~/.claude/settings.json cleanup strips managed pddg_ token & gateway URL, keeps personal env
    let legacy_tok = "sk-ant-oat01-legacy-managed-tok";
    let fp = claude_token_fingerprint(legacy_tok);
    fs::write(
        home.join(".claude/settings.json"),
        serde_json::to_string_pretty(&json!({
            "theme": "dark",
            "env": {
                "CLAUDE_CODE_OAUTH_TOKEN": legacy_tok,
                "ANTHROPIC_BASE_URL": "https://pdd.example/v1/accounts/claude-gateway",
                "CUSTOM_VAR": "keep"
            }
        }))
        .unwrap(),
    )
    .unwrap();
    let rest_cl = restore_local_claude_gateway_config(&env, Some(&[fp]), true).unwrap();
    assert!(rest_cl.removed_managed_settings());
    assert!(rest_cl.restored_settings());
    let cleaned: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(home.join(".claude/settings.json")).unwrap())
            .unwrap();
    assert!(cleaned.pointer("/env/CLAUDE_CODE_OAUTH_TOKEN").is_none());
    assert!(cleaned.pointer("/env/ANTHROPIC_BASE_URL").is_none());
    assert_eq!(
        cleaned.pointer("/env/CUSTOM_VAR").and_then(|v| v.as_str()),
        Some("keep")
    );

    // 3. Step execution preparation for Claude & Codex
    let mut prepared = prepare_cloud_step_execution(
        &json!({
            "account": { "provider": "claude", "account_id": "acc_c1" },
            "lease": claude_lease
        }),
        &env,
        Some(tmp.path()),
        false,
        None,
        None,
    )
    .unwrap();
    assert_eq!(prepared.extra_args().len(), 2);
    assert_eq!(prepared.extra_args()[0], "--settings");
    let sp = prepared.settings_path().unwrap().to_path_buf();
    assert!(sp.is_file());
    prepared.cleanup();
    assert!(!sp.exists());
}

#[test]
fn codex_gateway_endpoints_debug_redacts_grant_token() {
    use pdd_accounts::config::codex_gateway::resolve_codex_gateway_endpoints;
    use serde_json::json;
    let secret = "pddg_secret_token_never_leak_987654";
    let lease = json!({
        "codex_gateway_token": secret,
        "codex_gateway_url": "https://gateway.example.test",
    });
    let ep = resolve_codex_gateway_endpoints(&lease, None, true).expect("resolve endpoints");
    assert_eq!(ep.grant_token(), secret);
    let dbg = format!("{ep:?}");
    assert!(dbg.contains("[redacted]"), "expected [redacted] in {dbg}");
    assert!(
        !dbg.contains(secret),
        "grant_token leaked into Debug output: {dbg}"
    );
}
