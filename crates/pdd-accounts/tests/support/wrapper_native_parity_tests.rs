#![cfg(unix)]

use pdd_accounts::cli::import_auth::{
    parse_claude_credential_bundle_text, read_claude_credential_bundle_from_path,
};
use pdd_accounts::config::codex_mirror::{
    is_isolated_codex_home_entry, normalize_codex_config_writeback,
    write_back_new_codex_runtime_entries,
};
use pdd_accounts::config::wrapper_native_parity::{
    classify_claude_enrollment, resolve_claude_launch_policy, resolve_codex_launch_policy,
    ClaudeEnrollmentInput, ClaudeLaunchPolicyInput, CodexLaunchPolicyInput,
    CODEX_BORROWED_APPS_DISABLED_NOTICE, MODERN_CLAUDE_STRIPPED_ENV_VARS,
};
use pdd_accounts::wrappers::codex::run_pdd_codex_cli_with_tty;
use pdd_accounts::wrappers::session::{HeartbeatConfig, HeartbeatHandle};
use serde_json::{json, Value};
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn write_exe(dir: &Path, name: &str, body: &str) -> std::path::PathBuf {
    let path = dir.join(name);
    crate::test_executable::write_executable(&path, format!("#!/bin/sh\n{body}\n"), 0o700);
    path
}

#[test]
fn codex_and_claude_native_parity_policy_invariants() {
    let codex_cases: Vec<(&[&str], &str)> = vec![
        (&[], "leased_interactive"),
        (&["--cloud", "--env", "prod"], "leased_interactive"),
        (&["-C=/tmp/repo", "-m=gpt-5.4", "review"], "leased_exec"),
        (&["exec", "--json", "hi"], "leased_exec"),
        (&["update"], "offline_passthrough"),
        (&["sandbox"], "offline_passthrough"),
        (&["app"], "offline_passthrough"),
        (&["plugin", "marketplace", "list"], "offline_config_mirror"),
        (&["plugin", "list"], "leased_interactive"),
        (&["remote-control"], "leased_interactive"),
        (&["logout"], "logout"),
        (&["login"], "login_help"),
    ];
    for (argv, expected_route) in codex_cases {
        for is_owner in [true, false] {
            for auto_rotate in [true, false] {
                for is_tty in [true, false] {
                    for has_user_color_flag in [true, false] {
                        for is_json_output in [true, false] {
                            let res = resolve_codex_launch_policy(&CodexLaunchPolicyInput {
                                argv: argv.iter().map(|s| (*s).to_string()).collect(),
                                is_owner,
                                auto_rotate,
                                is_tty,
                                has_user_color_flag,
                                is_json_output,
                                gateway_base_url: "https://gw.example.invalid/v1/codex-gateway/"
                                    .into(),
                                lease_id: "lse_prop".into(),
                            });
                            assert_eq!(res.route, expected_route, "argv={argv:?}");
                            let is_leased =
                                matches!(expected_route, "leased_interactive" | "leased_exec");
                            assert_eq!(
                                res.features_apps,
                                is_leased && is_owner,
                                "argv={argv:?} is_owner={is_owner} auto_rotate={auto_rotate}"
                            );
                            let expected_apps_notice = (expected_route == "leased_interactive"
                                && !is_owner
                                && !res.suppress_seat_notice)
                                .then_some(CODEX_BORROWED_APPS_DISABLED_NOTICE);
                            assert_eq!(
                                res.apps_disabled_notice.as_deref(),
                                expected_apps_notice,
                                "argv={argv:?} is_owner={is_owner} auto_rotate={auto_rotate} is_tty={is_tty} json={is_json_output}"
                            );
                            if is_leased {
                                assert_eq!(
                                    res.refresh_token_url_override.as_deref(),
                                    Some("https://gw.example.invalid/v1/codex-gateway/oauth/token")
                                );
                            } else {
                                assert!(res.refresh_token_url_override.is_none());
                            }
                            assert!(res.shell_snapshot);
                            assert!(res.preserve_user_openai_api_key);
                            assert!(!res.mirror_policy.symlink_sqlite);
                            assert!(res.mirror_policy.preserve_lock_siblings);
                            assert!(res.mirror_policy.preserve_new_user_files);
                            assert!(res.mirror_policy.preserve_config_comments);
                            let expected_color = if has_user_color_flag {
                                "user_override"
                            } else if expected_route == "leased_exec" && is_tty {
                                "always"
                            } else {
                                "auto"
                            };
                            assert_eq!(res.color_mode, expected_color);
                        }
                    }
                }
            }
        }
    }

    // Claude launch policy invariants across --bare, json opt-in, 11 stripped vars, and Window 1 heartbeat.
    let mut env_keys: Vec<String> = MODERN_CLAUDE_STRIPPED_ENV_VARS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    env_keys.push("HOME".into());
    env_keys.push("PATH".into());

    for has_bare_flag in [true, false] {
        for has_print_flag in [true, false] {
            for inject_effort_opt_in in [true, false] {
                for is_window_1_with_replaced_cache in [true, false] {
                    let res = resolve_claude_launch_policy(&ClaudeLaunchPolicyInput {
                        argv: vec![
                            "--model".into(),
                            "sonnet".into(),
                            "--effort".into(),
                            "high".into(),
                        ],
                        has_bare_flag,
                        has_print_flag,
                        output_format: Some("json".into()),
                        inject_effort_opt_in,
                        env_keys: env_keys.clone(),
                        gateway_origin: "https://claude-gw.example.invalid/".into(),
                        pddg_grant: "pddg_prop_tok".into(),
                        rate_limit_tier: Some("default_claude_max_20x".into()),
                        is_window_1_with_replaced_cache,
                        is_owner: true,
                        auto_rotate: false,
                        lease_id: "lse_cl".into(),
                        seat_label: Some("glt-claude2".into()),
                        owner_login: Some("serhanasad".into()),
                    });
                    assert_eq!(res.route, "leased");
                    assert!(res.keep_heartbeat_alive);
                    assert_eq!(res.stripped_env_vars.len(), 11);
                    assert!(!res.stripped_env_vars.contains(&"HOME".to_string()));
                    assert_eq!(
                        res.gateway_env
                            .get("ANTHROPIC_BASE_URL")
                            .map(String::as_str),
                        Some("https://claude-gw.example.invalid")
                    );
                    assert_eq!(
                        res.gateway_env
                            .get("CLAUDE_CODE_API_BASE_URL")
                            .map(String::as_str),
                        Some("https://claude-gw.example.invalid")
                    );
                    assert_eq!(
                        res.gateway_env
                            .get("CLAUDE_CODE_GB_BASE_URL")
                            .map(String::as_str),
                        Some("https://claude-gw.example.invalid")
                    );
                    assert_eq!(
                        res.gateway_env
                            .get("DISABLE_LOGIN_COMMAND")
                            .map(String::as_str),
                        Some("1")
                    );
                    assert_eq!(
                        res.gateway_env
                            .get("DISABLE_LOGOUT_COMMAND")
                            .map(String::as_str),
                        Some("1")
                    );
                    assert_eq!(
                        res.gateway_env
                            .get("CLAUDE_CODE_RATE_LIMIT_TIER")
                            .map(String::as_str),
                        Some("default_claude_max_20x")
                    );
                    if has_bare_flag {
                        assert_eq!(res.auth_env_mode.as_deref(), Some("api_key"));
                        assert_eq!(
                            res.gateway_env.get("ANTHROPIC_API_KEY").map(String::as_str),
                            Some("pddg_prop_tok")
                        );
                        assert!(!res.gateway_env.contains_key("CLAUDE_CODE_OAUTH_TOKEN"));
                    } else {
                        assert_eq!(res.auth_env_mode.as_deref(), Some("oauth_token"));
                        assert_eq!(
                            res.gateway_env
                                .get("CLAUDE_CODE_OAUTH_TOKEN")
                                .map(String::as_str),
                            Some("pddg_prop_tok")
                        );
                        assert_eq!(
                            res.gateway_env.get("ANTHROPIC_API_KEY").map(String::as_str),
                            Some("")
                        );
                    }
                    assert_eq!(
                        res.mutate_json_stdout,
                        has_print_flag && inject_effort_opt_in
                    );
                }
            }
        }
    }

    // Claude enrollment classification invariants
    let full = classify_claude_enrollment(&ClaudeEnrollmentInput {
        mode: "full_oauth".into(),
        access_token: Some("sk-ant-oat01-test".into()),
        has_refresh_token: true,
        scopes: Some(vec![
            "user:inference".into(),
            "user:profile".into(),
            "user:inference".into(),
        ]),
        subscription_type: Some("max".into()),
        rate_limit_tier: Some("default_claude_max_20x".into()),
    });
    assert!(full.ok);
    assert_eq!(full.inference_only, Some(false));
    assert_eq!(full.has_refresh_token, Some(true));
    assert_eq!(
        full.scopes,
        Some(vec!["user:inference".into(), "user:profile".into()])
    );

    let missing_rt = classify_claude_enrollment(&ClaudeEnrollmentInput {
        mode: "full_oauth".into(),
        access_token: Some("sk-ant-oat01-test".into()),
        has_refresh_token: false,
        scopes: None,
        subscription_type: None,
        rate_limit_tier: None,
    });
    assert!(!missing_rt.ok);
    assert_eq!(missing_rt.error.as_deref(), Some("missing_refresh_token"));
}

#[test]
fn pdd_codex_native_parity_e2e_features_refresh_routing_and_mirror() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let user_codex = root.join(".codex");
    fs::create_dir_all(&user_codex).unwrap();
    fs::write(user_codex.join("state_5.sqlite"), b"sqlite-db").unwrap();
    fs::write(user_codex.join("session_index.jsonl"), b"{\"id\":1}\n").unwrap();
    fs::write(user_codex.join("session_index.jsonl.lock"), b"").unwrap();
    fs::write(user_codex.join("slash_command_usage.lock"), b"").unwrap();
    fs::create_dir_all(user_codex.join("mcp-oauth-locks")).unwrap();
    fs::write(user_codex.join("mcp-oauth-locks/lock1"), b"").unwrap();
    fs::write(user_codex.join("existing.txt"), b"keep-me").unwrap();

    // Verify mirror isolation rules directly
    assert!(is_isolated_codex_home_entry("state_5.sqlite"));
    assert!(is_isolated_codex_home_entry("state_5.sqlite-wal"));
    assert!(!is_isolated_codex_home_entry("session_index.jsonl.lock"));
    assert!(!is_isolated_codex_home_entry("slash_command_usage.lock"));
    assert!(!is_isolated_codex_home_entry("mcp-oauth-locks"));

    let server = super::MockWrapperServer::start(vec![
        json!({
            "account_id": "acc_owner",
            "label": "owner-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": true
        }),
        json!({
            "account_id": "acc_shared",
            "label": "shared-seat",
            "provider": "codex",
            "state": "ready",
            "is_owner": false
        }),
    ]);

    let report = root.join("codex-report.txt");
    let fake_codex = write_exe(
        root,
        "codex",
        r#"
if [ "${1:-}" = "app-server" ] && [ "${2:-}" = "daemon" ] && [ "${3:-}" = "stop" ]; then
    exit 0
fi
{
    printf 'ARGS=%s\n' "$*"
    printf 'CODEX_HOME=%s\n' "${CODEX_HOME:-}"
    printf 'REFRESH_URL=%s\n' "${CODEX_REFRESH_TOKEN_URL_OVERRIDE:-}"
    printf 'CHILD_OPENAI_API_KEY=%s\n' "${OPENAI_API_KEY:-}"
    printf 'CLICOLOR_FORCE=%s\n' "${CLICOLOR_FORCE:-}"
    if [ -e "${CODEX_HOME:-}/state_5.sqlite" ] || [ -L "${CODEX_HOME:-}/state_5.sqlite" ]; then
        printf 'SQLITE_LINKED=yes\n'
    else
        printf 'SQLITE_LINKED=no\n'
    fi
    if [ -L "${CODEX_HOME:-}/session_index.jsonl.lock" ]; then
        printf 'LOCK_SIBLING_LINKED=yes\n'
    else
        printf 'LOCK_SIBLING_LINKED=no\n'
    fi
    if [ -L "${CODEX_HOME:-}/mcp-oauth-locks" ]; then
        printf 'MCP_LOCKS_LINKED=yes\n'
    else
        printf 'MCP_LOCKS_LINKED=no\n'
    fi
} > "$REPORT_FILE"
if [ -n "${CREATE_NEW_USER_FILES:-}" ] && [ -n "${CODEX_HOME:-}" ]; then
    printf 'hist-entry\n' > "$CODEX_HOME/history.jsonl"
    printf 'trusted\n' > "$CODEX_HOME/.hook-trust"
    mkdir -p "$CODEX_HOME/agents"
    printf 'name = "helper"\n' > "$CODEX_HOME/agents/custom.toml"
    rm -f "$CODEX_HOME/existing.txt"
    printf 'do-not-clobber\n' > "$CODEX_HOME/existing.txt"
fi
if [ "${FAIL_FIRST_JSON_PREAMBLE:-0}" = "1" ]; then
    attempt_file="$ATTEMPT_COUNTER_FILE"
    count=0
    if [ -f "$attempt_file" ]; then count=$(cat "$attempt_file"); fi
    count=$((count + 1))
    printf '%s' "$count" > "$attempt_file"
    if [ "$count" -eq 1 ]; then
        printf '{"type":"thread.started","thread_id":"t-1"}\n'
        printf '{"type":"turn.started"}\n'
        printf 'Error: You have hit your usage limit (429 Too Many Requests)\n' >&2
        exit 1
    fi
    printf '{"type":"thread.started","thread_id":"t-2"}\n'
    printf '{"type":"item.completed","text":"ok"}\n'
fi
exit 0
"#,
    );

    let mut env = super::base_wrapper_env(root, &root.join("state"), &server.origin);
    env.insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());
    env.insert("REPORT_FILE".into(), report.display().to_string());

    // 1. Owner solo pinned seat: features.apps=true, no shell_snapshot=false, OPENAI_API_KEY not excluded,
    //    CODEX_REFRESH_TOKEN_URL_OVERRIDE set, sqlite NOT symlinked, lock siblings mirrored, new user files written back!
    let mut pin_env = env.clone();
    pin_env.insert("CREATE_NEW_USER_FILES".into(), "1".into());
    pin_env.insert("OPENAI_API_KEY".into(), "sk-user-subshell-keep".into());
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &["--account".into(), "owner-seat".into(), "hello".into()],
        root,
        &pin_env,
        &mut out,
        &mut err,
        true,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    let rep = fs::read_to_string(&report).unwrap();
    assert!(rep.contains("features.apps=true"), "{rep}");
    assert!(!rep.contains("features.shell_snapshot=false"), "{rep}");
    let args_line = rep.lines().find(|l| l.starts_with("ARGS=")).unwrap_or("");
    assert!(!args_line.contains("OPENAI_API_KEY"), "{args_line}");
    assert!(
        rep.contains("CHILD_OPENAI_API_KEY=sk-user-subshell-keep\n"),
        "{rep}"
    );
    assert!(
        rep.contains(&format!(
            "REFRESH_URL={}/v1/codex-gateway/oauth/token\n",
            server.origin
        )),
        "{rep}"
    );
    assert!(rep.contains("SQLITE_LINKED=no\n"), "{rep}");
    assert!(rep.contains("LOCK_SIBLING_LINKED=yes\n"), "{rep}");
    assert!(rep.contains("MCP_LOCKS_LINKED=yes\n"), "{rep}");
    // Newly created user files survived pinned runtime cleanup without clobbering existing.txt
    assert_eq!(
        fs::read_to_string(user_codex.join("history.jsonl")).unwrap(),
        "hist-entry\n"
    );
    assert_eq!(
        fs::read_to_string(user_codex.join(".hook-trust")).unwrap(),
        "trusted\n"
    );
    assert_eq!(
        fs::read_to_string(user_codex.join("agents/custom.toml")).unwrap(),
        "name = \"helper\"\n"
    );
    assert_eq!(
        fs::read_to_string(user_codex.join("existing.txt")).unwrap(),
        "keep-me"
    );
    // Interactive TTY prints seat notice for normal prompt
    assert!(
        String::from_utf8_lossy(&err).contains("owner-seat"),
        "expected seat notice on interactive TTY: {}",
        String::from_utf8_lossy(&err)
    );

    // Owner solo seat must never print the borrowed-seat connected-apps notice.
    assert!(
        !String::from_utf8_lossy(&err).contains(CODEX_BORROWED_APPS_DISABLED_NOTICE),
        "owner seat must not print borrowed-seat apps notice: {}",
        String::from_utf8_lossy(&err)
    );

    // 2. Owned auto-rotating launch with --cloud --env prod keeps features.apps=true with no notice
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &["--cloud".into(), "--env".into(), "prod".into()],
        root,
        &env,
        &mut out,
        &mut err,
        true,
    );
    assert_eq!(code, 0);
    let rep = fs::read_to_string(&report).unwrap();
    assert!(rep.contains("features.apps=true"), "{rep}");
    assert!(!rep.contains("features.shell_snapshot=false"), "{rep}");
    assert!(
        !String::from_utf8_lossy(&err).contains(CODEX_BORROWED_APPS_DISABLED_NOTICE),
        "owned auto-rotating seat must not print borrowed-seat apps notice: {}",
        String::from_utf8_lossy(&err)
    );

    // 2b. Borrowed pinned seat (`--account shared-seat`, `is_owner: false`): disables features.apps
    //     even when user config.toml enables apps, and prints the one-line notice on interactive TTY.
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &["--account".into(), "shared-seat".into(), "hello".into()],
        root,
        &env,
        &mut out,
        &mut err,
        true,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    let rep = fs::read_to_string(&report).unwrap();
    assert!(rep.contains("features.apps=false"), "{rep}");
    assert!(!rep.contains("features.apps=true"), "{rep}");
    assert!(!rep.contains("features.shell_snapshot=false"), "{rep}");
    let borrowed_err = String::from_utf8_lossy(&err);
    assert!(
        borrowed_err.contains("shared-seat"),
        "expected seat notice on borrowed interactive TTY: {borrowed_err}"
    );
    assert!(
        borrowed_err.contains(CODEX_BORROWED_APPS_DISABLED_NOTICE),
        "expected borrowed-seat connected-apps notice on interactive TTY: {borrowed_err}"
    );

    // 2c. Borrowed pinned seat non-TTY / quiet subcommands / exec / review:
    //     features.apps=false with ZERO stderr notice noise!
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &["--account".into(), "shared-seat".into(), "hello".into()],
        root,
        &env,
        &mut out,
        &mut err,
        false,
    );
    assert_eq!(code, 0);
    let rep = fs::read_to_string(&report).unwrap();
    assert!(rep.contains("features.apps=false"), "{rep}");
    assert!(
        err.is_empty(),
        "non-TTY borrowed launch must print zero stderr notices, got: {}",
        String::from_utf8_lossy(&err)
    );
    for sub in [
        vec!["--account", "shared-seat", "plugin", "list"],
        vec!["--account", "shared-seat", "remote-control"],
        vec!["--account", "shared-seat", "exec", "check"],
        vec!["--account", "shared-seat", "review"],
    ] {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let argv: Vec<String> = sub.into_iter().map(String::from).collect();
        let code = run_pdd_codex_cli_with_tty(&argv, root, &env, &mut out, &mut err, true);
        assert_eq!(
            code,
            0,
            "argv={argv:?} stderr={}",
            String::from_utf8_lossy(&err)
        );
        let rep = fs::read_to_string(&report).unwrap();
        assert!(rep.contains("features.apps=false"), "argv={argv:?} {rep}");
        assert!(
            err.is_empty(),
            "quiet/exec borrowed launch {argv:?} must print zero stderr notices, got: {}",
            String::from_utf8_lossy(&err)
        );
    }

    // 3. Quiet subcommands (remote-control, plugin list): suppress seat notice even on TTY
    for sub in [vec!["remote-control"], vec!["plugin", "list"]] {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let argv: Vec<String> = sub.into_iter().map(String::from).collect();
        let code = run_pdd_codex_cli_with_tty(&argv, root, &env, &mut out, &mut err, true);
        assert_eq!(code, 0);
        assert!(
            err.is_empty(),
            "expected suppressed seat notice for {argv:?}, got: {}",
            String::from_utf8_lossy(&err)
        );
    }

    // 4. Offline passthrough (update, sandbox, app) and offline_config_mirror (plugin marketplace list): zero lease calls
    let leases_before = server.state.lock().unwrap().lease_calls.len();
    for argv in [
        vec!["update"],
        vec!["sandbox"],
        vec!["app"],
        vec!["plugin", "marketplace", "list"],
    ] {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let args: Vec<String> = argv.into_iter().map(String::from).collect();
        let code = run_pdd_codex_cli_with_tty(&args, root, &env, &mut out, &mut err, true);
        assert_eq!(code, 0);
        let rep = fs::read_to_string(&report).unwrap();
        assert!(
            rep.contains("REFRESH_URL=\n"),
            "non-leased {args:?} must not set CODEX_REFRESH_TOKEN_URL_OVERRIDE: {rep}"
        );
    }
    assert_eq!(
        server.state.lock().unwrap().lease_calls.len(),
        leases_before,
        "offline subcommands must make zero Cloud lease calls"
    );

    // 5. exec --color always on TTY + --json preamble failover retry!
    let counter_file = root.join("exec-attempts.txt");
    let mut fail_env = env.clone();
    fail_env.insert("FAIL_FIRST_JSON_PREAMBLE".into(), "1".into());
    fail_env.insert(
        "ATTEMPT_COUNTER_FILE".into(),
        counter_file.display().to_string(),
    );
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &["exec".into(), "--json".into(), "summarize".into()],
        root,
        &fail_env,
        &mut out,
        &mut err,
        true,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    assert_eq!(
        fs::read_to_string(&counter_file).unwrap(),
        "2",
        "JSON preamble events (thread.started/turn.started) must not block failover retry"
    );
    let rep = fs::read_to_string(&report).unwrap();
    assert!(
        rep.contains("exec --color always --json summarize"),
        "{rep}"
    );
    // Attempt 2 failed over from owner-seat (is_owner=true) to shared-seat (is_owner=false),
    // so the second attempt must pass features.apps=false with zero borrowed notice on stderr!
    assert!(
        rep.contains("features.apps=false"),
        "failover onto borrowed shared-seat must flip features.apps=false: {rep}"
    );
    assert!(
        !String::from_utf8_lossy(&err).contains(CODEX_BORROWED_APPS_DISABLED_NOTICE),
        "exec failover onto borrowed seat must not print interactive notice: {}",
        String::from_utf8_lossy(&err)
    );

    // 5b. NO_COLOR=1 suppresses `--color always` on `exec`, and `-C e exec` injects after `exec` not `e`
    let mut no_color_env = env.clone();
    no_color_env.insert("NO_COLOR".into(), "1".into());
    let mut out_nc = Vec::new();
    let mut err_nc = Vec::new();
    let code_nc = run_pdd_codex_cli_with_tty(
        &["exec".into(), "plain".into()],
        root,
        &no_color_env,
        &mut out_nc,
        &mut err_nc,
        true,
    );
    assert_eq!(code_nc, 0, "stderr={}", String::from_utf8_lossy(&err_nc));
    let rep_nc = fs::read_to_string(&report).unwrap();
    assert!(!rep_nc.contains("--color always"), "{rep_nc}");

    let mut out_cd = Vec::new();
    let mut err_cd = Vec::new();
    let code_cd = run_pdd_codex_cli_with_tty(
        &["-C".into(), "e".into(), "exec".into(), "hi".into()],
        root,
        &env,
        &mut out_cd,
        &mut err_cd,
        true,
    );
    assert_eq!(code_cd, 0, "stderr={}", String::from_utf8_lossy(&err_cd));
    let rep_cd = fs::read_to_string(&report).unwrap();
    assert!(rep_cd.contains("-C e exec --color always hi"), "{rep_cd}");

    // 6. review with -C=dir -m=model routes through leased_exec failover and sets CLICOLOR_FORCE=1 on TTY
    fs::remove_file(&counter_file).unwrap();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &[
            format!("-C={}", root.display()),
            "-m=gpt-5.4".into(),
            "review".into(),
            "--json".into(),
        ],
        root,
        &fail_env,
        &mut out,
        &mut err,
        true,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    assert_eq!(fs::read_to_string(&counter_file).unwrap(), "2");
    let rep = fs::read_to_string(&report).unwrap();
    assert!(rep.contains("CLICOLOR_FORCE=1\n"), "{rep}");

    // 7. Comment-preserving surgical config.toml writeback normalization!
    let rt_dir = root.join("rt-codex-wb");
    fs::create_dir_all(&rt_dir).unwrap();
    let cfg_path = user_codex.join("config.toml");
    let before = "# Keep this comment!\nmodel = \"gpt-5.4\"\n";
    let after = format!(
        "# Keep this comment!\nmodel = \"gpt-5.4\"\n\n# Marketplace comment\n[marketplaces.local]\nsource = \"{}/plugins/local\"\n",
        rt_dir.display()
    );
    fs::write(&cfg_path, &after).unwrap();
    assert!(normalize_codex_config_writeback(
        &user_codex,
        &rt_dir,
        &cfg_path,
        Some(before),
        &env,
    ));
    let normalized = fs::read_to_string(&cfg_path).unwrap();
    assert!(normalized.contains("# Keep this comment!"), "{normalized}");
    assert!(normalized.contains("# Marketplace comment"), "{normalized}");
    assert!(
        normalized.contains(&format!(
            "source = \"{}/plugins/local\"",
            user_codex.display()
        )),
        "{normalized}"
    );
    assert!(!normalized.contains(&rt_dir.display().to_string()));

    // Verify write_back_new_codex_runtime_entries returns 0 when homes match
    assert_eq!(
        write_back_new_codex_runtime_entries(&user_codex, &user_codex),
        0
    );
}

#[test]
fn pdd_claude_native_parity_e2e_bare_env_scrub_auth_status_heartbeat_and_oauth_enroll() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();

    // Custom mock server returning root-origin gateway_api_base_url, gateway_gb_base_url, and rate_limit_tier,
    // plus tracking heartbeats for Window 1 survival verification.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://127.0.0.1:{}", listener.local_addr().unwrap().port());
    let origin_srv = origin.clone();
    let heartbeats: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let leases_issued: Arc<Mutex<usize>> = Arc::new(Mutex::new(0));
    let hb_srv = Arc::clone(&heartbeats);
    let li_srv = Arc::clone(&leases_issued);
    thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let mut sock = stream;
            let mut reader = BufReader::new(sock.try_clone().unwrap());
            let mut req_line = String::new();
            if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                continue;
            }
            let mut parts = req_line.split_whitespace();
            let method = parts.next().unwrap_or("");
            let path = parts.next().unwrap_or("");
            let mut content_len = 0usize;
            loop {
                let mut line = String::new();
                if reader.read_line(&mut line).unwrap_or(0) == 0 || line == "\r\n" || line == "\n" {
                    break;
                }
                if let Some((k, v)) = line.split_once(':') {
                    if k.eq_ignore_ascii_case("content-length") {
                        content_len = v.trim().parse().unwrap_or(0);
                    }
                }
            }
            let mut body = vec![0u8; content_len];
            if content_len > 0 {
                let _ = reader.read_exact(&mut body);
            }
            let resp = if method == "POST" && path == "/v1/accounts/lease" {
                let mut n = li_srv.lock().unwrap();
                *n += 1;
                let lid = format!("lse_cl_{}", *n);
                json!({
                    "state": "leased",
                    "account": {
                        "account_id": "acc_cl_1",
                        "label": "claude-max-seat",
                        "provider": "claude",
                        "state": "ready",
                        "is_owner": true,
                        "rate_limit_tier": "default_claude_max_20x"
                    },
                    "lease": {
                        "lease_id": lid,
                        "delivery_mode": "gateway_grant",
                        "anthropic_base_url": format!("{origin_srv}/v1/accounts/claude-gateway"),
                        "gateway_api_base_url": origin_srv,
                        "gateway_gb_base_url": origin_srv,
                        "rate_limit_tier": "default_claude_max_20x",
                        "claude_oauth_token": format!("pddg_{lid}_secret"),
                        "expires_at": "2030-01-01T23:59:59.000Z",
                        "auto_rotate": true
                    }
                })
            } else if method == "POST" && path.contains("/leases/") && path.ends_with("/heartbeat")
            {
                let lid = path
                    .rsplit_once("/leases/")
                    .map(|(_, rest)| rest.trim_end_matches("/heartbeat").to_string())
                    .unwrap_or_default();
                hb_srv.lock().unwrap().push(lid);
                json!({
                    "ok": true,
                    "expires_at": "2030-01-01T23:59:59.000Z",
                    "account": {
                        "account_id": "acc_cl_1",
                        "label": "claude-max-seat",
                        "is_owner": true
                    }
                })
            } else {
                json!({ "ok": true })
            };
            let payload = resp.to_string();
            let http = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                payload.len(),
                payload
            );
            let _ = sock.write_all(http.as_bytes());
        }
    });

    let settings_copy = root.join("captured-settings.json");
    let env_dump = root.join("captured-env.txt");
    let fake_claude = write_exe(
        root,
        "claude",
        r#"
if [ "${1:-}" = "--settings" ] && [ -f "${2:-}" ]; then
    cp "$2" "$SETTINGS_COPY"
fi
env | sort > "$ENV_DUMP"
printf '{"result":"stock-untouched"}\n'
"#,
    );

    let state_dir = root.join("state");
    let mut env = super::base_wrapper_env(root, &state_dir, &origin);
    env.insert("PDD_CLAUDE_BIN".into(), fake_claude.display().to_string());
    env.insert("SETTINGS_COPY".into(), settings_copy.display().to_string());
    env.insert("ENV_DUMP".into(), env_dump.display().to_string());
    // Pollute ambient env with ALL 11 modern v2.1.349 conflicting env vars!
    for key in MODERN_CLAUDE_STRIPPED_ENV_VARS {
        env.insert((*key).to_string(), "ambient-poison".into());
    }

    // 1. Standard leased launch (--model sonnet --effort high): root-origin gateway env + all 11 vars scrubbed
    let out = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["--model", "sonnet", "--effort", "high"])
        .current_dir(root)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let settings: Value =
        serde_json::from_str(&fs::read_to_string(&settings_copy).unwrap()).unwrap();
    assert_eq!(settings["env"]["ANTHROPIC_BASE_URL"], origin);
    assert_eq!(settings["env"]["CLAUDE_CODE_API_BASE_URL"], origin);
    assert_eq!(settings["env"]["CLAUDE_CODE_GB_BASE_URL"], origin);
    assert_eq!(
        settings["env"]["CLAUDE_CODE_ENDPOINT_SERVES_WEB_SEARCH"],
        "1"
    );
    assert!(
        settings["env"]
            .get("CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY")
            .is_none(),
        "OAuth sessions must not force CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY"
    );
    assert_eq!(settings["env"]["PDD_ACTIVE_SEAT"], "claude-max-seat");
    assert_eq!(
        settings["env"]["CLAUDE_CODE_RATE_LIMIT_TIER"],
        "default_claude_max_20x"
    );
    assert_eq!(settings["env"]["DISABLE_LOGIN_COMMAND"], "1");
    assert_eq!(settings["env"]["DISABLE_LOGOUT_COMMAND"], "1");
    assert_eq!(
        settings["env"]["CLAUDE_CODE_OAUTH_TOKEN"],
        "pddg_lse_cl_1_secret"
    );
    assert_eq!(settings["env"]["ANTHROPIC_API_KEY"], "");
    let dumped_env = fs::read_to_string(&env_dump).unwrap();
    for key in MODERN_CLAUDE_STRIPPED_ENV_VARS {
        assert!(
            !dumped_env.contains(&format!("{key}=ambient-poison")),
            "failed to scrub {key}: {dumped_env}"
        );
    }

    // 2. --bare -p "ping" --output-format json: ANTHROPIC_API_KEY=<pddg>, NO CLAUDE_CODE_OAUTH_TOKEN,
    //    NO old --bare warning on stderr, and stock JSON stdout preserved byte-for-byte!
    let bare = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["--bare", "-p", "ping", "--output-format", "json"])
        .current_dir(root)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(bare.status.code(), Some(0), "{bare:?}");
    assert!(
        bare.stderr.is_empty(),
        "unexpected stderr on --bare: {}",
        String::from_utf8_lossy(&bare.stderr)
    );
    assert_eq!(bare.stdout, b"{\"result\":\"stock-untouched\"}\n");
    let bare_settings: Value =
        serde_json::from_str(&fs::read_to_string(&settings_copy).unwrap()).unwrap();
    assert_eq!(
        bare_settings["env"]["ANTHROPIC_API_KEY"],
        "pddg_lse_cl_2_secret"
    );
    assert!(bare_settings["env"]
        .get("CLAUDE_CODE_OAUTH_TOKEN")
        .is_none());
    let bare_env = fs::read_to_string(&env_dump).unwrap();
    assert!(bare_env.contains("ANTHROPIC_API_KEY=pddg_lse_cl_2_secret"));
    assert!(!bare_env.contains("CLAUDE_CODE_OAUTH_TOKEN="));

    // 3. pdd-claude auth status reports PDD status without invoking stock claude
    let leases_before = *leases_issued.lock().unwrap();
    let _ = fs::remove_file(&env_dump);
    let auth_st = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["auth", "status"])
        .current_dir(root)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(auth_st.status.code(), Some(0), "{auth_st:?}");
    let auth_stdout = String::from_utf8_lossy(&auth_st.stdout);
    assert!(
        auth_stdout.contains("PDD Cloud Claude auth status:"),
        "{auth_stdout}"
    );
    assert!(
        !env_dump.exists(),
        "auth status must not invoke personal claude"
    );
    assert_eq!(*leases_issued.lock().unwrap(), leases_before);

    // 4. accept-program passes through offline with zero lease calls; --rc & --allow-account-switch --cloud lease!
    let accept_out = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["accept-program"])
        .current_dir(root)
        .env_clear()
        .envs(&env)
        .output()
        .unwrap();
    assert_eq!(accept_out.status.code(), Some(0));
    assert_eq!(*leases_issued.lock().unwrap(), leases_before);

    // Step 2 (--bare -p) left a warm 120s idle-grace lease: `--rc` reuses it through the leased
    // gateway path and releases it on exit (non-`-p`), so the next launch acquires a fresh lease.
    for (idx, leased_args) in [vec!["--rc"], vec!["--allow-account-switch", "--cloud"]]
        .into_iter()
        .enumerate()
    {
        let before = *leases_issued.lock().unwrap();
        let _ = fs::remove_file(&settings_copy);
        let out = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
            .args(&leased_args)
            .current_dir(root)
            .env_clear()
            .envs(&env)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0), "{leased_args:?}: {out:?}");
        let leased_settings: Value =
            serde_json::from_str(&fs::read_to_string(&settings_copy).unwrap_or_else(|e| {
                panic!("{leased_args:?} must run through leased settings: {e}")
            }))
            .unwrap();
        assert_eq!(leased_settings["env"]["ANTHROPIC_BASE_URL"], origin);
        if idx == 0 {
            assert_eq!(
                *leases_issued.lock().unwrap(),
                before,
                "{leased_args:?} should reuse the warm -p idle-grace lease"
            );
        } else {
            assert_eq!(
                *leases_issued.lock().unwrap(),
                before + 1,
                "{leased_args:?} must acquire a fresh lease after non--p release"
            );
        }
    }

    // 5. Window 1 heartbeat survival after Window 2 replaces v2/lease.json!
    let hb_rt = root.join("hb-rt");
    let v2 = hb_rt.join("v2");
    fs::create_dir_all(&v2).unwrap();
    let lease_path = v2.join("lease.json");
    fs::write(
        &lease_path,
        json!({
            "lease_id": "lse_win1",
            "last_heartbeat_at": "2020-01-01T00:00:00Z"
        })
        .to_string(),
    )
    .unwrap();
    let mut hb = HeartbeatHandle::start_persistent_own_lease(
        HeartbeatConfig {
            initial_lease_id: "lse_win1".into(),
            lease_path: lease_path.clone(),
            runtime_dir: hb_rt.clone(),
            shared: true,
            lock_name: ".lock".into(),
            lock_label: "test-claude-hb".into(),
            timeout_code: "runtime_lock_timeout".into(),
            interval_ms: 40,
            min_spacing_ratio: 0.1,
            jitter_cap_ms: 0,
            jitter_ratio: 0.0,
            heartbeat_timeout_ms: 2000,
            cwd: root.to_path_buf(),
            env: env.clone(),
        },
        |_id, _beat| {},
        |_id| {},
    );
    // Simulate Window 2 replacing v2/lease.json with lse_win2!
    fs::write(
        &lease_path,
        json!({
            "lease_id": "lse_win2",
            "last_heartbeat_at": "2026-01-01T00:00:00Z"
        })
        .to_string(),
    )
    .unwrap();
    let deadline = Instant::now() + Duration::from_secs(3);
    while Instant::now() < deadline {
        let beats = heartbeats.lock().unwrap();
        if beats.iter().filter(|id| id.as_str() == "lse_win1").count() >= 2 {
            break;
        }
        drop(beats);
        thread::sleep(Duration::from_millis(20));
    }
    hb.stop();
    assert!(
        heartbeats
            .lock()
            .unwrap()
            .iter()
            .filter(|id| id.as_str() == "lse_win1")
            .count()
            >= 2,
        "Window 1 must keep heartbeating lse_win1 after Window 2 replaces v2/lease.json"
    );
    // Window 2's replacement v2/lease.json must remain untouched!
    let cached: Value = serde_json::from_str(&fs::read_to_string(&lease_path).unwrap()).unwrap();
    assert_eq!(cached["lease_id"], "lse_win2");

    // 6. Full-scope OAuth credential bundle parsing vs legacy setup-token
    let creds_dir = root.join("claude-full-oauth");
    fs::create_dir_all(&creds_dir).unwrap();
    fs::write(
        creds_dir.join(".credentials.json"),
        json!({
            "claudeAiOauth": {
                "accessToken": "sk-ant-oat01-fullaccess1234",
                "refreshToken": "sk-ant-ort01-fullrefresh5678",
                "expiresAt": 4_102_444_800_000i64,
                "scopes": ["user:inference", "user:profile", "user:mcp_servers"],
                "subscriptionType": "max",
                "rateLimitTier": "default_claude_max_20x"
            }
        })
        .to_string(),
    )
    .unwrap();
    let full_bundle = read_claude_credential_bundle_from_path(&creds_dir, None).unwrap();
    assert_eq!(full_bundle.enrollment_mode, "full_oauth");
    assert!(!full_bundle.inference_only);
    assert_eq!(
        full_bundle.refresh_token.as_deref(),
        Some("sk-ant-ort01-fullrefresh5678")
    );
    assert_eq!(
        full_bundle.scopes,
        vec!["user:inference", "user:profile", "user:mcp_servers"]
    );
    assert_eq!(full_bundle.subscription_type.as_deref(), Some("max"));
    assert_eq!(
        full_bundle.rate_limit_tier.as_deref(),
        Some("default_claude_max_20x")
    );
    let upload = full_bundle.to_upload_json();
    assert_eq!(upload["enrollment_mode"], "full_oauth");
    assert_eq!(upload["refresh_token"], "sk-ant-ort01-fullrefresh5678");

    let legacy = parse_claude_credential_bundle_text(
        "sk-ant-oat01-legacySetupToken9999",
        "stdin",
        1_700_000_000_000,
        true,
    )
    .unwrap()
    .unwrap();
    assert_eq!(legacy.enrollment_mode, "setup_token");
    assert!(legacy.inference_only);
    assert!(legacy.refresh_token.is_none());
    assert_eq!(legacy.scopes, vec!["user:inference"]);
}

#[test]
fn codex_borrowed_auto_rotate_and_unknown_owner_disable_apps_overriding_user_config() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let user_codex = root.join("home/.codex");
    fs::create_dir_all(&user_codex).unwrap();
    // User explicitly enabled connected apps in personal config.toml.
    fs::write(
        user_codex.join("config.toml"),
        "model = \"gpt-5.4\"\n[features]\napps = true\n",
    )
    .unwrap();

    let report = root.join("borrowed-report.txt");
    let fake_codex = write_exe(
        root,
        "codex",
        r#"
if [ "${1:-}" = "app-server" ] && [ "${2:-}" = "daemon" ] && [ "${3:-}" = "stop" ]; then
    exit 0
fi
printf ARGS=%sn "$*" > "$REPORT_FILE"
exit 0
"#,
    );

    // 1. Unpinned auto-rotating pool where the leased seat is borrowed (`is_owner: false`, owned by `alice`).
    let borrowed_server = super::MockWrapperServer::start(vec![json!({
        "account_id": "acc_borrowed_pool",
        "label": "alice-team",
        "provider": "codex",
        "state": "ready",
        "is_owner": false,
        "owner_login": "alice"
    })]);
    let mut env =
        super::base_wrapper_env(root, &root.join("state-borrowed"), &borrowed_server.origin);
    env.insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());
    env.insert("REPORT_FILE".into(), report.display().to_string());

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(&["hello".into()], root, &env, &mut out, &mut err, true);
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    let rep = fs::read_to_string(&report).unwrap();
    assert!(
        rep.contains("-c features.apps=false"),
        "borrowed auto-rotating seat must override config.toml apps=true with -c features.apps=false: {rep}"
    );
    assert!(!rep.contains("features.apps=true"), "{rep}");
    let stderr_text = String::from_utf8_lossy(&err);
    assert!(
        stderr_text.contains(
            "pdd-codex: using PDD Cloud seat \"alice-team\" (shared by alice, auto-rotate on)"
        ),
        "expected standard seat notice: {stderr_text}"
    );
    assert!(
        stderr_text.contains(CODEX_BORROWED_APPS_DISABLED_NOTICE),
        "expected borrowed connected-apps explanation notice: {stderr_text}"
    );

    // 2. Fail-closed when lease metadata omits `is_owner` (`None`): must still pass `-c features.apps=false`.
    let unknown_owner_server = super::MockWrapperServer::start(vec![json!({
        "account_id": "acc_unknown_owner",
        "label": "mystery-seat",
        "provider": "codex",
        "state": "ready"
    })]);
    let mut unknown_env = super::base_wrapper_env(
        root,
        &root.join("state-unknown"),
        &unknown_owner_server.origin,
    );
    unknown_env.insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());
    unknown_env.insert("REPORT_FILE".into(), report.display().to_string());

    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = run_pdd_codex_cli_with_tty(
        &["hello".into()],
        root,
        &unknown_env,
        &mut out,
        &mut err,
        true,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&err));
    let rep = fs::read_to_string(&report).unwrap();
    assert!(
        rep.contains("-c features.apps=false"),
        "missing is_owner metadata must fail closed to -c features.apps=false: {rep}"
    );
    assert!(!rep.contains("features.apps=true"), "{rep}");
}
