use pdd_autopilot::account_pool::{acquire_provider_account, AcquireProviderAccountOptions};
use pdd_autopilot::providers::{
    assert_valid_provider_command, build_provider_invocation, parse_provider_output,
    select_reviewer_provider, BuildInvocationOptions,
};
use pdd_autopilot::runner::{
    build_child_env, classify_runner_failure, create_issue_worktree, remove_issue_worktree,
};
use pdd_autopilot::workflow::{
    parse_yaml_frontmatter, read_bundled_playbook, validate_workflow_config, WorkflowHooks,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;
use tempfile::TempDir;

fn run_git(dir: &Path, args: &[&str]) {
    let out = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .output()
        .expect("git spawn");
    assert!(
        out.status.success(),
        "git {:?} failed: {}",
        args,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn reviewer_cross_family_policy_invocation_and_output_parsers() {
    let md = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("mode: observe", "mode: auto")
        .replace("default: agy", "default: codex");
    let (fm, _) = parse_yaml_frontmatter(&md).unwrap();
    let cfg = validate_workflow_config(&fm).unwrap();

    let avail = vec!["codex".to_string(), "claude".to_string()];
    let rev = select_reviewer_provider(&cfg, Some("codex"), Some("auto"), None, Some(&avail))
        .expect("builder is the default reviewer");
    assert!(!rev.cross_family);
    assert_eq!(rev.reviewer_name, "codex");

    let only_codex = vec!["codex".to_string()];
    assert!(
        select_reviewer_provider(&cfg, Some("codex"), Some("auto"), None, Some(&only_codex))
            .is_ok()
    );

    // Allowed in observe mode when allow_same_family_in_observe is true
    let obs_rev = select_reviewer_provider(
        &cfg,
        Some("codex"),
        Some("observe"),
        Some(true),
        Some(&only_codex),
    )
    .expect("observe same-family fallback");
    assert!(!obs_rev.cross_family);
    assert_eq!(obs_rev.reviewer_name, "codex");

    // Command guard rejects shell interpreters
    assert!(assert_valid_provider_command(
        "agy",
        &[
            "agy".into(),
            "--mode".into(),
            "plan".into(),
            "--disable-slash-commands".into()
        ]
    )
    .is_err());
    assert!(assert_valid_provider_command("codex", &["codex exec".into()]).is_err());

    // Prompt file invocation creates 0600 file and cleans up via prompt_file_to_cleanup
    let tmp = TempDir::new().unwrap();
    let mut file_cfg = cfg.providers.entries.get("codex").unwrap().clone();
    file_cfg.prompt_via = "file".to_string();
    file_cfg.read_only_cmd.push("{prompt_file}".to_string());
    let inv = build_provider_invocation(&BuildInvocationOptions {
        provider_name: "codex",
        provider_config: &file_cfg,
        read_only: true,
        prompt: "Review this patch",
        prompt_file_path: None,
        temp_dir: Some(tmp.path()),
        model_override: Some("o4-mini"),
        command_override: None,
        log_file_path: None,
        extra_args: &[],
    })
    .expect("file invocation");
    let pf = inv.prompt_file_to_cleanup.expect("cleanup path");
    assert_eq!(
        fs::metadata(&pf).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_eq!(fs::read_to_string(&pf).unwrap(), "Review this patch");
    let _ = fs::remove_file(&pf);

    // Output parsers: agy plan_mode_ignored, codex NDJSON, claude JSON
    let agy_warn = parse_provider_output(
        "agy",
        Some("agy"),
        "",
        "Warning: --mode plan has no effect when --disable-slash-commands is passed",
        Some(0),
    );
    assert!(!agy_warn.ok);
    assert_eq!(agy_warn.status, "plan_mode_ignored");

    let codex_ndjson = concat!(
        "{\"type\":\"thread.started\",\"thread_id\":\"th_1\"}\n",
        "{\"type\":\"item.completed\",\"item\":{\"type\":\"agent_message\",\"text\":\"```json\\n{\\\"class\\\":\\\"ready\\\"}\\n```\"}}\n",
        "{\"type\":\"turn.completed\",\"usage\":{\"input_tokens\":10,\"output_tokens\":20}}\n"
    );
    let cp = parse_provider_output("codex", Some("codex"), codex_ndjson, "", Some(0));
    assert!(cp.ok);
    assert_eq!(
        cp.json
            .as_ref()
            .and_then(|v| v.get("class"))
            .and_then(|v| v.as_str()),
        Some("ready")
    );
    assert_eq!(cp.usage.as_ref().and_then(|u| u.input_tokens), Some(10.0));
}

#[test]
fn child_env_scrubbing_worktree_lifecycle_failure_buckets_and_account_pool() {
    let mut base = BTreeMap::new();
    base.insert("PATH".to_string(), "/usr/bin:/bin".to_string());
    base.insert("GH_TOKEN".to_string(), "ghp_secret".to_string());
    base.insert("GITHUB_TOKEN".to_string(), "ghp_secret2".to_string());
    base.insert("OPENAI_API_KEY".to_string(), "sk-secret".to_string());
    base.insert("LD_PRELOAD".to_string(), "/tmp/evil.so".to_string());
    base.insert("NODE_OPTIONS".to_string(), "--require evil".to_string());
    let scrubbed = build_child_env(&base, None, Some("claude"));
    assert!(!scrubbed.contains_key("GH_TOKEN"));
    assert!(!scrubbed.contains_key("GITHUB_TOKEN"));
    assert!(!scrubbed.contains_key("OPENAI_API_KEY"));
    assert!(!scrubbed.contains_key("LD_PRELOAD"));
    assert!(!scrubbed.contains_key("NODE_OPTIONS"));
    assert!(scrubbed.contains_key("PATH"));

    // Failure classification buckets
    let cap = classify_runner_failure(
        Some(1),
        None,
        "",
        None,
        None,
        false,
        false,
        false,
        false,
        Some("max_turns"),
    );
    assert_eq!(cap.bucket, "cap");
    let outage = classify_runner_failure(
        Some(1),
        None,
        "HTTP 429 rate limit exceeded",
        None,
        Some(429),
        false,
        false,
        false,
        false,
        None,
    );
    assert_eq!(outage.bucket, "outage");
    let code = classify_runner_failure(
        Some(1),
        None,
        "test assertion failed",
        None,
        None,
        false,
        false,
        false,
        false,
        None,
    );
    assert_eq!(code.bucket, "code");

    // Inline account pool skips cooling and credit seats
    let md = read_bundled_playbook("WORKFLOW.md").unwrap();
    let (fm, _) = parse_yaml_frontmatter(md).unwrap();
    let cfg = validate_workflow_config(&fm).unwrap();
    let pcfg = cfg.providers.entries.get("codex").unwrap();
    assert!(pcfg
        .cmd
        .iter()
        .any(|arg| arg == "--dangerously-bypass-approvals-and-sandbox"));
    assert!(!pcfg.cmd.iter().any(|arg| arg == "--full-auto"));
    let tmp = TempDir::new().unwrap();
    let inline = vec![
        json!({ "id": "credit-1", "kind": "codex", "label": "credit", "credits": true }),
        json!({ "id": "cool-1", "kind": "codex", "cooling_until": 9_999_999_999_000i64 }),
        json!({ "id": "ready-1", "kind": "codex", "state": "ready", "env": { "CODEX_HOME": "/tmp/ready1" } }),
    ];
    let acq = acquire_provider_account(&AcquireProviderAccountOptions {
        provider_config: pcfg,
        cwd: tmp.path(),
        env: &base,
        state_root: Some(tmp.path()),
        pool_path: None,
        holder_id: "h1",
        now_override_ms: Some(1_700_000_000_000),
        inline_accounts: Some(&inline),
    })
    .expect("acquire inline");
    assert_eq!(acq.status, "ok");
    assert_eq!(acq.skipped_credit_count, 1);
    assert_eq!(acq.lease.as_ref().unwrap().account_id, "ready-1");

    // Real worktree creation + after_create hook + rollback on failing hook
    let origin = tmp.path().join("origin.git");
    let repo = tmp.path().join("repo");
    let wt_root = tmp.path().join("wts");
    fs::create_dir_all(&origin).unwrap();
    fs::create_dir_all(&repo).unwrap();
    run_git(&origin, &["init", "--bare", "-b", "main"]);
    run_git(&repo, &["init", "-b", "main"]);
    run_git(
        &repo,
        &["remote", "add", "origin", origin.to_str().unwrap()],
    );
    fs::write(repo.join("app.txt"), "v1\n").unwrap();
    run_git(&repo, &["add", "."]);
    run_git(&repo, &["commit", "-m", "init"]);
    run_git(&repo, &["push", "-u", "origin", "main"]);

    fs::write(repo.join("app.txt"), "dirty checkout\n").unwrap();
    let good_hooks = WorkflowHooks {
        after_create: "git ls-remote origin && touch hook_ran.txt".to_string(),
        before_remove: String::new(),
    };
    let wt = create_issue_worktree(
        &repo,
        99,
        "main",
        Some(&wt_root),
        Some(&good_hooks),
        false,
        &base,
    )
    .expect("create wt");
    assert!(wt.worktree_path.join("hook_ran.txt").exists());
    assert_eq!(
        fs::read_to_string(wt.worktree_path.join("app.txt")).unwrap(),
        "v1\n"
    );

    let fake = tmp.path().join("codex");
    fs::write(
        &fake,
        "#!/bin/sh\ncat > received-prompt\nif git push origin HEAD:refs/heads/unsafe-topic; then exit 1; fi\nprintf '%s\\n' completed\n",
    )
    .unwrap();
    fs::set_permissions(&fake, fs::Permissions::from_mode(0o700)).unwrap();
    let mut local = pcfg.clone();
    local.cmd[0] = fake.display().to_string();
    local.account_pool.clear();
    let stage =
        pdd_autopilot::runner::run_stage_in_worktree(&pdd_autopilot::runner::RunStageOptions {
            stage: "solve",
            worktree_path: &wt.worktree_path,
            provider_name: "codex",
            provider_config: &local,
            read_only: false,
            prompt: "Describe ghp_testfixture778899 in context.",
            config: &cfg,
            state_root: Some(tmp.path()),
            env: &base,
            model_override: None,
            command_override: None,
            effort: None,
            accept_file_handoff: false,
            bundle: None,
            log_file_path: None,
            timeout_ms_override: Some(5_000),
            job: None,
            now_override_ms: None,
        })
        .unwrap();
    assert!(stage.ok, "{stage:?}");
    assert_eq!(
        fs::read_to_string(repo.join("app.txt")).unwrap(),
        "dirty checkout\n"
    );
    let received = fs::read_to_string(wt.worktree_path.join("received-prompt")).unwrap();
    assert!(received.contains("Describe"));
    assert!(!received.contains("ghp_testfixture778899"));
    remove_issue_worktree(&repo, &wt.worktree_path, Some(&wt_root), None, &base)
        .expect("remove wt");
    assert!(!wt.worktree_path.exists());

    // Failing after_create rolls back worktree cleanly
    let bad_hooks = WorkflowHooks {
        after_create: "exit 1".to_string(),
        before_remove: String::new(),
    };
    assert!(create_issue_worktree(
        &repo,
        100,
        "main",
        Some(&wt_root),
        Some(&bad_hooks),
        false,
        &base
    )
    .is_err());
    assert!(!wt_root.join("issue-100").exists());
}

#[test]
fn child_disables_github_cli_credentials() {
    let operator_env = std::collections::BTreeMap::from([
        ("GH_TOKEN".to_string(), "test-gh-credential".to_string()),
        (
            "GITHUB_TOKEN".to_string(),
            "test-github-credential".to_string(),
        ),
        (
            "OPENAI_API_KEY".to_string(),
            "test-provider-credential".to_string(),
        ),
    ]);
    let child =
        pdd_autopilot::runner::build_child_env(&operator_env, Some(&operator_env), Some("codex"));
    for key in operator_env.keys() {
        assert!(!child.contains_key(key), "{key}");
    }
    assert_eq!(
        child.get("GH_CONFIG_DIR").map(String::as_str),
        Some("/nonexistent")
    );
}

#[test]
fn fresh_review_keeps_the_configured_family() {
    let (mut raw, _) =
        parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    raw["providers"]["reviewer"] = json!("codex");
    let cfg = validate_workflow_config(&raw).unwrap();
    for candidates in [["codex", "claude"], ["codex", "gemini"]] {
        let available = candidates.map(str::to_owned);
        let review =
            select_reviewer_provider(&cfg, Some("codex"), Some("auto"), None, Some(&available))
                .unwrap();
        assert!(!review.cross_family);
        assert_eq!(review.reviewer_name, "codex");
    }

    let mut provider = cfg.providers.entries["codex"].clone();
    provider.read_only_cmd.retain(|arg| arg != "--ephemeral");
    let inv = build_provider_invocation(&BuildInvocationOptions {
        provider_name: "codex",
        provider_config: &provider,
        read_only: true,
        prompt: "Review",
        prompt_file_path: None,
        temp_dir: None,
        model_override: None,
        command_override: None,
        log_file_path: None,
        extra_args: &[],
    })
    .unwrap();
    assert!(inv.args.iter().any(|arg| arg == "--ephemeral"));
}

#[test]
fn private_run_bundle_saves_redacted_json_and_audit_events() {
    use pdd_autopilot::run_bundle::RunBundle;
    use std::os::unix::fs::symlink;

    let root = TempDir::new().unwrap();
    let outside = TempDir::new().unwrap();
    let env = BTreeMap::from([(
        "PDD_AUTOPILOT_RUNS_DIR".into(),
        root.path().join("runs").to_string_lossy().into_owned(),
    )]);
    let bundle = RunBundle::create(&env, "promptdriven/pdd", true).unwrap();
    let dir = bundle.stage_paths("review").unwrap();
    assert!(bundle.stage_paths("../outside").is_err());
    assert!(bundle.write_text("../outside", "invalid").is_err());
    symlink(outside.path(), bundle.dir().join("escape")).unwrap();
    assert!(bundle.write_text("escape/file", "invalid").is_err());

    let token = "ghp_1234567890abcdef1234567890abcdef1234";
    let row = json!({"type":"open-pr", "token":token});
    bundle.write_json("stages/review/out.json", &row).unwrap();
    assert_eq!(bundle.read_stage_out("review").unwrap()["type"], "open-pr");
    assert_ne!(bundle.read_stage_out("review").unwrap()["token"], token);
    let file = dir.join("out.json");
    assert_eq!(
        fs::metadata(&file).unwrap().permissions().mode() & 0o777,
        0o600
    );
    fs::remove_file(&file).unwrap();
    symlink(outside.path().join("out.json"), file).unwrap();
    assert!(bundle.read_stage_out("review").is_none());

    bundle
        .record_would_be_write(row.as_object().unwrap().clone())
        .unwrap();
    let audit = fs::read_to_string(bundle.dir().join("would-be-github-writes.jsonl")).unwrap();
    let event: serde_json::Value = serde_json::from_str(&audit).unwrap();
    assert_eq!(event["intercepted"], true);
    assert!(!audit.contains(token));
}

#[test]
fn provider_output_cap_counts_both_streams() {
    use pdd_autopilot::providers::{run_provider, RunProviderOptions};
    use pdd_autopilot::workflow::ProviderConfig;

    let temp = TempDir::new().unwrap();
    for script in [
        "printf '%072d' 0 >&2",
        "printf '%072d' 0",
        "printf '%040d' 0; printf '%040d' 0 >&2",
    ] {
        let command = vec!["/bin/sh".to_string(), "-c".to_string(), script.to_string()];
        let config = ProviderConfig {
            family: "fixture".into(),
            cmd: command.clone(),
            read_only_cmd: command,
            prompt_via: "stdin".into(),
            model: String::new(),
            account_pool: String::new(),
        };
        let result = run_provider(&RunProviderOptions {
            provider_name: "custom",
            provider_config: &config,
            read_only: true,
            prompt: "Cap probe",
            cwd: temp.path(),
            env: &BTreeMap::new(),
            model_override: None,
            log_file_path: None,
            extra_args: &[],
            timeout_ms: Some(1000),
            max_bytes: Some(64),
            grace_ms: Some(50),
        })
        .unwrap();
        assert!(!result.ok && result.output_limit_exceeded, "{result:?}");
        assert!(result.stdout.len() + result.stderr.len() <= 64);
    }
}

#[test]
fn agy_stream_recovers_with_structured_result_after_soft_denial() {
    let soft_denial = json!({
        "event": "result",
        "result": {
            "status":"success",
            "num_turns":2,
            "denied_actions":[{"tool":"task"}],
            "response":"Plan complete.\n{\"probe\":true}\nDone."
        }
    });
    let stream = format!(
        "{}\n{soft_denial}\n",
        json!({"event":"init","conversation_id":"test"})
    );
    let recovered = parse_provider_output("agy", Some("agy"), &stream, "", Some(0));
    assert!(recovered.ok, "{recovered:?}");
    assert_eq!(recovered.num_turns, Some(2));
    assert_eq!(recovered.denied_actions.len(), 1);
    assert_eq!(recovered.json.unwrap()["probe"], true);
    assert!(
        !parse_provider_output(
            "agy",
            Some("agy"),
            &stream,
            "--mode plan has no effect",
            Some(0),
        )
        .ok
    );
    assert!(!parse_provider_output("agy", Some("agy"), &stream, "", Some(1)).ok);
}

#[test]
fn fresh_invocation_refuses_resume_from_account_arguments() {
    let (raw, _) = parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    let cfg = validate_workflow_config(&raw).unwrap();
    for (name, args) in [
        ("claude", vec!["--continue"]),
        ("agy", vec!["--conversation=previous"]),
        ("gemini", vec!["--resume", "latest"]),
    ] {
        let extra_args = args.into_iter().map(str::to_owned).collect::<Vec<_>>();
        let error = build_provider_invocation(&BuildInvocationOptions {
            provider_name: name,
            provider_config: &cfg.providers.entries[name],
            read_only: true,
            prompt: "Review the change",
            prompt_file_path: None,
            temp_dir: None,
            model_override: None,
            command_override: None,
            log_file_path: None,
            extra_args: &extra_args,
        })
        .unwrap_err();
        assert_eq!(error.code, "invalid_provider_command");
    }
}

#[test]
fn gateway_grant_is_scoped_to_codex_provider_environment() {
    let key = "PDD_CODEX_GATEWAY_GRANT";
    let raw = format!("{key}=unknown-opaque-grant");
    assert!(!pdd_autopilot::redaction::redact_outbound(&raw, &[]).contains("unknown-opaque-grant"));
    let value = json!({ key: "unknown-json-grant" });
    assert!(!pdd_autopilot::redaction::redact_json_line(&value, &[]).contains("unknown-json-grant"));
    let provider = BTreeMap::from([(key.into(), "gateway-fixture-grant".into())]);
    let ambient = BTreeMap::from([(key.into(), "ambient-fixture-grant".into())]);
    let codex = build_child_env(&ambient, Some(&provider), Some("codex"));
    assert_eq!(
        codex.get(key).map(String::as_str),
        Some("gateway-fixture-grant")
    );
    assert!(!build_child_env(&ambient, None, Some("codex")).contains_key(key));
    for name in [
        Some("claude"),
        Some("gemini"),
        Some("agy"),
        Some("custom"),
        Some(""),
        None,
    ] {
        assert!(!build_child_env(&ambient, Some(&provider), name).contains_key(key));
    }
    pdd_autopilot::redaction::register_env_secrets(&provider, &[]);
    assert!(
        !pdd_autopilot::redaction::redact_outbound("failure gateway-fixture-grant", &[])
            .contains("gateway-fixture-grant")
    );
}

#[test]
fn wrapper_uses_kind_arguments_and_its_own_authentication() {
    use pdd_autopilot::runner::{run_stage_in_worktree, RunStageOptions};

    let temp = TempDir::new().unwrap();
    let config_dir = temp.path().join(".config/pdd");
    fs::create_dir_all(&config_dir).unwrap();
    fs::write(config_dir.join("pool.json"), "not a pool").unwrap();
    let env = BTreeMap::from([
        ("HOME".into(), temp.path().to_string_lossy().into_owned()),
        (
            "PATH".into(),
            format!("{}:/usr/bin:/bin", temp.path().display()),
        ),
    ]);
    let (mut raw, _) =
        parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    raw["providers"]["codex"]["family"] = json!("anthropic");
    let config = validate_workflow_config(&raw).unwrap();
    assert_eq!(config.providers.entries["codex"].family, "openai");
    let mut codex = config.providers.entries["codex"].clone();
    codex.read_only_cmd.retain(|arg| arg != "--ephemeral");

    for command in ["pdd-codex", "local launcher"] {
        let path = temp.path().join(command);
        fs::write(
            &path,
            r#"#!/bin/sh
test "$1" = exec || exit 9
for arg do
    case "$arg" in
        --ephemeral) fresh=1 ;;
        model_reasoning_effort=low) effort=1 ;;
    esac
done
test "${fresh:-}${effort:-}" = 11 || exit 8
printf '%s\n' '{"wrapped":true}'
"#,
        )
        .unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();

        let command_override = if command == "pdd-codex" {
            // A trusted workflow may name the shipped executable directly.
            codex.read_only_cmd[0] = command.into();
            None
        } else {
            path.to_str()
        };
        let result = run_stage_in_worktree(&RunStageOptions {
            stage: "review",
            worktree_path: temp.path(),
            provider_name: "codex",
            provider_config: &codex,
            read_only: true,
            prompt: "Review",
            config: &config,
            state_root: Some(temp.path()),
            env: &env,
            model_override: None,
            command_override,
            effort: Some("low"),
            accept_file_handoff: false,
            bundle: None,
            log_file_path: None,
            timeout_ms_override: Some(1000),
            job: None,
            now_override_ms: None,
        })
        .unwrap();
        assert!(result.ok, "{result:?}");
        assert_eq!(result.json.unwrap()["wrapped"], true);
    }
}

#[test]
fn agent_stage_keeps_large_output_and_over_configured_turn_count() {
    use pdd_autopilot::runner::{run_stage_in_worktree, RunStageOptions};
    use pdd_autopilot::workflow::ProviderConfig;

    let temp = TempDir::new().unwrap();
    let (raw, _) = parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    let mut config = validate_workflow_config(&raw).unwrap();
    config.max_turns = 1;
    let command = vec![
        "/bin/sh".into(),
        "-c".into(),
        r#"head -c 8500000 /dev/zero | tr '\000' x >&2; printf '%s\n' '{"type":"result","num_turns":20,"result":"{\"complete\":true}"}'"#
        .into(),
    ];
    let provider = ProviderConfig {
        family: "test".into(),
        cmd: command.clone(),
        read_only_cmd: command,
        prompt_via: "stdin".into(),
        model: String::new(),
        account_pool: String::new(),
    };
    let env = BTreeMap::from([("PATH".into(), "/usr/bin:/bin".into())]);
    let result = run_stage_in_worktree(&RunStageOptions {
        stage: "work",
        worktree_path: temp.path(),
        provider_name: "custom",
        provider_config: &provider,
        read_only: false,
        prompt: "Work",
        config: &config,
        state_root: Some(temp.path()),
        env: &env,
        model_override: None,
        command_override: None,
        effort: None,
        accept_file_handoff: false,
        bundle: None,
        log_file_path: None,
        timeout_ms_override: None,
        job: None,
        now_override_ms: None,
    })
    .unwrap();
    assert!(result.ok, "{:?}", result.error);
    assert_eq!(result.stderr.len(), 8_500_000);
    assert_eq!(result.parsed.unwrap().num_turns, Some(20));
}
