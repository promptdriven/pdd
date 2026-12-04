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

    // Cross-family reviewer chosen in auto mode
    let avail = vec!["codex".to_string(), "claude".to_string()];
    let rev = select_reviewer_provider(&cfg, Some("codex"), Some("auto"), None, Some(&avail))
        .expect("cross-family");
    assert!(rev.cross_family);
    assert_eq!(rev.reviewer_name, "claude");

    // Same-family rejected in auto mode when no other family exists
    let only_codex = vec!["codex".to_string()];
    assert!(
        select_reviewer_provider(&cfg, Some("codex"), Some("auto"), None, Some(&only_codex))
            .is_err()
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
            log_file_path: None,
            timeout_ms_override: Some(5_000),
            stall_timeout_ms_override: None,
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
fn gateway_grant_is_scoped_to_codex_provider_environment() {
    let key = "PDD_CODEX_GATEWAY_GRANT";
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
