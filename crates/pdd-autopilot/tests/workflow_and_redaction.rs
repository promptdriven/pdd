use pdd_autopilot::redaction::{
    redact_json_line, redact_outbound, register_env_secrets, sanitize_json_value,
    FAIL_CLOSED_REDACTED,
};
use pdd_autopilot::workflow::{
    eject_playbook, load_playbook, load_workflow, parse_yaml_frontmatter, read_bundled_playbook,
    unwrap_env_argv, validate_workflow_config, PLAYBOOK_NAMES,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::symlink;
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

fn init_repo_with_origin(workflow_md: Option<&str>) -> (TempDir, std::path::PathBuf) {
    let tmp = TempDir::new().unwrap();
    let origin = tmp.path().join("origin.git");
    let work = tmp.path().join("work");
    fs::create_dir_all(&origin).unwrap();
    fs::create_dir_all(&work).unwrap();
    run_git(&origin, &["init", "--bare", "-b", "main"]);
    run_git(&work, &["init", "-b", "main"]);
    run_git(
        &work,
        &["remote", "add", "origin", origin.to_str().unwrap()],
    );
    fs::write(work.join("README.md"), "# demo\n").unwrap();
    if let Some(wf) = workflow_md {
        fs::write(work.join("WORKFLOW.md"), wf).unwrap();
    }
    run_git(&work, &["add", "."]);
    run_git(&work, &["commit", "-m", "initial"]);
    run_git(&work, &["push", "-u", "origin", "main"]);
    (tmp, work)
}

#[test]
fn bundled_playbooks_all_present_and_frontmatter_rules_enforced() {
    assert_eq!(PLAYBOOK_NAMES.len(), 9);
    for name in PLAYBOOK_NAMES {
        let body = read_bundled_playbook(name).expect("bundled playbook missing");
        assert!(!body.trim().is_empty(), "empty bundled playbook {name}");
    }

    // Valid frontmatter parses cleanly
    let valid = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("trusted_users: []", "trusted_users:\n  - alice");
    let (fm, body) = parse_yaml_frontmatter(&valid).expect("valid yaml");
    assert_eq!(fm.get("mode").and_then(Value::as_str), Some("observe"));
    assert!(body.contains("Autopilot"));
    let cfg = validate_workflow_config(&fm).expect("valid config");
    assert_eq!(cfg.mode, "observe");
    assert_eq!(cfg.base, "main");
    assert_eq!(cfg.trusted_users, vec!["alice".to_string()]);

    // Tabs rejected
    let tabbed = "---\ntrusted_users:\n\t- alice\n---\n";
    assert!(parse_yaml_frontmatter(tabbed).is_err());

    // Forbidden keys rejected
    let proto = "---\n__proto__: polluted\n---\n";
    assert!(parse_yaml_frontmatter(proto).is_err());
    let merge_key = "---\n<<: bad\n---\n";
    assert!(parse_yaml_frontmatter(merge_key).is_err());

    // Duplicate keys rejected
    let dup = "---\nmode: observe\nmode: auto\n---\n";
    assert!(parse_yaml_frontmatter(dup).is_err());

    // Unclosed quote rejected
    let unclosed = "---\nlabel: \"unterminated\n---\n";
    assert!(parse_yaml_frontmatter(unclosed).is_err());

    // Excessive nesting depth (> 32) rejected
    let mut deep = String::from("---\n");
    for d in 0..36 {
        deep.push_str(&format!("{}k{d}:\n", "  ".repeat(d)));
    }
    deep.push_str(&format!("{}leaf: 1\n---\n", "  ".repeat(36)));
    assert!(parse_yaml_frontmatter(&deep).is_err());
}

#[test]
fn env_unwrapping_and_agy_plan_flag_guard() {
    let argv: Vec<String> = vec![
        "/usr/bin/env".into(),
        "-S".into(),
        "FOO=1 codex exec --sandbox read-only".into(),
    ];
    let unwrapped = unwrap_env_argv(&argv, Some("providers.codex.cmd")).expect("unwrap env -S");
    assert_eq!(unwrapped.exe, "codex");
    assert_eq!(unwrapped.effective_argv[0], "codex");
    assert!(unwrapped.effective_argv.contains(&"--sandbox".to_string()));

    // Exceeding MAX_ENV_SPLITS (16) must error instead of looping
    let mut nested: Vec<String> = Vec::new();
    for _ in 0..18 {
        nested.push("env".into());
        nested.push("-S".into());
    }
    nested.push("codex".into());
    assert!(unwrap_env_argv(&nested, None).is_err());

    // agy --mode plan --disable-slash-commands must be rejected in config validation
    let bad_agy = read_bundled_playbook("WORKFLOW.md").unwrap().replace(
        "\"--sandbox\"]",
        "\"--sandbox\", \"--disable-slash-commands\"]",
    );
    let (fm, _) = parse_yaml_frontmatter(&bad_agy).expect("parse yaml");
    let err = validate_workflow_config(&fm).expect_err("must reject agy plan + disable-slash");
    assert!(
        err.message
            .to_lowercase()
            .contains("disable-slash-commands")
            || err.message.to_lowercase().contains("plan"),
        "unexpected error: {}",
        err.message
    );
}

#[test]
fn load_workflow_reads_origin_main_rejects_symlinks_and_ejects_safely() {
    let wf_md = read_bundled_playbook("WORKFLOW.md")
        .unwrap()
        .replace("mode: observe", "mode: auto")
        .replace("label: pdd:autopilot", "label: pdd:go");
    let (_tmp, work) = init_repo_with_origin(Some(&wf_md));

    // Local dirty WORKFLOW.md must be ignored in favor of origin/main
    fs::write(work.join("WORKFLOW.md"), "---\nmode: observe\n---\nDirty\n").unwrap();
    let loaded = load_workflow(&work, Some("main")).expect("load from origin/main");
    assert_eq!(loaded.config.mode, "auto");
    assert_eq!(loaded.config.label, "pdd:go");
    assert_eq!(loaded.source, "origin-base");
    assert!(loaded.source_ref.contains("origin/main"));

    // Playbook falls back to bundled when not in repo
    let pb = load_playbook("ISSUE-CLASSIFIER.md", &work, Some("main")).expect("bundled fallback");
    assert_eq!(pb.source, "bundled");
    assert!(!pb.content.is_empty());

    // Eject writes playbook, refuses overwrite without --force, overwrites with --force
    let ej1 = eject_playbook("ISSUE-CLASSIFIER.md", &work, false).expect("eject first");
    assert!(!ej1.overwritten);
    assert!(Path::new(&ej1.written_path).exists());
    assert!(eject_playbook("ISSUE-CLASSIFIER.md", &work, false).is_err());
    let ej2 = eject_playbook("ISSUE-CLASSIFIER.md", &work, true).expect("eject force");
    assert!(ej2.overwritten);

    // Eject refuses symlink target on disk (O_NOFOLLOW)
    let sym_target = work.join("victim.txt");
    fs::write(&sym_target, "keep").unwrap();
    let sym_pb = work.join(".pdd/autopilot/REVIEW.md");
    symlink(&sym_target, &sym_pb).unwrap();
    assert!(eject_playbook("REVIEW.md", &work, true).is_err());
    assert_eq!(fs::read_to_string(&sym_target).unwrap(), "keep");

    // Symlinked WORKFLOW.md committed to origin/main is rejected
    let (_tmp2, work2) = init_repo_with_origin(None);
    fs::write(work2.join("real_wf.md"), &wf_md).unwrap();
    symlink("real_wf.md", work2.join("WORKFLOW.md")).unwrap();
    run_git(&work2, &["add", "."]);
    run_git(&work2, &["commit", "-m", "symlink wf"]);
    run_git(&work2, &["push", "origin", "main"]);
    let err = load_workflow(&work2, Some("main")).expect_err("symlink WORKFLOW.md rejected");
    assert!(err.message.to_lowercase().contains("symlink"));
}

#[test]
fn redaction_strips_ansi_bidi_tokens_and_fails_closed_on_deep_json() {
    let mut env = BTreeMap::new();
    env.insert(
        "GH_TOKEN".to_string(),
        "super-secret-env-token-9999".to_string(),
    );
    let reg_count = register_env_secrets(&env, &["custom-extra-secret-12345".to_string()]);
    assert!(reg_count >= 2);

    let synthetic_ghp = format!("{}{}", "ghp_", "1234567890abcdefghijklmnop1234567890");
    let synthetic_hook = format!(
        "https://{}.slack.com/services/{}/{}/{}",
        "hooks",
        "T00000000",
        "B00000000",
        "X".repeat(24)
    );
    let raw = format!(
        "\x1b[31merror\x1b[0m \u{202e}spoof {synthetic_ghp} https://alice:mypassword@example.com/repo {synthetic_hook} super-secret-env-token-9999 custom-extra-secret-12345"
    );
    let clean = redact_outbound(&raw, &[]);
    assert!(!clean.contains('\x1b'));
    assert!(!clean.contains('\u{202e}'));
    assert!(!clean.contains("ghp_1234567890"));
    assert!(!clean.contains("mypassword"));
    assert!(!clean.contains("XXXXXXXXXXXXXXXXXXXXXXXX"));
    assert!(!clean.contains("super-secret-env-token-9999"));
    assert!(!clean.contains("custom-extra-secret-12345"));

    // JSON line redacts secret-key strings while keeping numeric counters like token_count
    let payload = json!({
        "token_count": 420,
        "access_token": "tok_secret_value_abc",
        "nested": { "api_key": "sk-live-secret-xyz", "ok": true }
    });
    let line = redact_json_line(&payload, &[]);
    let parsed: Value = serde_json::from_str(&line).expect("valid json line");
    assert_eq!(parsed["token_count"], json!(420));
    assert!(!line.contains("tok_secret_value_abc"));
    assert!(!line.contains("sk-live-secret-xyz"));

    // Depth > 32 fails closed
    let mut deep = json!("leaf");
    for _ in 0..40 {
        deep = json!({ "a": deep });
    }
    assert!(sanitize_json_value(&deep, 0, &[]).is_err());
    let fail_line = redact_json_line(&deep, &[]);
    assert!(fail_line.contains(FAIL_CLOSED_REDACTED) || fail_line.contains("redaction-failed"));
}

#[test]
fn local_origin_lookalike_and_replacement_cannot_supply_workflow() {
    let bundled = read_bundled_playbook("WORKFLOW.md").unwrap();
    let (_tmp, work) = init_repo_with_origin(None);
    fs::write(
        work.join("WORKFLOW.md"),
        bundled.replacen("mode: observe", "mode: auto", 1),
    )
    .unwrap();
    run_git(&work, &["add", "WORKFLOW.md"]);
    run_git(&work, &["commit", "-m", "local config"]);
    run_git(&work, &["branch", "origin/main"]);
    run_git(&work, &["replace", "refs/remotes/origin/main", "HEAD"]);
    let loaded = load_workflow(&work, Some("main")).unwrap();
    assert_eq!(loaded.config.mode, "observe");
    assert_eq!(loaded.source, "bundled");
}

#[test]
fn nextgen_workflow_refuses_malformed_config_by_field() {
    let (config, _) =
        parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    for (field, bad) in [
        ("buffer_minutes", json!(-1)),
        ("closed_history_days", json!(366)),
        ("max_open_prs", json!(0)),
        ("pr_style", json!("3-pr")),
        ("appears_twice_action", json!("always")),
        ("require_cross_family_in_auto", json!("true")),
    ] {
        let mut candidate = config.clone();
        candidate.insert(field.into(), bad);
        let err = validate_workflow_config(&candidate).unwrap_err();
        assert!(err.field.as_deref().unwrap_or_default().starts_with(field));
    }
}

#[test]
fn redact_plain_outbound_text_with_multiple_credential_formats() {
    for secret in [
        "ghp_exampleToken123456,gho_anotherToken123456",
        "sk-testfixture123456789,AIzaTestfixture123456789",
        "-----BEGIN OPENSSH PRIVATE KEY-----\nprivate-key-fixture\n-----END OPENSSH PRIVATE KEY-----",
        "GEMINI_API_KEY=api-key-fixture",
    ] {
        let scrubbed = redact_outbound(&format!("Ordinary title\n{secret}\nOrdinary footer"), &[]);
        for value in ["exampleToken123456", "anotherToken123456", "testfixture123456789",
            "Testfixture123456789", "private-key-fixture", "api-key-fixture"] {
            assert!(!scrubbed.contains(value));
        }
        assert!(scrubbed.contains("Ordinary title") && scrubbed.contains("Ordinary footer"));
    }
}

#[test]
fn legacy_workflows_load_with_only_built_in_protections() {
    let (mut fields, _) =
        parse_yaml_frontmatter(read_bundled_playbook("WORKFLOW.md").unwrap()).unwrap();
    for key in ["protected_paths", "max_batch_size", "deeper_context"] {
        assert!(!fields.contains_key(key));
    }
    fields.insert("protected_paths".into(), json!(["obsolete/**"]));
    fields.insert("max_batch_size".into(), json!(1));
    fields.insert("deeper_context".into(), json!({"sibling_repos": ["/old"]}));
    let workflow = validate_workflow_config(&fields).unwrap();
    assert!(workflow
        .protected_paths
        .iter()
        .any(|path| path == "WORKFLOW.md"));
    assert!(!workflow
        .protected_paths
        .iter()
        .any(|path| path == "obsolete/**"));
}
